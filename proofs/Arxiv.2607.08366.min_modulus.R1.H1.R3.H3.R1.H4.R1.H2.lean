import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H4_R1
import Mathlib

/-!
Proof of the length-row identities and inequalities (`H2`) for
`Arxiv.2607.08366.min_modulus.R1.H1.R3.H3.R1.H4.R1`.
Follows Section 9 of Robert Renneson's proof of Fonollosa's minimum-modulus conjecture.
-/

namespace OMA.Proof_Arxiv_2607_08366_H4_R1_H2

open Finset Arxiv.«2607.08366»
open scoped Classical

noncomputable section

/- ### Part 1: Words, unique subset sums, and double-stamp exchange rows -/

private def Valid {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, (∑ a ∈ A, m a) = A.card →
    (∑ a ∈ A, m a • a) = (∑ a ∈ A, a) → ∀ a ∈ A, m a = 1

private theorem valid_of_isValidMod {N : ℕ} {A : Finset (ZMod N)}
    (hv : IsValidMod A) : Valid A := by
  intro w hlen hsum
  exact hv w hlen (by simpa only [nsmul_eq_mul] using hsum)

private theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {w : Multiset (ZMod N)} (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = A.card) (hs : w.sum = A.val.sum) : w = A.val := by
  have counts : ∀ x ∈ A, w.count x = 1 := by
    apply hv w.count
    · exact (Multiset.sum_count_eq_card hw).trans hlen
    · have hsub : w.toFinset ⊆ A := fun x hx => hw x (Multiset.mem_toFinset.mp hx)
      rw [← Finset.sum_multiset_count_of_subset w A hsub, hs]
      change A.val.sum = (A.val.map id).sum
      rw [Multiset.map_id]
  apply Multiset.ext'
  intro x
  by_cases hx : x ∈ A
  · rw [counts x hx, Multiset.count_eq_one_of_mem A.nodup hx]
  · have hxw : x ∉ w := fun h => hx (hw x h)
    rw [Multiset.count_eq_zero_of_notMem hxw,
      Multiset.count_eq_zero_of_notMem (show x ∉ A.val from hx)]

private theorem subword_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {v w : Multiset (ZMod N)} (hvA : v ≤ A.val) (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = v.card) (hs : w.sum = v.sum) : w = v := by
  let rest := A.val - v
  have ht : v + rest = A.val := by rw [add_comm]; exact tsub_add_cancel_of_le hvA
  have hin : ∀ x ∈ w + rest, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hw _ hx
    · exact Multiset.mem_of_le (Multiset.sub_le_self ..) hx
  apply add_right_cancel (b := rest)
  rw [ht]
  apply word_eq_of_valid hv hin
  · change (w + rest).card = A.val.card
    rw [← ht, Multiset.card_add, Multiset.card_add, hlen]
  · rw [← ht, Multiset.sum_add, Multiset.sum_add, hs]

section GroupBasics
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A B C P Q S T U V : Finset G} {a b u z : G} {v w : Multiset G} {s k h t r i : ℕ}

private def wordVal (w : Multiset G) : G × ℕ := (w.sum, w.card)

private def Supported (A : Finset G) (w : Multiset G) : Prop :=
  ∀ x ∈ w, x ∈ A

private def UniqueSums (A : Finset G) : Prop :=
  ∀ {v w : Multiset G}, v ≤ A.val → Supported A w → wordVal v = wordVal w → v = w

private theorem unique_of_valid {M : ℕ} {A : Finset (ZMod M)}
    (hv : Valid A) : UniqueSums A := by
  intro v w hsub hw he
  exact (subword_eq_of_valid hv hsub hw
    (congrArg Prod.snd he).symm (congrArg Prod.fst he).symm).symm

private abbrev Doubling (A : Finset G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y

private theorem doubling_of_odd {M : ℕ} (odd : M % 2 = 1) (A : Finset (ZMod M)) : Doubling A := by
  have hu : IsUnit (2 : ZMod M) :=
    (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd))
  intro x _ y _ hxy
  have h2 : (2 : ZMod M) * x = (2 : ZMod M) * y := by
    rw [two_mul, two_mul]; exact hxy
  exact hu.mul_left_cancel h2

private lemma val_cons_word (a : G) (w : Multiset G) :
    wordVal (a ::ₘ w) = wordVal w + (a, 1) := by
  ext <;> simp [wordVal, add_comm]

private lemma val_add_word (w v : Multiset G) : wordVal (w + v) = wordVal w + wordVal v := by
  simp [wordVal, Prod.mk_add_mk]

private lemma val_complement (hs : S ⊆ A) :
    wordVal (A \ S).val + wordVal S.val = wordVal A.val := by
  ext
  · simp only [wordVal, Prod.fst_add, sum_val]
    exact sum_sdiff hs
  · exact card_sdiff_add_card_eq_card hs

private lemma Supported.of_sub (hs : S ⊆ A) : Supported A S.val := fun _ hx => hs hx

private lemma Supported.cons (ha : a ∈ A) (hw : Supported A w) : Supported A (a ::ₘ w) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hw x hx

private lemma Supported.add (hw : Supported A w) (hv : Supported A v) : Supported A (w + v) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (hw x) (hv x)

private lemma same_subset (hv : UniqueSums A) (hs : S ⊆ A) (ht : T ⊆ A)
    (e : wordVal S.val = wordVal T.val) : S = T :=
  val_injective (hv (val_le_iff.mpr hs) (Supported.of_sub ht) e)

private def stamp (S : Finset G) (b : G) : G × ℕ := wordVal S.val + (b, 1)

private def dblStamp (b : G) (U : Finset G) : G × ℕ := wordVal U.val + (b + b, 2)

private def pivots (A : Finset G) (z : G × ℕ) : Finset G :=
  A.filter fun b => ∃ S : Finset G, S ⊆ A ∧ b ∈ S ∧ stamp S b = z

private def Used (A : Finset G) (a : G) (z : G × ℕ) : Prop :=
  ∃ w : Multiset G, Supported A w ∧ wordVal (a ::ₘ w) = z

private lemma used_of_mem (hw : Supported A w) (ha : a ∈ w) : Used A a (wordVal w) := by
  refine ⟨w.erase a, ?_, by rw [Multiset.cons_erase ha]⟩
  exact fun x hx => hw x (Multiset.mem_of_le (Multiset.erase_le ..) hx)

private lemma stamp_not_subset (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (hw : w ≤ A.val) : wordVal w ≠ stamp S b := by
  intro e
  have eq := hv hw ((Supported.of_sub hs).cons (hs hb)) (e.trans (val_cons_word ..).symm)
  have hn := Multiset.nodup_of_le hw A.nodup
  rw [eq] at hn
  exact (Multiset.nodup_cons.mp hn).1 hb

private def edge (A S : Finset G) (b a : G) : Prop :=
  a ∈ pivots A (stamp S b)

private lemma edge_of_used (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A \ S)
    (ua : Used A a (stamp S b)) (ub : Used A b (stamp (A \ S) a)) : edge A S b a := by
  obtain ⟨v, hvA, ev⟩ := ua
  obtain ⟨w, hwA, ew⟩ := ub
  have eq : v + w = A.val := by
    symm
    apply hv le_rfl (hvA.add hwA)
    rw [val_add_word]
    apply add_right_cancel (b := ((a, 1) + (b, 1) : G × ℕ))
    rw [add_add_add_comm (wordVal v), ← val_cons_word, ← val_cons_word, ev, ew,
      stamp, stamp, add_add_add_comm (wordVal S.val), add_comm (wordVal S.val),
      val_complement hs, add_comm (a, 1)]
  have hvle : v ≤ A.val := eq ▸ Multiset.le_add_right v w
  have hnodup := Multiset.nodup_of_le hvle A.nodup
  have ha' := (mem_sdiff.mp ha).1
  have hav : a ∈ v := by
    by_contra hc
    have hle : a ::ₘ v ≤ A.val := (Multiset.le_iff_subset
      (Multiset.nodup_cons.mpr ⟨hc, hnodup⟩)).mpr fun x hx => hvA.cons ha' x hx
    exact stamp_not_subset hv hs hb hle ev
  exact mem_filter.mpr ⟨ha', ⟨v, hnodup⟩, val_le_iff.mp hvle, hav, (val_cons_word ..).symm.trans ev⟩

private lemma dblStamp_iff :
    dblStamp b P = dblStamp a Q ↔
      P.card = Q.card ∧ b + b + P.val.sum = a + a + Q.val.sum := by
  simp only [dblStamp, wordVal, Prod.mk_add_mk, Prod.mk.injEq, add_left_inj]
  rw [and_comm, add_comm (b + b), add_comm (a + a)]
  rfl

private lemma stamp_to_dblStamp (hb : b ∈ S) : stamp S b = dblStamp b (S.erase b) := by
  have eq : b ::ₘ (S.erase b).val = S.val := by rw [erase_val, Multiset.cons_erase hb]
  unfold stamp dblStamp
  rw [← eq, val_cons_word, add_assoc]
  rfl

private lemma cancel_masks (he : dblStamp b U = dblStamp a V) :
    dblStamp b (U \ V) = dblStamp a (V \ U) := by
  have hu := val_complement (A := U) (S := U ∩ V) inter_subset_left
  have hv := val_complement (A := V) (S := U ∩ V) inter_subset_right
  rw [sdiff_inter_self_left] at hu
  rw [sdiff_inter_self_right] at hv
  apply add_right_cancel (b := wordVal (U ∩ V).val)
  unfold dblStamp
  rw [add_right_comm, hu, add_right_comm _ (a + a, 2), hv]
  exact he

private structure FullRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : P ⊆ A
  neg : Q ⊆ A
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q

private def full (A : Finset G) (b a : G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter fun i => FullRow A b a i.1 i.2

private lemma mem_full {p : Finset G × Finset G} :
    p ∈ full A b a ↔ FullRow A b a p.1 p.2 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  exact mem_product.mpr ⟨mem_powerset.mpr h.pos, mem_powerset.mpr h.neg⟩

private lemma FullRow.balanced (hr : FullRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp hr.equal).1

private lemma FullRow.eq (hr : FullRow A b a P Q) :
    b + b + P.val.sum = a + a + Q.val.sum := (dblStamp_iff.mp hr.equal).2

private lemma FullRow.symm (hr : FullRow A b a P Q) : FullRow A a b Q P :=
  ⟨hr.neg, hr.pos, hr.disj.symm, hr.equal.symm⟩

private lemma wordVal_double (b : G) (P : Finset G) :
    wordVal (b ::ₘ b ::ₘ P.val) = dblStamp b P := by
  rw [val_cons_word, val_cons_word, add_assoc]
  rfl

private lemma avoids_plain (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hu : U ⊆ A) (hv' : V ⊆ A) (hout : b ∉ U)
    (he : dblStamp b U = dblStamp a V) : b ∉ V := by
  intro hin
  have sub : b ::ₘ U.val ≤ A.val := by
    refine (Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨hout, U.nodup⟩)).mpr ?_
    exact fun x hx => (Supported.of_sub hu).cons hb x hx
  have sup := ((Supported.of_sub ((erase_subset b V).trans hv')).cons ha).cons ha
  have same : wordVal (b ::ₘ U.val) = wordVal (a ::ₘ a ::ₘ (V.erase b).val) := by
    apply add_right_cancel (b := (b, 1))
    rw [← val_cons_word, wordVal_double, he, ← val_cons_word, ← wordVal_double]
    rw [Multiset.cons_swap b a, Multiset.cons_swap b a, erase_val, Multiset.cons_erase hin]
  have hn := Multiset.nodup_of_le sub A.nodup
  rw [hv sub sup same] at hn
  exact (Multiset.nodup_cons.mp hn).1 (Multiset.mem_cons_self ..)

private lemma FullRow.out_b (hr : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : b ∉ Q := fun hin =>
  avoids_plain hv hb ha hr.pos hr.neg (fun k => disjoint_left.mp hr.disj k hin) hr.equal hin

private lemma FullRow.out_a (hr : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : a ∉ P := hr.symm.out_b hv ha hb

private lemma FullRow.positive (hr : FullRow A b a P Q) (hd : Doubling A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) : 0 < P.card := by
  by_contra! hzero
  have hp := card_eq_zero.mp (Nat.eq_zero_of_le_zero hzero)
  have hq := card_eq_zero.mp (hr.balanced.symm.trans (Nat.eq_zero_of_le_zero hzero))
  exact hne (hd a ha b hb (by simpa [hp, hq] using hr.eq.symm))

private def rowType (b a : G) (P Q : Finset G) : ℕ :=
  (if b ∈ P then 1 else 0) + (if a ∈ Q then 1 else 0)

private lemma rowType_le (b a : G) (P Q : Finset G) : rowType b a P Q ≤ 2 := by
  unfold rowType
  split_ifs <;> omega

private lemma card_insert_indicator (b : G) (P : Finset G) :
    (insert b P).card + (if b ∈ P then 1 else 0) = P.card + 1 := by
  by_cases hb : b ∈ P <;> simp [hb]

private lemma FullRow.pinned (hr : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    Disjoint (insert b P) (insert a Q) := by
  rw [disjoint_insert_left, disjoint_insert_right]
  exact ⟨by simp [hne.symm, hr.out_b hv hb ha], hr.out_a hv hb ha, hr.disj⟩

private lemma FullRow.size (hr : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    2 * P.card + 2 ≤ A.card + rowType b a P Q := by
  have hh := card_le_card (union_subset (insert_subset hb hr.pos) (insert_subset ha hr.neg))
  rw [card_union_of_disjoint (hr.pinned hv hb ha hne)] at hh
  have h1 := card_insert_indicator b P
  have h2 := card_insert_indicator a Q
  have h3 := hr.balanced
  unfold rowType
  omega

private def fullAt (A : Finset G) (b a : G) (t r : ℕ) :=
  (full A b a).filter fun p => rowType b a p.1 p.2 = t ∧ p.1.card = r

private lemma mem_fullAt {p : Finset G × Finset G} :
    p ∈ fullAt A b a t r ↔
      FullRow A b a p.1 p.2 ∧ rowType b a p.1 p.2 = t ∧ p.1.card = r := by
  rw [fullAt, mem_filter, mem_full]

private def fullCount (A : Finset G) (t r : ℕ) : ℕ :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, (fullAt A b a t r).card

end GroupBasics

/- ### Part 2: Index sets, combinatorial definitions matching the reduction -/

private def myChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

private lemma myChoose_eq (n k : ℕ) : myChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

private def myNatChoose (n : ℕ) (k : ℤ) : ℕ := if k < 0 then 0 else myChoose n k.toNat

private def myRanks (n : ℕ) : List (ℕ × ℕ) :=
  [0, 1, 2].flatMap fun t => (List.range' 1 ((n + t) / 2 - 1)).map fun r => (t, r)

private def myLowLength (n : ℕ) : ℕ :=
  max 2 (n / 2 - if n ≤ 45 then 5 else if n ≤ 80 then 10 else 13)

private def myHighLength (n : ℕ) : ℕ := (n + 1) / 2 + 1

private def myDegreeSegmentAt (n x : ℕ) : List (ℕ × ℕ × ℕ) :=
  if x = 0 then [(x, 1, n)]
  else if x = 1 then [(x, 0, 1), (x, 1, n - 1)]
  else [(x, 0, n + 1 - x)]

private def myDegreeSegments (n s : ℕ) : List (ℕ × ℕ × ℕ) :=
  if s = 2 then [(1, 0, 1)]
  else (List.range (n - s + 2)).flatMap (myDegreeSegmentAt n)

private def myExchangeCount {N : ℕ} (A : Finset (ZMod N)) (t r : ℕ) : ℕ := by
  classical
  exact ∑ b ∈ A, ∑ a ∈ A.erase b,
    ((A.powerset ×ˢ A.powerset).filter fun (P, Q) =>
      Disjoint P Q ∧ P.card = r ∧ Q.card = r ∧
      b + b + P.val.sum = a + a + Q.val.sum ∧
      (if b ∈ P then 1 else 0) + (if a ∈ Q then 1 else 0) = t).card

private def myExchangeMass {N : ℕ} (A : Finset (ZMod N)) (tr : ℕ × ℕ) : ℚ :=
  (myExchangeCount A tr.1 tr.2 : ℚ) / (2 * A.card.choose 2 * (4 : ℚ) ^ tr.2)

private lemma myExchangeCount_eq_fullCount {N : ℕ} (A : Finset (ZMod N)) (t r : ℕ) :
    myExchangeCount A t r = fullCount A t r := by
  unfold myExchangeCount fullCount fullAt full
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [filter_filter]
  congr 1
  refine filter_congr fun p hp => ?_
  rcases p with ⟨P, Q⟩
  obtain ⟨hP, hQ⟩ := mem_product.mp hp
  rw [mem_powerset] at hP hQ
  simp only [rowType]
  constructor
  · rintro ⟨hd, hPr, hQr, hsum, ht⟩
    refine ⟨⟨hP, hQ, hd, dblStamp_iff.mpr ⟨hPr.trans hQr.symm, hsum⟩⟩, ht, hPr⟩
  · rintro ⟨hfr, ht, hPr⟩
    exact ⟨hfr.disj, hPr, hfr.balanced.symm.trans hPr, hfr.eq, ht⟩

private lemma ranks_iff {n t r : ℕ} :
    (t, r) ∈ (myRanks n).toFinset ↔ t ≤ 2 ∧ 1 ≤ r ∧ 2 * r + 2 ≤ n + t := by
  simp only [List.mem_toFinset, myRanks, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, Prod.mk.injEq, List.mem_range'_1]
  constructor
  · rintro ⟨t', ht, r', hr, rfl, rfl⟩; omega
  · rintro ⟨ht, hr, hle⟩; exact ⟨t, by omega, r, by omega, rfl, rfl⟩

private lemma ranks_nodup (n : ℕ) : (myRanks n).Nodup := by
  rw [myRanks, List.nodup_flatMap]
  constructor
  · intro t _
    exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_range' ..)
  · refine List.Pairwise.imp_of_mem ?_ (show ([0, 1, 2] : List ℕ).Nodup by decide)
    intro t u _ _ hne x hx hx'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, he⟩ := List.mem_map.mp hx'
    exact hne (Prod.mk.inj he).1.symm

private def restorations (n s t r i : ℕ) : ℕ :=
  if t ≤ i ∧ r + i + 2 ≤ s + t then
    (2 - t).choose (i - t) * (n + t - 2 - 2 * r).choose (s + t - r - i - 2)
  else 0

private lemma natChoose_restorations {n s t r i : ℕ} (hs : 2 ≤ s) :
    myNatChoose (2 - t) ((i : ℤ) - t) *
      myNatChoose (n + t - 2 - 2 * r) (((s - 2 : ℕ) : ℤ) - r - i + t) =
      restorations n s t r i := by
  unfold myNatChoose restorations
  simp only [myChoose_eq]
  split_ifs with h1 h2 h3 h4 h5
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have e1 : ((i : ℤ) - t).toNat = i - t := by omega
    have e2 : (((s - 2 : ℕ) : ℤ) - r - i + t).toNat = s + t - r - i - 2 := by omega
    rw [e1, e2]
  · omega

private def edgeChoices (n k t r : ℕ) : ℕ :=
  if t = 0 ∧ r + 1 ≤ k ∧ k + r + 1 ≤ n then (n - 2 * r - 2).choose (k - r - 1) else 0

private lemma edgeChoices_eq {n k t r : ℕ} (hr : (t, r) ∈ (myRanks n).toFinset) :
    edgeChoices n k t r = restorations n (k + 1) t r 0 := by
  obtain ⟨_, _, hh⟩ := ranks_iff.mp hr
  unfold edgeChoices restorations
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, _, _⟩ := h1
    simp only [Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right, one_mul]
    rw [show n - 2 - 2 * r = n - 2 * r - 2 by omega, show k + 1 - r - 2 = k - r - 1 by omega]
  · omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : n + t - 2 - 2 * r < k + 1 + t - r - 0 - 2), mul_zero]
  · rfl

private lemma natChoose_edgeChoices {n k r : ℕ} (hr : (0, r) ∈ (myRanks n).toFinset) :
    myNatChoose (n - 2 - 2 * r) ((k : ℤ) - 1 - r) = edgeChoices n k 0 r := by
  obtain ⟨_, _, hh⟩ := ranks_iff.mp hr
  unfold myNatChoose edgeChoices
  simp only [myChoose_eq, true_and]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · have e1 : n - 2 - 2 * r = n - 2 * r - 2 := by omega
    have e2 : ((k : ℤ) - 1 - r).toNat = k - r - 1 := by omega
    rw [e1, e2]
  · exact Nat.choose_eq_zero_of_lt (by omega)

private def pairs (n : ℕ) : ℕ := n * (n - 1) / 2

private lemma pairs_eq (n : ℕ) : pairs n = n.choose 2 := by
  rw [Nat.choose_two_right]; rfl

private lemma two_pairs (n : ℕ) : 2 * pairs n = n * (n - 1) := by
  rw [pairs_eq]
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right, mul_comm _ (1 + 1)] at h
    simpa using h.symm

private lemma pairs_pos {n : ℕ} (hn : 2 ≤ n) : 0 < pairs n := by
  rw [pairs_eq]; exact Nat.choose_pos hn

private def scaleQ (n : ℕ) : ℚ := (2 : ℚ) ^ n

private lemma scaleQ_pos (n : ℕ) : 0 < scaleQ n := by unfold scaleQ; positivity

private def tripleCount (n h : ℕ) : ℕ := if h = 0 then 0 else n * (n - 1).choose (h - 1)

private lemma natChoose_tripleCount (n h : ℕ) :
    (n : ℚ) * (myNatChoose (n - 1) ((h : ℤ) - 1) : ℚ) = (tripleCount n h : ℚ) := by
  unfold myNatChoose tripleCount
  simp only [myChoose_eq]
  split_ifs with h1 h2 h2
  · simp
  · omega
  · omega
  · have e : ((h : ℤ) - 1).toNat = h - 1 := by omega
    rw [e, Nat.cast_mul]

private def sampleSize (n k : ℕ) : ℕ := n * (n - 1) * (n - 2).choose (k - 1)

private lemma sample_choose {n k : ℕ} (hk : 1 ≤ k) (hn : k < n) :
    sampleSize n k = n * (n - 1).choose (k - 1) * (n - k) := by
  have h := Nat.choose_mul_succ_eq (n - 2) (k - 1)
  rw [show n - 2 + 1 = n - 1 by omega, show n - 1 - (k - 1) = n - k by omega] at h
  rw [sampleSize, mul_assoc, mul_comm (n - 1), h, mul_assoc]

private lemma sample_card {n k : ℕ} (hk : 1 ≤ k) (hn : k < n) :
    sampleSize n k = n.choose k * (k * (n - k)) := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.sub_add_cancel hk] at h
  rw [sample_choose hk hn, h, mul_assoc]

private lemma sample_pos {n k : ℕ} (hk : 1 ≤ k) (hn : k < n) : 0 < sampleSize n k := by
  rw [sample_card hk hn]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.mul_pos hk (by omega))

private lemma sample_symm {n k : ℕ} (hk : 1 ≤ k) (hn : k < n) :
    sampleSize n (n - k) = sampleSize n k := by
  rw [sample_card (by omega) (by omega), sample_card hk hn, Nat.choose_symm (by omega : k ≤ n),
    Nat.sub_sub_self (by omega), mul_comm (n - k)]

private lemma sample_ratio {n k : ℕ} (hk : 2 ≤ k) (hn : k < n) :
    (n - k) * sampleSize n (k - 1) = (k - 1) * sampleSize n k := by
  have h := Nat.choose_succ_right_eq (n - 2) (k - 2)
  rw [show k - 2 + 1 = k - 1 by omega, show n - 2 - (k - 2) = n - k by omega] at h
  unfold sampleSize
  rw [show k - 1 - 1 = k - 2 by omega, ← mul_assoc, mul_comm (n - k), mul_assoc,
    mul_comm (n - k), ← h]
  ac_rfl

private def xSet (n s : ℕ) : Finset ℕ := (List.range' 1 (n - s + 1)).toFinset

private lemma xSet_iff {n s k : ℕ} : k ∈ xSet n s ↔ 1 ≤ k ∧ k ≤ n - s + 1 := by
  simp only [xSet, List.mem_toFinset, List.mem_range'_1]
  omega

private def xySet (n s : ℕ) : Finset (ℕ × ℕ) :=
  (range (n - s + 2) ×ˢ range (n + 1)).filter fun p =>
    0 < p.1 + p.2 ∧ p.1 + p.2 ≤ n ∧ (s = 2 → p.1 = 1 ∧ p.2 = 0)

private lemma xySet_iff {n s x y : ℕ} :
    (x, y) ∈ xySet n s ↔ x ≤ n - s + 1 ∧ 0 < x + y ∧ x + y ≤ n ∧ (s = 2 → x = 1 ∧ y = 0) := by
  simp only [xySet, mem_filter, mem_product, mem_range]
  omega

private def minUsed (s x y : ℕ) : ℕ := x + (s - 2) + (if 2 ≤ x + y then 1 else 0)

private def localMoment (i x y : ℕ) : ℕ :=
  if i = 0 then pairs x else if i = 1 then x * y else if i = 2 then pairs y else 0

/- ### Part 3: Layers, pivots, moments, vacancies, and cuts -/

section LayerCombinatorics
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A B C P Q S T U V : Finset G} {a b u z : G} {s k h t r i x y : ℕ}

private def ordinary (A : Finset G) (s : ℕ) : Finset G :=
  (A.powersetCard s).image fun S => S.val.sum

private def plain (A : Finset G) (s : ℕ) (z : G) : Finset G := pivots A (z, s)

private def triple (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun b => ∃ V : Finset G, V ⊆ A ∧ b ∈ V ∧ dblStamp b V = (z, s)

private def labels (A : Finset G) (s : ℕ) (z : G) : Finset G := plain A s z ∪ triple A s z

private def unused (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun a => ¬ Used A a (z, s)

private def used (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun a => Used A a (z, s)

private def unusedNum (A : Finset G) (k : ℕ) : ℕ :=
  ∑ S ∈ A.powersetCard k, ∑ b ∈ S, (unused A (k + 1) (stamp S b).1).card

private def qValue (A : Finset G) (k : ℕ) : ℚ :=
  if 1 ≤ k ∧ k < A.card then (unusedNum A k : ℚ) / (sampleSize A.card k : ℚ) else 0

private lemma ordinary_iff : z ∈ ordinary A s ↔ ∃ U ⊆ A, U.card = s ∧ U.val.sum = z := by
  simp only [ordinary, mem_image, mem_powersetCard]
  exact ⟨fun ⟨u, ⟨h1, h2⟩, e⟩ => ⟨u, h1, h2, e⟩, fun ⟨u, h1, h2, e⟩ => ⟨u, ⟨h1, h2⟩, e⟩⟩

private lemma wordVal_subset (hs : S.card = s) (hz : S.val.sum = z) : wordVal S.val = (z, s) :=
  Prod.ext hz hs

private lemma ordinary_card (hv : UniqueSums A) (s : ℕ) :
    (ordinary A s).card = A.card.choose s := by
  unfold ordinary
  rw [card_image_of_injOn, card_powersetCard]
  intro U hu V hv' he
  obtain ⟨hU, hUc⟩ := mem_powersetCard.mp hu
  obtain ⟨hV, hVc⟩ := mem_powersetCard.mp hv'
  exact same_subset hv hU hV (Prod.ext he (hUc.trans hVc.symm))

private lemma card_mask (he : dblStamp b U = (z, s)) : U.card + 2 = s :=
  congrArg Prod.snd he

private lemma unique_mask (hv : UniqueSums A) (hu : U ⊆ A) (hv' : V ⊆ A)
    (he : dblStamp b U = dblStamp b V) : U = V :=
  same_subset hv hu hv' (add_right_cancel he)

private lemma unique_label (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (he : dblStamp b U = dblStamp a U) : b = a :=
  hd b hb a ha (congrArg Prod.fst (add_left_cancel he))

private lemma plain_iff : b ∈ plain A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ b ∉ U ∧ dblStamp b U = (z, s) := by
  constructor
  · intro hb
    obtain ⟨hb, S, hs, hb', e⟩ := mem_filter.mp hb
    exact ⟨hb, S.erase b, (erase_subset ..).trans hs, notMem_erase b S,
      (stamp_to_dblStamp hb').symm.trans e⟩
  · rintro ⟨hb, U, hu, hb', e⟩
    refine mem_filter.mpr ⟨hb, insert b U, insert_subset hb hu, mem_insert_self .., ?_⟩
    rwa [stamp_to_dblStamp (mem_insert_self ..), erase_insert hb']

private lemma triple_iff : b ∈ triple A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ b ∈ U ∧ dblStamp b U = (z, s) := mem_filter

private lemma labels_iff : b ∈ labels A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ dblStamp b U = (z, s) := by
  rw [labels, mem_union, plain_iff, triple_iff]
  constructor
  · rintro (⟨hb, U, hu, _, e⟩ | ⟨hb, U, hu, _, e⟩) <;> exact ⟨hb, U, hu, e⟩
  · rintro ⟨hb, U, hu, e⟩
    by_cases hmem : b ∈ U
    · exact .inr ⟨hb, U, hu, hmem, e⟩
    · exact .inl ⟨hb, U, hu, hmem, e⟩

private lemma triple_mask_iff (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z, s)) : b ∈ triple A s z ↔ b ∈ U := by
  constructor
  · intro hx
    obtain ⟨_, V, hv', hb', e⟩ := triple_iff.mp hx
    exact unique_mask hv hv' hu (e.trans he.symm) ▸ hb'
  · exact fun hm => triple_iff.mpr ⟨hb, U, hu, hm, he⟩

private lemma labels_disjoint (hv : UniqueSums A) (s : ℕ) (z : G) :
    Disjoint (plain A s z) (triple A s z) := by
  refine disjoint_left.mpr fun b hp ht => ?_
  obtain ⟨hb, U, hu, hout, e⟩ := plain_iff.mp hp
  exact hout ((triple_mask_iff hv hb hu e).mp ht)

private lemma labels_subset (A : Finset G) (s : ℕ) (z : G) : labels A s z ⊆ A :=
  fun _ hb => (labels_iff.mp hb).1

private lemma labels_card (hv : UniqueSums A) (s : ℕ) (z : G) :
    (labels A s z).card = (plain A s z).card + (triple A s z).card :=
  card_union_of_disjoint (labels_disjoint hv s z)

private lemma labels_bound (hv : UniqueSums A) (s : ℕ) (z : G) :
    (plain A s z).card + (triple A s z).card ≤ A.card := by
  rw [← labels_card hv]
  exact card_le_card (labels_subset ..)

private lemma plain_disjoint_mask (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z, s)) : Disjoint (plain A s z) U := by
  refine disjoint_left.mpr fun a ha => ?_
  obtain ⟨ha, V, hv', hout, e⟩ := plain_iff.mp ha
  exact avoids_plain hv ha hb hv' hu hout (e.trans he.symm)

private lemma mask_used (hb : b ∈ A) (hu : U ⊆ A) (he : dblStamp b U = (z, s)) :
    U ⊆ used A s z := by
  intro a ha
  refine mem_filter.mpr ⟨hu ha, ?_⟩
  rw [← he, ← wordVal_double]
  exact used_of_mem (((Supported.of_sub hu).cons hb).cons hb) (by simp [ha])

private lemma labels_used (A : Finset G) (s : ℕ) (z : G) : labels A s z ⊆ used A s z := by
  intro b hb
  obtain ⟨hb, U, hu, e⟩ := labels_iff.mp hb
  exact mem_filter.mpr ⟨hb, b ::ₘ U.val, (Supported.of_sub hu).cons hb,
    (wordVal_double b U).trans e⟩

private lemma used_unused (A : Finset G) (s : ℕ) (z : G) :
    (used A s z).card + (unused A s z).card = A.card :=
  card_filter_add_card_filter_not ..

private lemma distinct_masks (hd : Doubling A)
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (he : dblStamp a U = dblStamp b V) : U ≠ V := by
  rintro rfl
  exact hne (unique_label hd ha hb he)

private lemma small_pivots (hd : Doubling A) (z : G)
    (hne : (labels A 2 z).Nonempty) :
    (plain A 2 z).card = 1 ∧ (triple A 2 z).card = 0 := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨hb, U, hu, e⟩ := labels_iff.mp hb
  have hU := card_mask e
  have eU : U = ∅ := card_eq_zero.mp (by omega)
  have he : plain A 2 z = {b} := by
    ext a
    rw [mem_singleton]
    constructor
    · intro ha
      obtain ⟨ha, V, _, _, e'⟩ := plain_iff.mp ha
      have hV := card_mask e'
      have eV : V = ∅ := card_eq_zero.mp (by omega)
      rw [eV, ← eU] at e'
      exact unique_label hd ha hb (e'.trans e.symm)
    · rintro rfl
      exact plain_iff.mpr ⟨hb, U, hu, by simp [eU], e⟩
  refine ⟨by rw [he, card_singleton], card_eq_zero.mpr ?_⟩
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨_, V, _, ha, e'⟩ := triple_iff.mp ha
  have hV := card_mask e'
  exact (Nat.not_lt_of_ge (show V.card ≤ 0 by omega)) (card_pos.mpr ⟨a, ha⟩)

private lemma many_used (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hne : (labels A s z).Nonempty) :
    (plain A s z).card + (s - 2) + (if 2 ≤ (labels A s z).card then 1 else 0)
      ≤ (used A s z).card := by
  have hpu : plain A s z ⊆ used A s z := subset_union_left.trans (labels_used ..)
  split
  · rename_i htwo
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp htwo
    obtain ⟨ha, U, hu, e⟩ := labels_iff.mp ha
    obtain ⟨hb, V, hv', f⟩ := labels_iff.mp hb
    have neq := distinct_masks hd ha hb hab (e.trans f.symm)
    have hU := card_mask e
    have hV := card_mask f
    have hlt : U.card < (U ∪ V).card := by
      by_contra! hle
      have eq1 := eq_of_subset_of_card_le (subset_union_left (s₁ := U) (s₂ := V)) hle
      have eq2 := eq_of_subset_of_card_le (subset_union_right (s₁ := U) (s₂ := V))
        (show (U ∪ V).card ≤ V.card by omega)
      exact neq (eq1.trans eq2.symm)
    have hh := card_le_card (union_subset hpu (union_subset (mask_used ha hu e) (mask_used hb hv' f)))
    rw [card_union_of_disjoint (disjoint_union_right.mpr
      ⟨plain_disjoint_mask hv ha hu e, plain_disjoint_mask hv hb hv' f⟩)] at hh
    omega
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨ha, U, hu, e⟩ := labels_iff.mp ha
    have hh := card_le_card (union_subset hpu (mask_used ha hu e))
    rw [card_union_of_disjoint (plain_disjoint_mask hv ha hu e)] at hh
    have hU := card_mask e
    omega

private lemma bound_plain (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (z : G) :
    (plain A s z).card ≤ A.card - s + 1 := by
  by_cases hx : 2 ≤ (plain A s z).card
  · have hh : 2 ≤ (labels A s z).card := by rw [labels_card hv]; omega
    have hu := many_used hv hd hs (card_pos.mp (show 0 < (labels A s z).card by omega))
    rw [if_pos hh] at hu
    have hA := used_unused A s z
    omega
  · omega

private lemma split_partition (hu : U ⊆ A ∩ B) (hv : V ⊆ A \ B) :
    U ∪ V ⊆ A ∧ (U ∪ V) ∩ B = U ∧ (U ∪ V) \ B = V := by
  refine ⟨union_subset (hu.trans inter_subset_left) (hv.trans sdiff_subset), ?_, ?_⟩
  · ext x
    rw [mem_inter, mem_union]
    have h1 : x ∈ U → x ∈ B := fun hx => (mem_inter.mp (hu hx)).2
    have h2 : x ∈ V → x ∉ B := fun hx => (mem_sdiff.mp (hv hx)).2
    tauto
  · ext x
    rw [mem_sdiff, mem_union]
    have h1 : x ∈ U → x ∈ B := fun hx => (mem_inter.mp (hu hx)).2
    have h2 : x ∈ V → x ∉ B := fun hx => (mem_sdiff.mp (hv hx)).2
    tauto

private lemma restore_partition (A B : Finset G) (s i r t : ℕ) :
    (A.powerset.filter fun C => r + C.card + 2 = s ∧ t + (C ∩ B).card = i).card =
      if t ≤ i ∧ r + i + 2 ≤ s + t then
        (A ∩ B).card.choose (i - t) * (A \ B).card.choose (s + t - r - i - 2)
      else 0 := by
  split
  · rename_i hcnd
    rw [← card_powersetCard, ← card_powersetCard, ← card_product]
    refine card_bij' (fun C _ => (C ∩ B, C \ B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro C hC
      obtain ⟨hc, he, hf⟩ := mem_filter.mp hC
      have hh := card_sdiff_add_card_inter C B
      have hc' := mem_powerset.mp hc
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_inter hc' Subset.rfl,
        by dsimp only; omega⟩,
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff hc' Subset.rfl, by dsimp only; omega⟩⟩
    · rintro ⟨U, V⟩ hp
      obtain ⟨⟨hu, heu⟩, ⟨hv, hev⟩⟩ := (mem_product.trans (and_congr mem_powersetCard
        mem_powersetCard)).mp hp
      obtain ⟨hs, h1, h2⟩ := split_partition hu hv
      have hh := card_sdiff_add_card_inter (U ∪ V) B
      rw [h1, h2] at hh
      refine mem_filter.mpr ⟨mem_powerset.mpr hs, by dsimp only at *; omega, ?_⟩
      change t + ((U ∪ V) ∩ B).card = i
      rw [h1]; omega
    · intro C _
      exact (union_comm _ _).trans (sdiff_union_inter ..)
    · rintro ⟨U, V⟩ hp
      obtain ⟨hu, hv⟩ := mem_product.mp hp
      obtain ⟨_, h1, h2⟩ := split_partition (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hv).1
      exact Prod.ext h1 h2
  · rename_i hcnd
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun C hC => ?_
    obtain ⟨_, he, hf⟩ := mem_filter.mp hC
    have hh := card_sdiff_add_card_inter C B
    omega

private lemma pair_inter_card (hne : a ≠ b) (C : Finset G) :
    (C ∩ {b, a}).card = (if b ∈ C then 1 else 0) + (if a ∈ C then 1 else 0) := by
  by_cases hb : b ∈ C
  · rw [inter_insert_of_mem hb, card_insert_of_notMem (by simp [hne.symm])]
    by_cases ha : a ∈ C <;> simp [hb, ha]
  · rw [inter_insert_of_notMem hb]
    by_cases ha : a ∈ C <;> simp [hb, ha]

private def restored (A : Finset G) (b a : G) (P Q : Finset G) (s i : ℕ) : Finset (Finset G) :=
  (A \ (P ∪ Q)).powerset.filter fun C =>
    P.card + C.card + 2 = s ∧ rowType b a P Q + (C ∩ {b, a}).card = i

private lemma mem_restored :
    C ∈ restored A b a P Q s i ↔ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C ∧
      P.card + C.card + 2 = s ∧ rowType b a P Q + (C ∩ {b, a}).card = i := by
  rw [restored, mem_filter, mem_powerset]
  have hh : C ⊆ A \ (P ∪ Q) ↔ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C := by
    constructor
    · intro hsub
      exact ⟨hsub.trans sdiff_subset, disjoint_left.mpr fun _ hp hc =>
        (mem_sdiff.mp (hsub hc)).2 (mem_union.mpr (.inl hp)), disjoint_left.mpr fun _ hq hc =>
        (mem_sdiff.mp (hsub hc)).2 (mem_union.mpr (.inr hq))⟩
    · rintro ⟨hsub, hp, hq⟩ x hx
      exact mem_sdiff.mpr ⟨hsub hx, fun hy => (mem_union.mp hy).elim
        (fun k => disjoint_left.mp hp k hx) (fun k => disjoint_left.mp hq k hx)⟩
  rw [hh]
  tauto

private lemma rowType_union (b a : G) (hne : a ≠ b) (hp : Disjoint P C) (hq : Disjoint Q C) :
    rowType b a (P ∪ C) (Q ∪ C) = rowType b a P Q + (C ∩ {b, a}).card := by
  rw [pair_inter_card hne]
  have hb' : b ∈ P → b ∉ C := fun h => disjoint_left.mp hp h
  have ha' : a ∈ Q → a ∉ C := fun h => disjoint_left.mp hq h
  simp only [rowType, mem_union]
  split_ifs <;> first | omega | tauto

private lemma FullRow.restore_sizes (hr : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    ((A \ (P ∪ Q)) ∩ {b, a}).card = 2 - rowType b a P Q ∧
    ((A \ (P ∪ Q)) \ {b, a}).card = A.card + rowType b a P Q - 2 - 2 * P.card := by
  have e : (A \ (P ∪ Q)) \ {b, a} = A \ (insert b P ∪ insert a Q) := by
    ext x
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
    tauto
  have hp := card_sdiff_add_card_eq_card
    (union_subset (insert_subset hb hr.pos) (insert_subset ha hr.neg))
  rw [card_union_of_disjoint (hr.pinned hv hb ha hne)] at hp
  have hu := card_sdiff_add_card_eq_card (union_subset hr.pos hr.neg)
  rw [card_union_of_disjoint hr.disj] at hu
  have hh := card_sdiff_add_card_inter (A \ (P ∪ Q)) {b, a}
  rw [e] at hh ⊢
  have h1 := card_insert_indicator b P
  have h2 := card_insert_indicator a Q
  have h3 := hr.balanced
  unfold rowType
  omega

private theorem restored_card (hr : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) (s i : ℕ) :
    (restored A b a P Q s i).card = restorations A.card s (rowType b a P Q) P.card i := by
  obtain ⟨h1, h2⟩ := hr.restore_sizes hv hb ha hne
  rw [restored, restore_partition, h1, h2, restorations]

private abbrev MaskParts (G : Type*) := Σ _ : Finset G × Finset G, Finset G

private def splitParts (U V : Finset G) : MaskParts G := ⟨(U \ V, V \ U), U ∩ V⟩

private lemma splitParts_left (hd : Disjoint P Q) (hc : Disjoint P C) :
    (P ∪ C) \ (Q ∪ C) = P := by
  ext x
  simp only [mem_sdiff, mem_union]
  have h1 : x ∈ P → x ∉ Q := fun h => disjoint_left.mp hd h
  have h2 : x ∈ P → x ∉ C := fun h => disjoint_left.mp hc h
  tauto

private lemma splitParts_rev (hd : Disjoint P Q) (hp : Disjoint P C) (hq : Disjoint Q C) :
    splitParts (P ∪ C) (Q ∪ C) = ⟨(P, Q), C⟩ := by
  have eq : (P ∪ C) ∩ (Q ∪ C) = C := by
    ext x
    simp only [mem_inter, mem_union]
    have h1 : x ∈ P → x ∉ Q := fun h => disjoint_left.mp hd h
    tauto
  rw [splitParts, splitParts_left hd hp, splitParts_left hd.symm hq, eq]

private def witnesses (A : Finset G) (b a : G) (s i : ℕ) : Finset (MaskParts G) :=
  (full A b a).sigma fun m => restored A b a m.1 m.2 s i

private lemma mem_witnesses :
    (⟨(P, Q), C⟩ : MaskParts G) ∈ witnesses A b a s i ↔
      FullRow A b a P Q ∧ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C ∧
        P.card + C.card + 2 = s ∧ rowType b a P Q + (C ∩ {b, a}).card = i := by
  simp only [witnesses, mem_sigma, mem_full, mem_restored]

private lemma splitParts_mem (hne : a ≠ b) (hu : U ⊆ A) (hv' : V ⊆ A)
    (he : dblStamp b U = (z, s)) (hf : dblStamp a V = (z, s))
    (hi : rowType b a U V = i) :
    splitParts U V ∈ witnesses A b a s i := by
  have h1 : Disjoint (U \ V) (U ∩ V) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_inter.mp h').2
  have h2 : Disjoint (V \ U) (U ∩ V) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_inter.mp h').1
  have hr := rowType_union b a hne h1 h2
  rw [sdiff_union_inter, inter_comm U V, sdiff_union_inter, inter_comm V U] at hr
  apply mem_witnesses.mpr
  refine ⟨⟨sdiff_subset.trans hu, sdiff_subset.trans hv', ?_, cancel_masks (he.trans hf.symm)⟩,
    inter_subset_left.trans hu, h1, h2, ?_, hr.symm.trans hi⟩
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  · rw [card_sdiff_add_card_inter]
    exact card_mask he

private lemma FullRow.restore_equal (hr : FullRow A b a P Q) (hp : Disjoint P C)
    (hq : Disjoint Q C) :
    dblStamp b (P ∪ C) = dblStamp a (Q ∪ C) := by
  have e1 := val_complement (A := P ∪ C) (S := C) subset_union_right
  have e2 := val_complement (A := Q ∪ C) (S := C) subset_union_right
  rw [union_sdiff_cancel_right hp] at e1
  rw [union_sdiff_cancel_right hq] at e2
  unfold dblStamp
  rw [← e1, ← e2, add_right_comm, add_right_comm _ _ (a + a, 2)]
  exact congrArg (· + wordVal C.val) hr.equal

private def toSum (b : G) (p : MaskParts G) : G := (dblStamp b (p.1.1 ∪ p.2)).1

private lemma witness_masks {p : MaskParts G} (hp : p ∈ witnesses A b a s i) :
    p.1.1 ∪ p.2 ⊆ A ∧ p.1.2 ∪ p.2 ⊆ A ∧
    dblStamp b (p.1.1 ∪ p.2) = (toSum b p, s) ∧ dblStamp a (p.1.2 ∪ p.2) = (toSum b p, s) ∧
    splitParts (p.1.1 ∪ p.2) (p.1.2 ∪ p.2) = p := by
  rcases p with ⟨⟨P, Q⟩, C⟩
  obtain ⟨hr, hs, hp', hq', hl, _⟩ := mem_witnesses.mp hp
  have eq : dblStamp b (P ∪ C) = (toSum b ⟨(P, Q), C⟩, s) := by
    refine Prod.ext rfl ?_
    change (P ∪ C).card + 2 = s
    rw [card_union_of_disjoint hp', hl]
  exact ⟨union_subset hr.pos hs, union_subset hr.neg hs, eq,
    (hr.restore_equal hp' hq').symm.trans eq, splitParts_rev hr.disj hp' hq'⟩

private lemma witness_injective (hv : UniqueSums A) {p q : MaskParts G}
    (hp : p ∈ witnesses A b a s i) (hq : q ∈ witnesses A b a s i)
    (heq : toSum b p = toSum b q) : p = q := by
  obtain ⟨hu1, hv1, e1, f1, g1⟩ := witness_masks hp
  obtain ⟨hu2, hv2, e2, f2, g2⟩ := witness_masks hq
  rw [heq] at e1 f1
  rw [unique_mask hv hu1 hu2 (e1.trans e2.symm),
    unique_mask hv hv1 hv2 (f1.trans f2.symm)] at g1
  exact g1.symm.trans g2

private def labelType (A : Finset G) (s : ℕ) (z b a : G) :=
  rowType b a (triple A s z) (triple A s z)

private lemma labelType_eq (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hu : U ⊆ A) (hv' : V ⊆ A)
    (he : dblStamp b U = (z, s)) (hf : dblStamp a V = (z, s)) :
    labelType A s z b a = rowType b a U V := by
  simp only [labelType, rowType, triple_mask_iff hv hb hu he, triple_mask_iff hv ha hv' hf]

private lemma rowType_sum (hd : Disjoint P T) (b : G) (i : ℕ) :
    (∑ a ∈ (P ∪ T).erase b, if rowType b a T T = i then 1 else 0) =
      (P.erase b).card * (if (if b ∈ T then 1 else 0) = i then 1 else 0) +
      (T.erase b).card * (if (if b ∈ T then 1 else 0) + 1 = i then 1 else 0) := by
  rw [erase_union_distrib, sum_union (hd.mono (erase_subset ..) (erase_subset ..))]
  simp only [← smul_eq_mul, ← sum_const]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => ?_)
  · simp [rowType, show a ∉ T from disjoint_left.mp hd (mem_erase.mp ha).2]
  · simp [rowType, (mem_erase.mp ha).2]

private lemma ordered_pairs (hd : Disjoint P T) (i : ℕ) :
    (∑ b ∈ P ∪ T, ∑ a ∈ (P ∪ T).erase b, if rowType b a T T = i then 1 else 0) =
      2 * localMoment i P.card T.card := by
  calc
    _ = (∑ _b ∈ P, ((P.card - 1) * (if 0 = i then 1 else 0) +
            T.card * (if 1 = i then 1 else 0))) +
        (∑ _b ∈ T, (P.card * (if 1 = i then 1 else 0) +
            (T.card - 1) * (if 2 = i then 1 else 0))) := by
      rw [sum_union hd]
      refine congrArg₂ (· + ·) (sum_congr rfl fun b hb => ?_) (sum_congr rfl fun b hb => ?_)
      · have ht := disjoint_left.mp hd hb
        rw [rowType_sum hd, card_erase_of_mem hb, erase_eq_of_notMem ht, if_neg ht]
      · have hp := disjoint_left.mp hd.symm hb
        rw [rowType_sum hd, card_erase_of_mem hb, erase_eq_of_notMem hp, if_pos hb]
    _ = _ := by
      rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      by_cases h0 : i = 0
      · subst i; simp [localMoment, two_pairs]
      by_cases h1 : i = 1
      · subst i; simp [localMoment]; ring
      by_cases h2 : i = 2
      · subst i; simp [localMoment, two_pairs]
      simp [localMoment, h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]

private lemma restrict_ordered (hsub : B ⊆ A) (f : G → G → ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, if b ∈ B ∧ a ∈ B then f b a else 0) =
      ∑ b ∈ B, ∑ a ∈ B.erase b, f b a := by
  calc
    _ = ∑ b ∈ B, ∑ a ∈ A.erase b, if b ∈ B ∧ a ∈ B then f b a else 0 := by
      symm
      exact sum_subset hsub fun b _ hb => by simp [hb]
    _ = _ := by
      refine sum_congr rfl fun b hb => ?_
      calc
        _ = ∑ a ∈ B.erase b, if b ∈ B ∧ a ∈ B then f b a else 0 := by
          symm
          refine sum_subset (erase_subset_erase b hsub) fun a ha ha' => ?_
          have hn : a ∉ B := fun hm => ha' (mem_erase.mpr ⟨(mem_erase.mp ha).1, hm⟩)
          simp [hn]
        _ = _ := sum_congr rfl fun a ha => by simp [hb, (mem_erase.mp ha).2]

private def fullRank (b a : G) (m : Finset G × Finset G) :=
  (rowType b a m.1 m.2, m.1.card)

private lemma fullAt_eq (A : Finset G) (b a : G) (tr : ℕ × ℕ) :
    fullAt A b a tr.1 tr.2 = (full A b a).filter fun m => fullRank b a m = tr := by
  rcases tr with ⟨t, r⟩
  simp only [fullAt, fullRank, Prod.mk.injEq]

private lemma fullRank_mem (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A)
    (ha : a ∈ A) (hne : a ≠ b) :
    ∀ p ∈ full A b a, fullRank b a p ∈ (myRanks A.card).toFinset := by
  intro p hp
  have hr := mem_full.mp hp
  exact ranks_iff.mpr ⟨rowType_le .., hr.positive hd hb ha hne, hr.size hv hb ha hne⟩

private lemma fullRank_sum (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (f : ℕ × ℕ → ℕ) :
    (∑ p ∈ full A b a, f (fullRank b a p)) =
      ∑ tr ∈ (myRanks A.card).toFinset, (fullAt A b a tr.1 tr.2).card * f tr := by
  rw [← sum_fiberwise_of_maps_to' (fullRank_mem hv hd hb ha hne) f]
  exact sum_congr rfl fun tr _ => by rw [fullAt_eq, sum_const, smul_eq_mul]

private lemma fullCount_sum (A : Finset G) (f : ℕ × ℕ → ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, ∑ tr ∈ (myRanks A.card).toFinset,
      (fullAt A b a tr.1 tr.2).card * f tr) =
      ∑ tr ∈ (myRanks A.card).toFinset, fullCount A tr.1 tr.2 * f tr := by
  simp only [sum_comm (s := A.erase _) (t := (myRanks A.card).toFinset)]
  rw [sum_comm]
  simp only [fullCount, sum_mul]

private lemma stamp_pair (b : G) (hS : S.card = k) :
    stamp S b = ((stamp S b).1, k + 1) :=
  Prod.ext rfl (congrArg (· + 1) hS)

private lemma double_pair (b : G) (hS : S.card = h) :
    dblStamp b S = ((dblStamp b S).1, h + 2) :=
  Prod.ext rfl (congrArg (· + 2) hS)

private def samples (A : Finset G) (b a : G) (k : ℕ) :=
  (A.powersetCard k).filter fun S => b ∈ S ∧ a ∉ S

private lemma mem_samples : S ∈ samples A b a k ↔ S ⊆ A ∧ S.card = k ∧ b ∈ S ∧ a ∉ S := by
  rw [samples, mem_filter, mem_powersetCard]; tauto

private def cutSum (A : Finset G) (k : ℕ) (f : G → G → Finset G → ℕ) :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ S ∈ samples A b a k, f b a S

private lemma cutSum_eq (A : Finset G) (k : ℕ) (f : G → G → Finset G → ℕ) :
    cutSum A k f = ∑ S ∈ A.powersetCard k, ∑ b ∈ S, ∑ a ∈ A \ S, f b a S := by
  unfold cutSum samples
  simp only [sum_filter, sum_comm (s := A.erase _) (t := A.powersetCard k)]
  rw [sum_comm]
  refine sum_congr rfl fun S hs => ?_
  have hS := (mem_powersetCard.mp hs).1
  calc
    _ = ∑ b ∈ S, ∑ a ∈ A.erase b, if b ∈ S ∧ a ∉ S then f b a S else 0 :=
      (sum_subset hS fun b _ hb => by simp [hb]).symm
    _ = _ := by
      refine sum_congr rfl fun b hb => ?_
      have he : (A.erase b).filter (fun a => a ∉ S) = A \ S := by
        ext a
        simp only [mem_filter, mem_erase, mem_sdiff]
        exact ⟨fun hh => ⟨hh.1.2, hh.2⟩, fun hh => ⟨⟨fun e => hh.2 (e.symm ▸ hb), hh.1⟩, hh.2⟩⟩
      simp only [hb, true_and, ← sum_filter, he]

private lemma total_samples (hk : 1 ≤ k) (hn : k < A.card) :
    cutSum A k (fun _ _ _ => 1) = sampleSize A.card k := by
  rw [cutSum_eq, sample_card hk hn, ← card_powersetCard, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨hS, hc⟩ := mem_powersetCard.mp hs
  rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_sdiff_of_subset hS, hc, mul_one]

private lemma complement_samples (hb : b ∈ A) (ha : a ∈ A) (hn : k ≤ A.card)
    (f : Finset G → ℕ) :
    (∑ S ∈ samples A b a k, f (A \ S)) = ∑ T ∈ samples A a b (A.card - k), f T := by
  refine sum_bij' (fun S _ => A \ S) (fun T _ => A \ T) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hs
    obtain ⟨hS, hc, hb', ha'⟩ := mem_samples.mp hs
    exact mem_samples.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hS, hc],
      mem_sdiff.mpr ⟨ha, ha'⟩, fun h => (mem_sdiff.mp h).2 hb'⟩
  · intro T ht
    obtain ⟨hT, hc, ha', hb'⟩ := mem_samples.mp ht
    exact mem_samples.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hT, hc, Nat.sub_sub_self hn],
      mem_sdiff.mpr ⟨hb, hb'⟩, fun h => (mem_sdiff.mp h).2 ha'⟩
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_samples.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_samples.mp h).1

private lemma cutSum_complement (hn : k ≤ A.card) (f : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => f a b (A \ S)) = cutSum A (A.card - k) f := by
  unfold cutSum
  calc
    _ = ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ T ∈ samples A a b (A.card - k), f a b T := by
      refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
      exact complement_samples hb (mem_erase.mp ha).2 hn (f a b)
    _ = _ := by
      rw [sum_sigma' A, sum_sigma' A]
      refine sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      all_goals
        intro p hp
        obtain ⟨h1, h2⟩ := mem_sigma.mp hp
        obtain ⟨hne, h3⟩ := mem_erase.mp h2
        exact mem_sigma.mpr ⟨h3, mem_erase.mpr ⟨hne.symm, h1⟩⟩

private def unusedFlag (A : Finset G) (b a : G) (S : Finset G) :=
  if Used A a (stamp S b) then 0 else 1

private lemma subset_used (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ S) :
    Used A a (stamp S b) := by
  rw [stamp, ← val_cons_word]
  exact used_of_mem ((Supported.of_sub hs).cons (hs hb)) (by simp [ha])

private lemma unusedFlag_sum (A : Finset G) (k : ℕ) :
    cutSum A k (unusedFlag A) = unusedNum A k := by
  rw [cutSum_eq, unusedNum]
  refine sum_congr rfl fun S hs => sum_congr rfl fun b hb => ?_
  obtain ⟨hS, hc⟩ := mem_powersetCard.mp hs
  have he : (A \ S).filter (fun a => ¬ Used A a (stamp S b)) =
      unused A (k + 1) (stamp S b).1 := by
    ext a
    rw [unused, mem_filter, mem_filter, mem_sdiff, ← stamp_pair b hc]
    exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh =>
      ⟨⟨hh.1, fun hm => hh.2 (subset_used hS hb hm)⟩, hh.2⟩⟩
  rw [← he, card_filter]
  exact sum_congr rfl fun a _ => by simp [unusedFlag]

private lemma unusedNum_le (hk : 1 ≤ k) (hn : k < A.card) : unusedNum A k ≤ sampleSize A.card k := by
  rw [← unusedFlag_sum, ← total_samples hk hn]
  unfold cutSum
  refine sum_le_sum fun b _ => sum_le_sum fun a _ => sum_le_sum fun S _ => ?_
  unfold unusedFlag
  split <;> simp

private lemma qValue_bounds (A : Finset G) (k : ℕ) : 0 ≤ qValue A k ∧ qValue A k ≤ 1 := by
  unfold qValue
  split
  · rename_i h
    have hc : (0 : ℚ) < (sampleSize A.card k : ℚ) := by exact_mod_cast sample_pos h.1 h.2
    exact ⟨div_nonneg (by positivity) hc.le,
      (div_le_one hc).mpr (by exact_mod_cast unusedNum_le h.1 h.2)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma delete_count (ha : a ∈ A) (hk : 1 ≤ k) (hn : k ≤ A.card)
    (f : Finset G → ℕ) :
    (∑ S ∈ samples A b a k, ∑ u ∈ S.erase b, f (S.erase u)) =
      (A.card - k) * ∑ T ∈ samples A b a (k - 1), f T := by
  calc
    _ = ∑ T ∈ samples A b a (k - 1), ∑ _u ∈ (A \ T).erase a, f T := by
      rw [sum_sigma', sum_sigma' (samples A b a (k - 1))]
      refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩)
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨S, u⟩ hm
        obtain ⟨hs, hu⟩ := mem_sigma.mp hm
        obtain ⟨hs, hc, hb, ha'⟩ := mem_samples.mp hs
        obtain ⟨hne, hu⟩ := mem_erase.mp hu
        exact mem_sigma.mpr ⟨mem_samples.mpr ⟨(erase_subset ..).trans hs,
          by rw [card_erase_of_mem hu, hc], mem_erase.mpr ⟨hne.symm, hb⟩,
          fun h => ha' (mem_erase.mp h).2⟩,
          mem_erase.mpr ⟨fun h => ha' (h ▸ hu),
          mem_sdiff.mpr ⟨hs hu, notMem_erase u S⟩⟩⟩
      · rintro ⟨T, u⟩ hm
        obtain ⟨ht, hu⟩ := mem_sigma.mp hm
        obtain ⟨ht, hc, hb, ha'⟩ := mem_samples.mp ht
        obtain ⟨hne, hu⟩ := mem_erase.mp hu
        obtain ⟨hu, hout⟩ := mem_sdiff.mp hu
        exact mem_sigma.mpr ⟨mem_samples.mpr ⟨insert_subset hu ht,
          by rw [card_insert_of_notMem hout, hc, Nat.sub_add_cancel hk], mem_insert_of_mem hb,
          by simp [hne.symm, ha']⟩,
          mem_erase.mpr ⟨fun h => hout (h.symm ▸ hb), mem_insert_self ..⟩⟩
      · rintro ⟨S, u⟩ hm
        have h' := (mem_erase.mp (mem_sigma.mp hm).2).2
        change Sigma.mk (β := fun _ : Finset G => G) (insert u (S.erase u)) u = ⟨S, u⟩
        rw [insert_erase h']
      · rintro ⟨T, u⟩ hm
        have h' := (mem_sdiff.mp (mem_erase.mp (mem_sigma.mp hm).2).2).2
        change Sigma.mk (β := fun _ : Finset G => G) ((insert u T).erase u) u = ⟨T, u⟩
        rw [erase_insert h']
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun T ht => ?_
      obtain ⟨ht, hc, _, ha'⟩ := mem_samples.mp ht
      rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_sdiff.mpr ⟨ha, ha'⟩),
        card_sdiff_of_subset ht, hc, show A.card - (k - 1) - 1 = A.card - k by omega]

private def deletedCount (A : Finset G) (b a : G) (S : Finset G) :=
  ∑ u ∈ S.erase b, unusedFlag A b a (S.erase u)

private theorem deletion_sum (hk : 1 ≤ k) (hn : k ≤ A.card) :
    cutSum A k (deletedCount A) = (A.card - k) * unusedNum A (k - 1) := by
  rw [← unusedFlag_sum]
  unfold cutSum
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a ha => delete_count (mem_erase.mp ha).2 hk hn (unusedFlag A b a)

private lemma stamp_erase (hu : u ∈ S) (b : G) :
    stamp (S.erase u) b + (u, 1) = stamp S b := by
  unfold stamp
  rw [add_right_comm, ← val_cons_word, erase_val, Multiset.cons_erase hu]

private lemma used_after (hs : S ⊆ A) (hu : u ∈ S) (h : Used A a (stamp (S.erase u) b)) :
    Used A a (stamp S b) := by
  obtain ⟨w, hw, he⟩ := h
  refine ⟨u ::ₘ w, hw.cons (hs hu), ?_⟩
  rw [Multiset.cons_swap, val_cons_word, he, stamp_erase hu]

private lemma deleted_at_pivot (hv : UniqueSums A) (hs : S ⊆ A) (hu : u ∈ S)
    (ht : T ⊆ A) (hout : u ∉ T) (he : stamp T a = stamp S b) :
    ¬ Used A a (stamp (S.erase u) b) := by
  rintro ⟨w, hw, e⟩
  have eq : wordVal T.val = wordVal (u ::ₘ w) := by
    apply add_right_cancel (b := (a, 1))
    change stamp T a = _
    rw [he, ← stamp_erase hu, ← e, val_cons_word, val_cons_word, add_right_comm]
  have hh := hv (val_le_iff.mpr ht) (hw.cons (hs hu)) eq
  apply hout
  change u ∈ T.val
  rw [hh]
  exact Multiset.mem_cons_self ..

private lemma unused_deletes (hs : S ⊆ A) (hb : b ∈ S) (hc : S.card = k) :
    (k - 1) * unusedFlag A b a S ≤ deletedCount A b a S := by
  by_cases hu : Used A a (stamp S b)
  · simp [unusedFlag, hu]
  rw [deletedCount, unusedFlag, if_neg hu, mul_one]
  calc
    _ = ∑ _u ∈ S.erase b, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hb, hc]
    _ ≤ _ := sum_le_sum fun u hu' => by
      rw [unusedFlag, if_neg fun e => hu (used_after hs (mem_erase.mp hu').2 e)]

private def markFirst (b : G) (p : MaskParts G) := insert b (p.1.1 ∪ p.2)
private def markSecond (a : G) (p : MaskParts G) := insert a (p.1.2 ∪ p.2)

private lemma plain_witness {p : MaskParts G} (hne : a ≠ b) (hp : p ∈ witnesses A b a (k + 1) 0) :
    b ∉ p.1.1 ∪ p.2 ∧ a ∉ p.1.2 ∪ p.2 := by
  rcases p with ⟨⟨P, Q⟩, C⟩
  obtain ⟨_, _, hp', hq', _, hi⟩ := mem_witnesses.mp hp
  have he := (rowType_union b a hne hp' hq').trans hi
  simp only [rowType, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false] at he
  exact he

private lemma markFirst_stamp {p : MaskParts G} (hne : a ≠ b) (hp : p ∈ witnesses A b a (k + 1) 0) :
    stamp (markFirst b p) b = (toSum b p, k + 1) := by
  rw [markFirst, stamp_to_dblStamp (mem_insert_self ..), erase_insert (plain_witness hne hp).1]
  exact (witness_masks hp).2.2.1

private lemma markSecond_stamp {p : MaskParts G} (hne : a ≠ b) (hp : p ∈ witnesses A b a (k + 1) 0) :
    stamp (markSecond a p) a = stamp (markFirst b p) b := by
  rw [markFirst_stamp hne hp, markSecond, stamp_to_dblStamp (mem_insert_self ..),
    erase_insert (plain_witness hne hp).2]
  exact (witness_masks hp).2.2.2.1

private lemma markFirst_mem {p : MaskParts G} (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (hp : p ∈ witnesses A b a (k + 1) 0) : markFirst b p ∈ samples A b a k := by
  obtain ⟨hu, hv', e, f, _⟩ := witness_masks hp
  obtain ⟨hb', ha'⟩ := plain_witness hne hp
  have hc := card_mask e
  have hout := avoids_plain hv ha hb hv' hu ha' (f.trans e.symm)
  exact mem_samples.mpr ⟨insert_subset hb hu, by
    rw [markFirst, card_insert_of_notMem hb']; omega, mem_insert_self ..,
    by simp only [markFirst, mem_insert, not_or]; exact ⟨hne, hout⟩⟩

private lemma markSecond_mem {p : MaskParts G} (ha : a ∈ A) (hp : p ∈ witnesses A b a (k + 1) 0) :
    markSecond a p ⊆ A := insert_subset ha (witness_masks hp).2.1

private lemma forced_deletions {p : MaskParts G} (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (hp : p ∈ witnesses A b a (k + 1) 0) :
    p.1.1.card ≤ deletedCount A b a (markFirst b p) := by
  have hS := (mem_samples.mp (markFirst_mem hv hb ha hne hp)).1
  have hT := markSecond_mem ha hp
  have he := markSecond_stamp hne hp
  have h1 : p.1.1 ⊆ (markFirst b p).erase b := by
    rw [markFirst, erase_insert (plain_witness hne hp).1]
    exact subset_union_left
  have h2 : Disjoint p.1.1 (markSecond a p) := by
    rcases p with ⟨⟨P, Q⟩, C⟩
    obtain ⟨hr, _, hp', _, _, _⟩ := mem_witnesses.mp hp
    exact disjoint_insert_right.mpr ⟨hr.out_a hv hb ha, disjoint_union_right.mpr ⟨hr.disj, hp'⟩⟩
  calc
    _ = ∑ _u ∈ p.1.1, 1 := by simp
    _ = ∑ u ∈ p.1.1, unusedFlag A b a ((markFirst b p).erase u) := by
      refine sum_congr rfl fun u hu => ?_
      rw [unusedFlag, if_neg (deleted_at_pivot hv hS (mem_erase.mp (h1 hu)).2 hT
        (disjoint_left.mp h2 hu) he)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => Nat.zero_le _

private def hits (A : Finset G) (b a : G) (k : ℕ) (S : Finset G) :=
  (witnesses A b a (k + 1) 0).filter fun p => markFirst b p = S

private lemma hit_of_edge (hne : a ≠ b) (hs : S ∈ samples A b a k) (he : edge A S b a) :
    (hits A b a k S).Nonempty := by
  obtain ⟨hS, hc, hb, _⟩ := mem_samples.mp hs
  obtain ⟨_, T, hT, ha, hst⟩ := mem_filter.mp he
  let U := S.erase b
  let V := T.erase a
  have hU : U ⊆ A := (erase_subset ..).trans hS
  have hV : V ⊆ A := (erase_subset ..).trans hT
  have eqU : dblStamp b U = ((stamp S b).1, k + 1) :=
    (stamp_to_dblStamp hb).symm.trans (stamp_pair b hc)
  have eqV : dblStamp a V = ((stamp S b).1, k + 1) :=
    (stamp_to_dblStamp ha).symm.trans (hst.trans (stamp_pair b hc))
  have hi : rowType b a U V = 0 := by simp [rowType, U, V]
  refine ⟨splitParts U V, mem_filter.mpr ⟨splitParts_mem hne hU hV eqU eqV hi, ?_⟩⟩
  change insert b (U \ V ∪ U ∩ V) = S
  rw [sdiff_union_inter]
  exact insert_erase hb

private lemma hit_singleton {p : MaskParts G} (hv : UniqueSums A) (hne : a ≠ b)
    (hp : p ∈ hits A b a k S) : hits A b a k S = {p} := by
  ext q
  rw [mem_singleton]
  constructor
  · intro hq
    obtain ⟨hp, ep⟩ := mem_filter.mp hp
    obtain ⟨hq, eq⟩ := mem_filter.mp hq
    apply witness_injective hv hq hp
    have ep' := markFirst_stamp hne hp
    have eq' := markFirst_stamp hne hq
    rw [ep] at ep'
    rw [eq] at eq'
    exact (Prod.mk.inj (eq'.symm.trans ep')).1
  · rintro rfl; exact hp

private def hitSum (A : Finset G) (k : ℕ) (f : ℕ → ℕ) (b a : G) (S : Finset G) :=
  ∑ p ∈ hits A b a k S, f p.1.1.card

private lemma complement_bound (hv : UniqueSums A) (ha : a ∈ A) (hne : a ≠ b)
    (hs : S ∈ samples A b a k) :
    1 ≤ unusedFlag A b a S + unusedFlag A a b (A \ S) + hitSum A k (fun _ => 1) b a S := by
  obtain ⟨hS, _, hb, ha'⟩ := mem_samples.mp hs
  unfold unusedFlag
  split_ifs with h1 h2
  · have hh := hit_of_edge hne hs (edge_of_used hv hS hb (mem_sdiff.mpr ⟨ha, ha'⟩) h1 h2)
    simpa [hitSum] using card_pos.mpr hh
  all_goals omega

private lemma deletion_bound (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (hs : S ∈ samples A b a k) :
    (k - 1) * unusedFlag A b a S + hitSum A k id b a S ≤ deletedCount A b a S := by
  by_cases hh : (hits A b a k S).Nonempty
  · obtain ⟨p, hp⟩ := hh
    rw [hitSum, hit_singleton hv hne hp, sum_singleton, id_eq]
    obtain ⟨hw, rfl⟩ := mem_filter.mp hp
    have hu : Used A a (stamp (markFirst b p) b) := by
      rw [← markSecond_stamp hne hw]
      exact subset_used (markSecond_mem ha hw) (mem_insert_self ..) (mem_insert_self ..)
    rw [unusedFlag, if_pos hu, mul_zero, zero_add]
    exact forced_deletions hv hb ha hne hw
  · obtain ⟨hS, hc, hb', _⟩ := mem_samples.mp hs
    rw [hitSum, not_nonempty_iff_eq_empty.mp hh, sum_empty, add_zero]
    exact unused_deletes hS hb' hc

private lemma hitSum_eq (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (k : ℕ) (f : ℕ → ℕ) :
    (∑ S ∈ samples A b a k, hitSum A k f b a S) =
      ∑ tr ∈ (myRanks A.card).toFinset, (fullAt A b a tr.1 tr.2).card *
        (edgeChoices A.card k tr.1 tr.2 * f tr.2) := by
  have hm : ∀ p ∈ witnesses A b a (k + 1) 0, markFirst b p ∈ samples A b a k :=
    fun _ hp => markFirst_mem hv hb ha hne hp
  unfold hitSum hits
  rw [sum_fiberwise_of_maps_to hm, witnesses, sum_sigma]
  calc
    _ = ∑ m ∈ full A b a, (restorations A.card (k + 1) (rowType b a m.1 m.2) m.1.card 0 *
        f m.1.card) := by
      exact sum_congr rfl fun m hm => by
        dsimp only
        rw [sum_const, smul_eq_mul, restored_card (mem_full.mp hm) hv hb ha hne]
    _ = _ := by
      refine (fullRank_sum hv hd hb ha hne
        (fun tr => restorations A.card (k + 1) tr.1 tr.2 0 * f tr.2)).trans ?_
      exact sum_congr rfl fun tr ht => by rw [edgeChoices_eq ht]

private def edgeCount (A : Finset G) (k : ℕ) (f : ℕ → ℕ) :=
  ∑ tr ∈ (myRanks A.card).toFinset, fullCount A tr.1 tr.2 * (edgeChoices A.card k tr.1 tr.2 * f tr.2)

private lemma edgeCount_eq (hv : UniqueSums A) (hd : Doubling A) (k : ℕ) (f : ℕ → ℕ) :
    cutSum A k (hitSum A k f) = edgeCount A k f := by
  rw [cutSum, edgeCount, ← fullCount_sum A (fun tr => edgeChoices A.card k tr.1 tr.2 * f tr.2)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  exact hitSum_eq hv hd hb (mem_erase.mp ha).2 (mem_erase.mp ha).1 k f

private lemma cutSum_add (A : Finset G) (k : ℕ) (f g : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => f b a S + g b a S) = cutSum A k f + cutSum A k g := by
  simp only [cutSum, sum_add_distrib]

private lemma cutSum_mul (A : Finset G) (k c : ℕ) (f : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => c * f b a S) = c * cutSum A k f := by
  simp only [cutSum, mul_sum]

private lemma cutSum_mono {f g : G → G → Finset G → ℕ}
    (hle : ∀ b ∈ A, ∀ a ∈ A.erase b, ∀ S ∈ samples A b a k, f b a S ≤ g b a S) :
    cutSum A k f ≤ cutSum A k g := by
  unfold cutSum
  exact sum_le_sum fun b hb => sum_le_sum fun a ha => sum_le_sum (hle b hb a ha)

private theorem complement_raw (hv : UniqueSums A) (hd : Doubling A) (hk : 1 ≤ k) (hn : k < A.card) :
    sampleSize A.card k ≤ unusedNum A k + unusedNum A (A.card - k) + edgeCount A k (fun _ => 1) := by
  rw [← total_samples hk hn, ← unusedFlag_sum, ← unusedFlag_sum,
    ← cutSum_complement hn.le, ← edgeCount_eq hv hd, ← cutSum_add, ← cutSum_add]
  exact cutSum_mono fun b _ a ha _ hs =>
    complement_bound hv (mem_erase.mp ha).2 (mem_erase.mp ha).1 hs

private theorem deletion_raw (hv : UniqueSums A) (hd : Doubling A) (hk : 1 ≤ k) (hn : k < A.card) :
    (k - 1) * unusedNum A k + edgeCount A k id ≤ (A.card - k) * unusedNum A (k - 1) := by
  rw [← deletion_sum hk hn.le, ← unusedFlag_sum, ← edgeCount_eq hv hd, ← cutSum_mul, ← cutSum_add]
  exact cutSum_mono fun b hb a ha _ hs =>
    deletion_bound hv hb (mem_erase.mp ha).2 (mem_erase.mp ha).1 hs

private lemma ordinary_used (hv : UniqueSums A) (hz : z ∈ ordinary A s) :
    (used A s z).card = s := by
  obtain ⟨U, hu, hc, e⟩ := ordinary_iff.mp hz
  have eq : used A s z = U := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha, w, hw, hv'⟩ := mem_filter.mp ha
      have hh := hv (val_le_iff.mpr hu) (hw.cons ha)
        ((wordVal_subset hc e).trans hv'.symm)
      change a ∈ U.val
      rw [hh]
      exact Multiset.mem_cons_self ..
    · intro ha
      refine mem_filter.mpr ⟨hu ha, ?_⟩
      rw [← wordVal_subset hc e]
      exact used_of_mem (Supported.of_sub hu) ha
  rwa [eq]

variable [Fintype G]

private def sums (A : Finset G) (s : ℕ) : Finset G :=
  univ.filter fun z => ∃ w : Multiset G, Supported A w ∧ wordVal w = (z, s)

private def repeatedSet (A : Finset G) (s : ℕ) : Finset G := sums A s \ ordinary A s

private def bucket (A : Finset G) (s x y : ℕ) : Finset G :=
  (repeatedSet A s).filter fun z => (plain A s z).card = x ∧ (triple A s z).card = y

private def vacancyNum (A : Finset G) (s x : ℕ) : ℕ :=
  ∑ z ∈ repeatedSet A s with (plain A s z).card = x, (unused A s z).card

private def uValue (A : Finset G) (s : ℕ) : ℚ :=
  ((repeatedSet A s).card : ℚ) / scaleQ A.card

private def zValue (A : Finset G) (s x y : ℕ) : ℚ :=
  ((bucket A s x y).card : ℚ) / scaleQ A.card

private def vValue (A : Finset G) (s x : ℕ) : ℚ :=
  (vacancyNum A s x : ℚ) / ((A.card : ℚ) * scaleQ A.card)

private lemma sums_iff : z ∈ sums A s ↔
    ∃ w : Multiset G, Supported A w ∧ wordVal w = (z, s) := by simp [sums]

private lemma ordinary_subset (A : Finset G) (s : ℕ) : ordinary A s ⊆ sums A s := by
  intro z hz
  obtain ⟨U, hu, hc, e⟩ := ordinary_iff.mp hz
  exact sums_iff.mpr ⟨U.val, Supported.of_sub hu, wordVal_subset hc e⟩

private theorem repeated_iff (hv : UniqueSums A) :
    z ∈ repeatedSet A s ↔
    ∃ w : Multiset G, Supported A w ∧ ¬ w.Nodup ∧ wordVal w = (z, s) := by
  constructor
  · intro hz
    obtain ⟨hz, ho⟩ := mem_sdiff.mp hz
    obtain ⟨w, hw, he⟩ := sums_iff.mp hz
    refine ⟨w, hw, fun h => ho ?_, he⟩
    exact ordinary_iff.mpr ⟨⟨w, h⟩, fun {_} hx => hw _ hx,
      congrArg Prod.snd he, congrArg Prod.fst he⟩
  · rintro ⟨w, hw, hd, he⟩
    refine mem_sdiff.mpr ⟨sums_iff.mpr ⟨w, hw, he⟩, fun ho => hd ?_⟩
    obtain ⟨U, hu, hc, e⟩ := ordinary_iff.mp ho
    have eq := hv (val_le_iff.mpr hu) hw ((wordVal_subset hc e).trans he.symm)
    exact eq ▸ U.nodup

private theorem layer_card (hv : UniqueSums A) (s : ℕ) :
    (sums A s).card = A.card.choose s + (repeatedSet A s).card := by
  rw [← ordinary_card hv s, add_comm]
  exact (card_sdiff_add_card_eq_card (ordinary_subset A s)).symm

private lemma repeated_disjoint (hv : UniqueSums A) (hs : s ≤ A.card) :
    Disjoint (repeatedSet A s) ((sums A (A.card - s)).image (A.val.sum - ·)) := by
  refine disjoint_left.mpr fun z hz hw => ?_
  obtain ⟨v, hvA, hd, hv'⟩ := (repeated_iff hv).mp hz
  obtain ⟨y, hy, hyz⟩ := mem_image.mp hw
  obtain ⟨w, hwA, hw'⟩ := sums_iff.mp hy
  have eq : wordVal A.val = wordVal (v + w) := by
    rw [val_add_word, hv', hw', ← hyz]
    exact Prod.ext (sub_add_cancel _ _).symm (Nat.add_sub_of_le hs).symm
  have hh := hv le_rfl (hvA.add hwA) eq
  exact hd (Multiset.nodup_of_le (hh.symm ▸ Multiset.le_add_right v w) A.nodup)

private theorem opposite_card (hv : UniqueSums A) (hs : s ≤ A.card) :
    (repeatedSet A s).card + (repeatedSet A (A.card - s)).card + A.card.choose s ≤ Fintype.card G := by
  have hh := card_le_univ
    (repeatedSet A s ∪ (sums A (A.card - s)).image (A.val.sum - ·))
  have hi : Function.Injective (fun y => A.val.sum - y) := fun _ _ he => sub_right_injective he
  rw [card_union_of_disjoint (repeated_disjoint hv hs), card_image_of_injective _ hi,
    layer_card hv, Nat.choose_symm hs] at hh
  omega

private theorem middle_card (hv : UniqueSums A) (hm : Fintype.card G < 2 ^ A.card)
    (hs : 2 * s = A.card) (hpos : 0 < s) :
    2 * (repeatedSet A s).card + A.card.choose s + 1 < 2 ^ A.card := by
  have h1 := (opposite_card hv (show s ≤ A.card by omega)).trans_lt hm
  rw [show A.card - s = s by omega] at h1
  obtain ⟨c, hc⟩ : 2 ∣ A.card.choose s := by
    rw [← hs]; exact Nat.two_dvd_centralBinom_of_one_le hpos
  obtain ⟨d, hd⟩ : 2 ∣ (2 : ℕ) ^ A.card := dvd_pow_self 2 (by omega)
  omega

private lemma repeated_of_mask (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z, s)) : z ∈ repeatedSet A s := by
  refine (repeated_iff hv).mpr ⟨b ::ₘ b ::ₘ U.val, ((Supported.of_sub hu).cons hb).cons hb,
    fun h => (Multiset.nodup_cons.mp h).1 (Multiset.mem_cons_self ..), ?_⟩
  exact (wordVal_double b U).trans he

private lemma stamp_repeated (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (e : stamp S b = (z, s)) : z ∈ repeatedSet A s := by
  refine repeated_of_mask hv (hs hb) ((erase_subset b S).trans hs) ?_
  rw [← stamp_to_dblStamp hb, e]

private def commonSums (A : Finset G) (b a : G) (s i : ℕ) : Finset G :=
  (repeatedSet A s).filter fun z =>
    b ∈ labels A s z ∧ a ∈ labels A s z ∧ labelType A s z b a = i

private theorem coincidence (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (s i : ℕ) :
    (commonSums A b a s i).card = (witnesses A b a s i).card := by
  symm
  refine card_bij (fun p _ => toSum b p) ?_ (fun _ hp _ hq h => witness_injective hv hp hq h) ?_
  · rintro ⟨⟨P, Q⟩, C⟩ hm
    obtain ⟨hu, hv', e, f, _⟩ := witness_masks hm
    obtain ⟨_, _, hp, hq, _, hi⟩ := mem_witnesses.mp hm
    exact mem_filter.mpr ⟨repeated_of_mask hv hb hu e, labels_iff.mpr ⟨hb, _, hu, e⟩,
      labels_iff.mpr ⟨ha, _, hv', f⟩, (labelType_eq hv hb ha hu hv' e f).trans
        ((rowType_union b a hne hp hq).trans hi)⟩
  · intro z hz
    obtain ⟨_, hb', ha', hi⟩ := mem_filter.mp hz
    obtain ⟨_, U, hu, e⟩ := labels_iff.mp hb'
    obtain ⟨_, V, hv', f⟩ := labels_iff.mp ha'
    rw [labelType_eq hv hb ha hu hv' e f] at hi
    refine ⟨splitParts U V, splitParts_mem hne hu hv' e f hi, ?_⟩
    change (dblStamp b (U \ V ∪ U ∩ V)).1 = z
    rw [sdiff_union_inter, e]

private theorem local_second (hv : UniqueSums A) (s i : ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, (commonSums A b a s i).card) =
      2 * ∑ z ∈ repeatedSet A s, localMoment i (plain A s z).card (triple A s z).card := by
  calc
    _ = ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ z ∈ repeatedSet A s,
        if b ∈ labels A s z ∧ a ∈ labels A s z then
          (if labelType A s z b a = i then 1 else 0) else 0 := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      rw [commonSums, card_filter]
      refine sum_congr rfl fun z _ => ?_
      split_ifs <;> first | rfl | tauto
    _ = _ := by
      simp only [sum_comm (s := A.erase _) (t := repeatedSet A s)]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [restrict_ordered (labels_subset A s z) (fun b a => if labelType A s z b a = i then 1 else 0)]
      exact ordered_pairs (labels_disjoint hv s z) i

private theorem second_moments (hv : UniqueSums A) (hd : Doubling A) (s i : ℕ) :
    2 * (∑ z ∈ repeatedSet A s, localMoment i (plain A s z).card (triple A s z).card) =
      ∑ tr ∈ (myRanks A.card).toFinset,
        fullCount A tr.1 tr.2 * restorations A.card s tr.1 tr.2 i := by
  rw [← local_second hv, ← fullCount_sum A (fun tr => restorations A.card s tr.1 tr.2 i)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  obtain ⟨hne, ha⟩ := mem_erase.mp ha
  rw [coincidence hv hb ha hne, witnesses, card_sigma,
    ← fullRank_sum hv hd hb ha hne (fun tr => restorations A.card s tr.1 tr.2 i)]
  exact sum_congr rfl fun p hp => restored_card (mem_full.mp hp) hv hb ha hne s i

private theorem plain_weighted (hv : UniqueSums A) (k : ℕ) (f : G → ℕ) :
    (∑ S ∈ A.powersetCard k, ∑ b ∈ S, f (stamp S b).1) =
      ∑ z ∈ repeatedSet A (k + 1), (plain A (k + 1) z).card * f z := by
  calc
    _ = ∑ m ∈ (A.powersetCard k).sigma (fun S => S), f (stamp m.1 m.2).1 := by rw [sum_sigma]
    _ = ∑ p ∈ (repeatedSet A (k + 1)).sigma (fun z => plain A (k + 1) z), f p.1 := by
      refine sum_bij (fun m _ => ⟨(stamp m.1 m.2).1, m.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨S, b⟩ hm
        obtain ⟨hs, hb⟩ := mem_sigma.mp hm
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hs
        exact mem_sigma.mpr ⟨stamp_repeated hv hs hb (stamp_pair b hc),
          mem_filter.mpr ⟨hs hb, S, hs, hb, stamp_pair b hc⟩⟩
      · rintro ⟨S, b⟩ hm ⟨T, a⟩ hn he
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp (mem_sigma.mp hm).1
        obtain ⟨ht, hd⟩ := mem_powersetCard.mp (mem_sigma.mp hn).1
        have hba : b = a := congrArg (fun p : Σ _ : G, G => p.2) he
        subst a
        have heq : stamp S b = stamp T b := by
          rw [stamp_pair b hc, stamp_pair b hd]
          exact Prod.ext (congrArg Sigma.fst he) rfl
        have hst := same_subset hv hs ht (add_right_cancel heq)
        change S = T at hst
        subst T; rfl
      · rintro ⟨z, b⟩ hz
        obtain ⟨_, S, hs, hb, e⟩ := mem_filter.mp (mem_sigma.mp hz).2
        have hc : S.card + 1 = k + 1 := congrArg Prod.snd e
        refine ⟨⟨S, b⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hs, Nat.add_right_cancel hc⟩, hb⟩, ?_⟩
        change Sigma.mk (β := fun _ : G => G) (stamp S b).1 b = ⟨z, b⟩
        rw [e]
    _ = _ := by rw [sum_sigma]; simp only [sum_const, smul_eq_mul]

private theorem first_plain (hv : UniqueSums A) (h : ℕ) (hn : 0 < A.card) :
    (∑ z ∈ repeatedSet A (h + 2), (plain A (h + 2) z).card) =
      A.card * (A.card - 1).choose h := by
  have hh := plain_weighted hv (h + 1) (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at hh
  rw [← hh]
  calc
    _ = ∑ _S ∈ A.powersetCard (h + 1), (h + 1) :=
      sum_congr rfl fun _ hs => (mem_powersetCard.mp hs).2
    _ = _ := by
      rw [sum_const, smul_eq_mul, card_powersetCard]
      have he := Nat.add_one_mul_choose_eq (A.card - 1) h
      rw [Nat.sub_add_cancel hn] at he
      exact he.symm

private theorem first_all (hv : UniqueSums A) (h : ℕ) :
    (∑ z ∈ repeatedSet A (h + 2), (labels A (h + 2) z).card) =
      A.card * A.card.choose h := by
  calc
    _ = ((repeatedSet A (h + 2)).sigma (fun z => labels A (h + 2) z)).card := by rw [card_sigma]
    _ = (A ×ˢ A.powersetCard h).card := by
      symm
      refine card_bij (fun m _ => ⟨(dblStamp m.1 m.2).1, m.1⟩) ?_ ?_ ?_
      · rintro ⟨b, U⟩ hm
        obtain ⟨hb, hu⟩ := mem_product.mp hm
        obtain ⟨hu, hc⟩ := mem_powersetCard.mp hu
        exact mem_sigma.mpr ⟨repeated_of_mask hv hb hu (double_pair b hc),
          labels_iff.mpr ⟨hb, U, hu, double_pair b hc⟩⟩
      · rintro ⟨b, U⟩ hm ⟨a, V⟩ hn he
        obtain ⟨hu, hc⟩ := mem_powersetCard.mp (mem_product.mp hm).2
        obtain ⟨hv', hd⟩ := mem_powersetCard.mp (mem_product.mp hn).2
        have hba : b = a := congrArg (fun p : Σ _ : G, G => p.2) he
        subst a
        have heq : dblStamp b U = dblStamp b V := by
          rw [double_pair b hc, double_pair b hd]
          exact Prod.ext (congrArg Sigma.fst he) rfl
        exact Prod.ext rfl (unique_mask hv hu hv' heq)
      · rintro ⟨z, b⟩ hz
        obtain ⟨hb, U, hu, e⟩ := labels_iff.mp (mem_sigma.mp hz).2
        have hc := Nat.add_right_cancel (card_mask e)
        refine ⟨(b, U), mem_product.mpr ⟨hb, mem_powersetCard.mpr ⟨hu, hc⟩⟩, ?_⟩
        change Sigma.mk (β := fun _ : G => G) (dblStamp b U).1 b = ⟨z, b⟩
        rw [e]
    _ = _ := by rw [card_product, card_powersetCard]

private theorem first_triple (hv : UniqueSums A) (h : ℕ) (hn : 0 < A.card) :
    (∑ z ∈ repeatedSet A (h + 2), (triple A (h + 2) z).card) = tripleCount A.card h := by
  have hh := first_all hv h
  simp only [labels_card hv, sum_add_distrib, first_plain hv h hn] at hh
  unfold tripleCount
  split
  · rename_i h0
    subst h
    simp only [Nat.choose_zero_right, mul_one] at hh
    omega
  · rename_i h0
    rw [Nat.choose_eq_choose_pred_add hn (Nat.pos_of_ne_zero h0), mul_add, add_comm
      (A.card * (A.card - 1).choose (h - 1))] at hh
    exact Nat.add_left_cancel hh

private theorem unusedNum_eq (hv : UniqueSums A) (k : ℕ) :
    unusedNum A k = ∑ z ∈ repeatedSet A (k + 1),
      (plain A (k + 1) z).card * (unused A (k + 1) z).card :=
  plain_weighted hv k fun z => (unused A (k + 1) z).card

private lemma sums_using (ha : a ∈ A) (k : ℕ) :
    ((sums A (k + 1)).filter fun z => Used A a (z, k + 1)) =
      (sums A k).image fun y => y + a := by
  ext z
  constructor
  · intro hz
    obtain ⟨_, w, hw, e⟩ := mem_filter.mp hz
    rw [val_cons_word] at e
    have hc : w.card + 1 = k + 1 := congrArg Prod.snd e
    exact mem_image.mpr ⟨w.sum, sums_iff.mpr ⟨w, hw, Prod.ext rfl (Nat.add_right_cancel hc)⟩,
      congrArg Prod.fst e⟩
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨w, hw, e⟩ := sums_iff.mp hy
    have he : wordVal (a ::ₘ w) = (y + a, k + 1) := by rw [val_cons_word, e]; rfl
    exact mem_filter.mpr ⟨sums_iff.mpr ⟨a ::ₘ w, hw.cons ha, he⟩, w, hw, he⟩

private theorem used_total (A : Finset G) (k : ℕ) :
    (∑ z ∈ sums A (k + 1), (used A (k + 1) z).card) = A.card * (sums A k).card := by
  calc
    _ = ∑ z ∈ sums A (k + 1), ∑ a ∈ A, if Used A a (z, k + 1) then 1 else 0 := by
      simp only [used, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    _ = ∑ _a ∈ A, (sums A k).card := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter, sums_using ha, sum_const, smul_eq_mul, mul_one,
        card_image_of_injective _ fun _ _ h => add_right_cancel h]
    _ = _ := by rw [sum_const, smul_eq_mul]

private theorem repeated_used (hv : UniqueSums A) (k : ℕ) :
    (∑ z ∈ repeatedSet A (k + 1), (used A (k + 1) z).card) + A.card.choose (k + 1) * (k + 1) =
      A.card * (sums A k).card := by
  rw [← used_total]
  have hh := sum_sdiff (ordinary_subset A (k + 1)) (f := fun z => (used A (k + 1) z).card)
  rw [← hh]
  refine congrArg (_ + ·) ?_
  rw [← ordinary_card hv, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun _ hz => (ordinary_used hv hz).symm

private theorem growth_exact (hv : UniqueSums A) (hn : 0 < A.card) (h : ℕ) :
    A.card * (repeatedSet A (h + 2)).card =
      A.card * (repeatedSet A (h + 1)).card + A.card * (A.card - 1).choose h +
      ∑ z ∈ repeatedSet A (h + 2), (unused A (h + 2) z).card := by
  have h1 := repeated_used hv (h + 1)
  have hc := Nat.add_one_mul_choose_eq (A.card - 1) (h + 1)
  rw [Nat.sub_add_cancel hn] at hc
  rw [← hc, layer_card hv, Nat.choose_eq_choose_pred_add hn (show 0 < h + 1 by omega)] at h1
  rw [Nat.add_sub_cancel, mul_add, mul_add] at h1
  have h2 : (∑ z ∈ repeatedSet A (h + 2), (used A (h + 2) z).card) +
      (∑ z ∈ repeatedSet A (h + 2), (unused A (h + 2) z).card) =
      (repeatedSet A (h + 2)).card * A.card := by
    rw [← sum_add_distrib]
    simp only [used_unused, sum_const, smul_eq_mul]
  rw [mul_comm (repeatedSet A (h + 2)).card] at h2
  have hrw : (∑ z ∈ repeatedSet A (h + 2), (used A (h + 2) z).card) =
      A.card * (repeatedSet A (h + 1)).card + A.card * (A.card - 1).choose h := by
    apply Nat.add_right_cancel
    exact h1.trans (by ac_rfl)
  rw [← h2, hrw]

private theorem growth_filtered (hv : UniqueSums A) (hn : 0 < A.card) (h : ℕ)
    (indices : Finset ℕ) :
    A.card * (repeatedSet A (h + 1)).card + A.card * (A.card - 1).choose h +
      ∑ x ∈ indices, vacancyNum A (h + 2) x ≤ A.card * (repeatedSet A (h + 2)).card := by
  rw [growth_exact hv hn]
  refine Nat.add_le_add_left ?_ _
  unfold vacancyNum
  rw [sum_fiberwise_eq_sum_filter _ _ fun z => (plain A (h + 2) z).card]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.zero_le _

private def xy (A : Finset G) (s : ℕ) (z : G) := ((plain A s z).card, (triple A s z).card)

private lemma xy_mem (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (z : G) :
    xy A s z ∈ xySet A.card s ↔ (labels A s z).Nonempty := by
  rw [xy, xySet_iff, ← card_pos, labels_card hv]
  refine ⟨fun hh => hh.2.1, fun hh => ⟨bound_plain hv hd hs hs' z, hh, labels_bound hv s z, ?_⟩⟩
  rintro rfl
  exact small_pivots hd z (card_pos.mp (by rwa [labels_card hv]))

private lemma xy_zero (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (hnot : xy A s z ∉ xySet A.card s) : xy A s z = (0, 0) := by
  rw [xy_mem hv hd hs hs', ← card_pos, labels_card hv] at hnot
  exact Prod.ext (show (plain A s z).card = 0 by omega) (show (triple A s z).card = 0 by omega)

private def bucketSum (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ p ∈ xySet A.card s, f p.1 p.2 * (bucket A s p.1 p.2).card

private lemma bucket_eq (A : Finset G) (s : ℕ) (p : ℕ × ℕ) :
    bucket A s p.1 p.2 = (repeatedSet A s).filter fun z => xy A s z = p := by
  rcases p with ⟨x, y⟩
  simp only [bucket, xy, Prod.mk.injEq]

private lemma bucket_reindex (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    bucketSum A s f =
      ∑ z ∈ repeatedSet A s with xy A s z ∈ xySet A.card s, f (xy A s z).1 (xy A s z).2 := by
  unfold bucketSum
  rw [← sum_fiberwise_eq_sum_filter' _ _ (xy A s) (fun p => f p.1 p.2)]
  exact sum_congr rfl fun p _ => by rw [bucket_eq, sum_const, smul_eq_mul, mul_comm]

private lemma bucket_total (A : Finset G) (s : ℕ) :
    bucketSum A s (fun _ _ => 1) ≤ (repeatedSet A s).card := by
  rw [bucket_reindex, sum_const, smul_eq_mul, mul_one]
  exact card_filter_le ..

private lemma bucket_moment (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (f : ℕ → ℕ → ℕ) (hz : f 0 0 = 0) :
    bucketSum A s f = ∑ z ∈ repeatedSet A s, f (plain A s z).card (triple A s z).card := by
  rw [bucket_reindex]
  refine sum_subset (filter_subset ..) fun z hz1 hz2 => ?_
  have eq := xy_zero hv hd hs hs' fun k => hz2 (mem_filter.mpr ⟨hz1, k⟩)
  rw [eq]; exact hz

private lemma vacancy_bucket (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (hx : 1 ≤ x) :
    vacancyNum A s x +
      bucketSum A s (fun i j => if i = x then minUsed s i j else 0) ≤
      bucketSum A s (fun i _ => if i = x then A.card else 0) := by
  rw [bucket_moment hv hd hs hs' _ (by simp [show 0 ≠ x by omega]),
      bucket_moment hv hd hs hs' _ (by simp [show 0 ≠ x by omega]), vacancyNum, sum_filter,
      ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases he : (plain A s z).card = x
  · have hh := many_used hv hd hs (z := z) (card_pos.mp (by rw [labels_card hv]; omega))
    rw [labels_card hv] at hh
    have hu := used_unused A s z
    rw [if_pos he, if_pos he, if_pos he]
    unfold minUsed; omega
  · simp [he]

private lemma vacancy_weighted (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) :
    (∑ x ∈ xSet A.card s, x * vacancyNum A s x) = unusedNum A (s - 1) := by
  rw [unusedNum_eq hv, Nat.sub_add_cancel (by omega)]
  unfold vacancyNum
  simp only [mul_sum]
  calc
    _ = ∑ x ∈ xSet A.card s, ∑ z ∈ repeatedSet A s with (plain A s z).card = x,
        (plain A s z).card * (unused A s z).card :=
      sum_congr rfl fun x _ => sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter _ _ fun z => (plain A s z).card]
      refine sum_subset (filter_subset ..) fun z hz hnot => ?_
      have hb := bound_plain hv hd hs hs' z
      have hzero : (plain A s z).card = 0 := by
        by_contra! hne
        exact hnot (mem_filter.mpr ⟨hz, xSet_iff.mpr ⟨by omega, hb⟩⟩)
      rw [hzero, zero_mul]

private lemma vacancy_le (A : Finset G) (s x : ℕ) :
    vacancyNum A s x ≤ A.card * Fintype.card G := by
  calc
    _ ≤ ∑ _z ∈ (repeatedSet A s).filter (fun z => (plain A s z).card = x), A.card :=
      sum_le_sum fun z _ => card_filter_le ..
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_univ _)

/- ### Part 4: Normalized rational bounds -/

private def freqZ (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℚ) : ℚ :=
  ∑ p ∈ xySet A.card s, f p.1 p.2 * zValue A s p.1 p.2

private lemma freqZ_nat (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    freqZ A s (fun a b => (f a b : ℚ)) = (bucketSum A s f : ℚ) / scaleQ A.card := by
  simp only [freqZ, zValue, bucketSum, Nat.cast_sum, Nat.cast_mul, mul_div_assoc, sum_div]

private lemma vValue_scaled (hn : 0 < A.card) (s x : ℕ) :
    (A.card : ℚ) * vValue A s x = (vacancyNum A s x : ℚ) / scaleQ A.card := by
  have ha : (0 : ℚ) < A.card := by exact_mod_cast hn
  rw [vValue]; field_simp

private lemma uValue_bounds (hm : Fintype.card G < 2 ^ A.card) (s : ℕ) :
    0 ≤ uValue A s ∧ uValue A s ≤ 1 := by
  refine ⟨div_nonneg (by positivity) (scaleQ_pos _).le, (div_le_one (scaleQ_pos _)).mpr ?_⟩
  unfold scaleQ
  exact_mod_cast (card_le_univ (repeatedSet A s)).trans hm.le

private lemma zValue_bounds (hm : Fintype.card G < 2 ^ A.card) (s x y : ℕ) :
    0 ≤ zValue A s x y ∧ zValue A s x y ≤ 1 := by
  refine ⟨div_nonneg (by positivity) (scaleQ_pos _).le, (div_le_one (scaleQ_pos _)).mpr ?_⟩
  unfold scaleQ
  exact_mod_cast (card_le_univ (bucket A s x y)).trans hm.le

private lemma vValue_bounds (hm : Fintype.card G < 2 ^ A.card) (hn : 0 < A.card) (s x : ℕ) :
    0 ≤ vValue A s x ∧ vValue A s x ≤ 1 := by
  have hN := scaleQ_pos A.card
  have ha : (0 : ℚ) < A.card := by exact_mod_cast hn
  unfold vValue
  refine ⟨by positivity, (div_le_one (mul_pos ha hN)).mpr ?_⟩
  unfold scaleQ
  exact_mod_cast (vacancy_le A s x).trans (Nat.mul_le_mul_left A.card hm.le)

private lemma normalized_opposite (hv : UniqueSums A) (hm : Fintype.card G < 2 ^ A.card)
    (hs : s ≤ A.card) :
    uValue A s + uValue A (A.card - s) ≤ 1 - ((A.card.choose s : ℚ) + 1) / scaleQ A.card := by
  have h1 : uValue A s + uValue A (A.card - s) + ((A.card.choose s : ℚ) + 1) / scaleQ A.card ≤ 1 := by
    rw [uValue, uValue, ← add_div, ← add_div, div_le_one (scaleQ_pos _)]
    unfold scaleQ
    exact_mod_cast (show (repeatedSet A s).card + (repeatedSet A (A.card - s)).card +
      (A.card.choose s + 1) ≤ 2 ^ A.card by
        have hh := (opposite_card hv hs).trans_lt hm; omega)
  linarith

private lemma normalized_middle (hv : UniqueSums A) (hm : Fintype.card G < 2 ^ A.card)
    (hs : 2 * s = A.card) (hpos : 0 < s) :
    2 * uValue A s ≤ 1 - ((A.card.choose s : ℚ) + 2) / scaleQ A.card := by
  have h1 : 2 * uValue A s + ((A.card.choose s : ℚ) + 2) / scaleQ A.card ≤ 1 := by
    rw [uValue, ← mul_div_assoc, ← add_div, div_le_one (scaleQ_pos _)]
    unfold scaleQ
    exact_mod_cast (show 2 * (repeatedSet A s).card + (A.card.choose s + 2) ≤ 2 ^ A.card by
      have hh := middle_card hv hm hs hpos; omega)
  linarith

private lemma normalized_support (A : Finset G) (s : ℕ) :
    freqZ A s (fun _ _ => 1) ≤ uValue A s := by
  have hh := freqZ_nat A s (fun _ _ => 1)
  simp only [Nat.cast_one] at hh
  rw [hh, uValue]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bucket_total A s) (scaleQ_pos _).le

private lemma normalized_plain (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    freqZ A s (fun x _ => (x : ℚ)) = (A.card : ℚ) * ((A.card - 1).choose (s - 2) : ℚ) / scaleQ A.card := by
  rw [freqZ_nat A s (fun x _ => x), bucket_moment hv hd hs hs' _ rfl]
  have hh := first_plain hv (s - 2) (by omega)
  rw [Nat.sub_add_cancel hs] at hh
  rw [hh, Nat.cast_mul]

private lemma normalized_triple (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    freqZ A s (fun _ y => (y : ℚ)) = (tripleCount A.card (s - 2) : ℚ) / scaleQ A.card := by
  rw [freqZ_nat A s (fun _ y => y), bucket_moment hv hd hs hs' _ rfl]
  have hh := first_triple hv (s - 2) (by omega)
  rw [Nat.sub_add_cancel hs] at hh
  rw [hh]

private lemma normalized_vacant (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (hx : 1 ≤ x) :
    (A.card : ℚ) * vValue A s x +
      freqZ A s (fun a b => if a = x then (minUsed s a b : ℚ) - (A.card : ℚ) else 0) ≤ 0 := by
  have hsplit :
      freqZ A s (fun a b => if a = x then (minUsed s a b : ℚ) - (A.card : ℚ) else 0) =
      freqZ A s (fun a b => ((if a = x then minUsed s a b else 0 : ℕ) : ℚ)) -
      freqZ A s (fun a _ => ((if a = x then A.card else 0 : ℕ) : ℚ)) := by
    unfold freqZ
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = x <;> simp [hp, sub_mul]
  rw [vValue_scaled (by omega), hsplit, freqZ_nat, freqZ_nat, ← add_sub_assoc,
    sub_nonpos, ← add_div, div_le_div_iff_of_pos_right (scaleQ_pos _)]
  exact_mod_cast vacancy_bucket hv hd hs hs' hx

private lemma normalized_growth (hv : UniqueSums A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    uValue A (s - 1) - uValue A s + (∑ x ∈ xSet A.card s, vValue A s x) ≤
      -((A.card - 1).choose (s - 2) : ℚ) / scaleQ A.card := by
  have hn : 0 < A.card := by omega
  have ha : (0 : ℚ) < A.card := by exact_mod_cast hn
  have hh := growth_filtered hv hn (s - 2) (xSet A.card s)
  rw [Nat.sub_add_cancel hs, show s - 2 + 1 = s - 1 by omega] at hh
  have h1 : uValue A (s - 1) + ((A.card - 1).choose (s - 2) : ℚ) / scaleQ A.card +
      (∑ x ∈ xSet A.card s, vValue A s x) ≤ uValue A s := by
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_add, mul_add, mul_sum, uValue, uValue, ← mul_div_assoc, ← mul_div_assoc,
      ← mul_div_assoc]
    simp only [vValue_scaled hn, ← sum_div, ← add_div]
    rw [div_le_div_iff_of_pos_right (scaleQ_pos _)]
    exact_mod_cast hh
  rw [neg_div]
  linarith

private lemma normalized_uses (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) :
    -((A.card : ℚ) * ((A.card - 1).choose (s - 2) : ℚ) / scaleQ A.card *
      ((A.card - (s - 1) : ℕ) : ℚ)) * qValue A (s - 1) +
      (∑ x ∈ xSet A.card s, ((A.card : ℚ) * (x : ℚ)) * vValue A s x) = 0 := by
  have hn : 0 < A.card := by omega
  have h1 : 1 ≤ s - 1 := by omega
  have h2 : s - 1 < A.card := by omega
  have hc : (0 : ℚ) < (sampleSize A.card (s - 1) : ℚ) := by exact_mod_cast sample_pos h1 h2
  have he : (A.card : ℚ) * ((A.card - 1).choose (s - 2) : ℚ) / scaleQ A.card *
      ((A.card - (s - 1) : ℕ) : ℚ) = (sampleSize A.card (s - 1) : ℚ) / scaleQ A.card := by
    rw [sample_choose h1 h2, show s - 1 - 1 = s - 2 by omega, Nat.cast_mul, Nat.cast_mul]
    ring
  have hsum : (∑ x ∈ xSet A.card s, ((A.card : ℚ) * (x : ℚ)) * vValue A s x) =
      (sampleSize A.card (s - 1) : ℚ) / scaleQ A.card * qValue A (s - 1) := by
    calc
      _ = ((∑ x ∈ xSet A.card s, x * vacancyNum A s x : ℕ) : ℚ) / scaleQ A.card := by
        rw [Nat.cast_sum, sum_div]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_comm (A.card : ℚ), mul_assoc, vValue_scaled hn, ← mul_div_assoc, Nat.cast_mul]
      _ = _ := by
        rw [vacancy_weighted hv hd hs hs', qValue, if_pos ⟨h1, h2⟩]
        field_simp
  rw [he, hsum]
  ring

end LayerCombinatorics

/- ### Part 5: Exchange-mass identities for moments and cuts on `ZMod N` -/

section ZModIdentities
variable {N : ℕ} [NeZero N] {A : Finset (ZMod N)}

private lemma normalized_moment (hv : UniqueSums A) (hd : Doubling A)
    {s i : ℕ} (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    (∑ tr ∈ (myRanks A.card).toFinset,
      -(((A.card.choose 2 : ℚ) * (4 : ℚ) ^ tr.2 * (restorations A.card s tr.1 tr.2 i : ℚ) /
        scaleQ A.card)) * myExchangeMass A tr) +
      freqZ A s (fun x y => (localMoment i x y : ℚ)) = 0 := by
  have hp : (0 : ℚ) < (A.card.choose 2 : ℚ) := by exact_mod_cast Nat.choose_pos (hs.trans hs')
  have hN := scaleQ_pos A.card
  have hex : (∑ tr ∈ (myRanks A.card).toFinset,
      (((A.card.choose 2 : ℚ) * (4 : ℚ) ^ tr.2 * (restorations A.card s tr.1 tr.2 i : ℚ) /
        scaleQ A.card)) * myExchangeMass A tr) =
      ((∑ tr ∈ (myRanks A.card).toFinset,
        fullCount A tr.1 tr.2 * restorations A.card s tr.1 tr.2 i : ℕ) : ℚ) / (2 * scaleQ A.card) := by
    simp only [myExchangeMass, myExchangeCount_eq_fullCount, Nat.cast_sum, Nat.cast_mul, sum_div]
    refine sum_congr rfl fun tr _ => ?_
    field_simp
  have hmom : freqZ A s (fun x y => (localMoment i x y : ℚ)) =
      ((∑ tr ∈ (myRanks A.card).toFinset,
        fullCount A tr.1 tr.2 * restorations A.card s tr.1 tr.2 i : ℕ) : ℚ) / (2 * scaleQ A.card) := by
    rw [freqZ_nat A s (localMoment i), bucket_moment hv hd hs hs' _ (by simp [localMoment, pairs]),
      ← second_moments hv hd, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  simp only [neg_mul, sum_neg_distrib]
  rw [hex, hmom, neg_add_cancel]

private lemma edgeSum_val {k : ℕ} (hk : 1 ≤ k) (hn : k < A.card) (f : ℕ → ℕ) :
    (∑ tr ∈ (myRanks A.card).toFinset,
      if tr.1 = 0 then
        ((f tr.2 : ℚ) * (4 : ℚ) ^ tr.2 * (edgeChoices A.card k 0 tr.2 : ℚ) /
          ((A.card - 2).choose (k - 1) : ℚ)) * myExchangeMass A (0, tr.2)
      else 0) =
      (edgeCount A k f : ℚ) / (sampleSize A.card k : ℚ) := by
  have hp : (0 : ℚ) < (A.card.choose 2 : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ A.card)
  have hc : (0 : ℚ) < ((A.card - 2).choose (k - 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ A.card - 2)
  have hss : (sampleSize A.card k : ℚ) = 2 * (A.card.choose 2 : ℚ) * ((A.card - 2).choose (k - 1) : ℚ) := by
    have h2 := two_pairs A.card
    rw [pairs_eq] at h2
    unfold sampleSize
    rw [← h2]; push_cast; ring
  rw [hss, edgeCount, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun tr _ => ?_
  rcases tr with ⟨t, r⟩
  dsimp only
  by_cases ht : t = 0
  · subst ht
    rw [if_pos rfl, myExchangeMass, myExchangeCount_eq_fullCount]
    push_cast
    field_simp
  · rw [if_neg ht]
    simp [edgeChoices, ht]

private lemma normalized_complement (hv : UniqueSums A) (hd : Doubling A)
    {k : ℕ} (hk : 1 ≤ k) (hn : k < A.card) :
    -qValue A k - qValue A (A.card - k) +
      (∑ tr ∈ (myRanks A.card).toFinset,
        if tr.1 = 0 then
          ((-1 : ℚ) * (4 : ℚ) ^ tr.2 * (edgeChoices A.card k 0 tr.2 : ℚ) /
            ((A.card - 2).choose (k - 1) : ℚ)) * myExchangeMass A (0, tr.2)
        else 0) ≤ -1 := by
  have hc : (0 : ℚ) < (sampleSize A.card k : ℚ) := by exact_mod_cast sample_pos hk hn
  have hedge := edgeSum_val (A := A) hk hn (fun _ => 1)
  simp only [Nat.cast_one] at hedge
  have hneg :
      (∑ tr ∈ (myRanks A.card).toFinset,
        if tr.1 = 0 then
          ((-1 : ℚ) * (4 : ℚ) ^ tr.2 * (edgeChoices A.card k 0 tr.2 : ℚ) /
            ((A.card - 2).choose (k - 1) : ℚ)) * myExchangeMass A (0, tr.2)
        else 0) = -(edgeCount A k (fun _ => 1) : ℚ) / (sampleSize A.card k : ℚ) := by
    rw [neg_div, ← hedge, ← sum_neg_distrib]
    refine sum_congr rfl fun tr _ => ?_
    split_ifs <;> ring
  have hcomp : 1 ≤ qValue A k + qValue A (A.card - k) +
      (edgeCount A k (fun _ => 1) : ℚ) / (sampleSize A.card k : ℚ) := by
    rw [qValue, qValue, if_pos ⟨hk, hn⟩, if_pos (by omega),
      sample_symm hk hn, ← add_div, ← add_div, one_le_div hc]
    exact_mod_cast complement_raw hv hd hk hn
  rw [hneg, neg_div]
  linarith

private lemma normalized_deletion (hv : UniqueSums A) (hd : Doubling A)
    {k : ℕ} (hk : 2 ≤ k) (hn : k < A.card) :
    ((k : ℚ) - 1) * qValue A k + (1 - (k : ℚ)) * qValue A (k - 1) +
      (∑ tr ∈ (myRanks A.card).toFinset,
        if tr.1 = 0 then
          ((tr.2 : ℚ) * (4 : ℚ) ^ tr.2 * (edgeChoices A.card k 0 tr.2 : ℚ) /
            ((A.card - 2).choose (k - 1) : ℚ)) * myExchangeMass A (0, tr.2)
        else 0) ≤ 0 := by
  have hk' : 1 ≤ k := by omega
  have hc : (0 : ℚ) < (sampleSize A.card k : ℚ) := by exact_mod_cast sample_pos hk' hn
  have hp : (0 : ℚ) < (sampleSize A.card (k - 1) : ℚ) := by
    exact_mod_cast sample_pos (show 1 ≤ k - 1 by omega) (by omega : k - 1 < A.card)
  have hedge := edgeSum_val (A := A) hk' hn id
  simp only [id_eq] at hedge
  have he : ((k - 1 : ℕ) : ℚ) * qValue A (k - 1) =
      ((A.card - k : ℕ) : ℚ) * (unusedNum A (k - 1) : ℚ) / (sampleSize A.card k : ℚ) := by
    rw [qValue, if_pos (by omega), ← mul_div_assoc, div_eq_div_iff hp.ne' hc.ne']
    have hr : ((A.card - k : ℕ) : ℚ) * (sampleSize A.card (k - 1) : ℚ) =
        ((k - 1 : ℕ) : ℚ) * (sampleSize A.card k : ℚ) := by exact_mod_cast sample_ratio hk hn
    rw [mul_right_comm, mul_right_comm ((A.card - k : ℕ) : ℚ), hr]
  have hdel : ((k - 1 : ℕ) : ℚ) * qValue A k +
      (edgeCount A k id : ℚ) / (sampleSize A.card k : ℚ) ≤
      ((k - 1 : ℕ) : ℚ) * qValue A (k - 1) := by
    rw [he, qValue, if_pos ⟨hk', hn⟩, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hc]
    exact_mod_cast deletion_raw hv hd hk' hn
  have hkcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk', Nat.cast_one]
  rw [hkcast] at hdel
  rw [hedge]
  linarith

end ZModIdentities

/- ### Part 6: Bridging `degreeSegments` / `List` sums to `Finset` sums -/

private def evalSegs (z : ℕ → ℕ → ℚ) (segs : List (ℕ × ℕ × ℕ))
    (f : ℕ → ℕ → ℚ × ℚ × ℚ) : ℚ :=
  (segs.map fun (x, start, count) =>
    let (c, b, a) := f x start
    ((List.range' start count).map fun (y : ℕ) =>
      (c + b * (y : ℚ) + a * ((y : ℚ) * ((y : ℚ) - 1))) * z x y).sum).sum

private lemma range'_sum_eq (start count : ℕ) (g : ℕ → ℚ) :
    ((List.range' start count).map g).sum =
      ∑ y ∈ (List.range' start count).toFinset, g y := by
  exact (List.sum_toFinset g (List.nodup_range' ..)).symm

private lemma evalSegs_degreeSegmentAt (z : ℕ → ℕ → ℚ) {n x : ℕ} (hn : 1 ≤ n) (hx : x ≤ n)
    (f : ℕ → ℕ → ℚ × ℚ × ℚ) (g : ℕ → ℕ → ℚ)
    (hfg : ∀ seg ∈ myDegreeSegmentAt n x, ∀ y ∈ List.range' seg.2.1 seg.2.2,
      let (c, b, a) := f seg.1 seg.2.1
      c + b * (y : ℚ) + a * ((y : ℚ) * ((y : ℚ) - 1)) = g seg.1 y) :
    evalSegs z (myDegreeSegmentAt n x) f =
      ∑ y ∈ (range (n + 1)).filter (fun y => 0 < x + y ∧ x + y ≤ n), g x y * z x y := by
  unfold myDegreeSegmentAt at hfg ⊢
  by_cases hx0 : x = 0
  · subst hx0
    rw [if_pos rfl] at hfg ⊢
    simp only [evalSegs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [range'_sum_eq]
    have hset : (List.range' 1 n).toFinset =
        (range (n + 1)).filter (fun y => 0 < 0 + y ∧ 0 + y ≤ n) := by
      ext y; simp only [List.mem_toFinset, List.mem_range'_1, mem_filter, mem_range]; omega
    rw [hset]
    refine sum_congr rfl fun y hy => ?_
    have hy' : y ∈ List.range' 1 n := by
      rw [← hset, List.mem_toFinset] at hy; exact hy
    rw [hfg (0, 1, n) List.mem_cons_self y hy']
  · rw [if_neg hx0] at hfg ⊢
    by_cases hx1 : x = 1
    · subst hx1
      rw [if_pos rfl] at hfg ⊢
      simp only [evalSegs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [range'_sum_eq, range'_sum_eq]
      have h0 : (List.range' 0 1).toFinset = {0} := by
        ext y; simp only [List.mem_toFinset, List.mem_range'_1, mem_singleton]; omega
      have hdisj : Disjoint (List.range' 0 1).toFinset (List.range' 1 (n - 1)).toFinset := by
        rw [disjoint_left]
        intro y hy1 hy2
        simp only [List.mem_toFinset, List.mem_range'_1] at hy1 hy2
        omega
      have hunion : (List.range' 0 1).toFinset ∪ (List.range' 1 (n - 1)).toFinset =
          (range (n + 1)).filter (fun y => 0 < 1 + y ∧ 1 + y ≤ n) := by
        ext y
        simp only [mem_union, List.mem_toFinset, List.mem_range'_1, mem_filter, mem_range]
        omega
      have he1 : (∑ y ∈ (List.range' 0 1).toFinset,
          ((f 1 0).1 + (f 1 0).2.1 * (y : ℚ) + (f 1 0).2.2 * ((y : ℚ) * ((y : ℚ) - 1))) * z 1 y) =
          ∑ y ∈ (List.range' 0 1).toFinset, g 1 y * z 1 y := by
        refine sum_congr rfl fun y hy => ?_
        rw [hfg (1, 0, 1) List.mem_cons_self y (List.mem_toFinset.mp hy)]
      have he2 : (∑ y ∈ (List.range' 1 (n - 1)).toFinset,
          ((f 1 1).1 + (f 1 1).2.1 * (y : ℚ) + (f 1 1).2.2 * ((y : ℚ) * ((y : ℚ) - 1))) * z 1 y) =
          ∑ y ∈ (List.range' 1 (n - 1)).toFinset, g 1 y * z 1 y := by
        refine sum_congr rfl fun y hy => ?_
        rw [hfg (1, 1, n - 1) (List.mem_cons_of_mem _ List.mem_cons_self) y (List.mem_toFinset.mp hy)]
      rw [he1, he2, ← sum_union hdisj, hunion]
    · rw [if_neg hx1] at hfg ⊢
      simp only [evalSegs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [range'_sum_eq]
      have hset : (List.range' 0 (n + 1 - x)).toFinset =
          (range (n + 1)).filter (fun y => 0 < x + y ∧ x + y ≤ n) := by
        ext y; simp only [List.mem_toFinset, List.mem_range'_1, mem_filter, mem_range]; omega
      rw [hset]
      refine sum_congr rfl fun y hy => ?_
      have hy' : y ∈ List.range' 0 (n + 1 - x) := by
        rw [← hset, List.mem_toFinset] at hy; exact hy
      rw [hfg (x, 0, n + 1 - x) List.mem_cons_self y hy']

private lemma list_sum_flatMap {α : Type} (l : List α) (g : α → List ℚ) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma evalSegs_degreeSegments (z : ℕ → ℕ → ℚ) {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n)
    (f : ℕ → ℕ → ℚ × ℚ × ℚ) (g : ℕ → ℕ → ℚ)
    (hfg : ∀ x start (y : ℕ), let (c, b, a) := f x start
      c + b * (y : ℚ) + a * ((y : ℚ) * ((y : ℚ) - 1)) = g x y) :
    evalSegs z (myDegreeSegments n s) f =
      ∑ p ∈ xySet n s, g p.1 p.2 * z p.1 p.2 := by
  unfold myDegreeSegments
  by_cases hs2 : s = 2
  · subst hs2
    rw [if_pos rfl]
    simp only [evalSegs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.range'_succ, List.range'_zero]
    have hxy : xySet n 2 = {(1, 0)} := by
      ext ⟨x, y⟩
      rw [xySet_iff, mem_singleton, Prod.mk.injEq]
      omega
    rw [hxy, sum_singleton]
    rw [hfg 1 0 0]
  · rw [if_neg hs2]
    unfold evalSegs
    rw [List.map_flatMap, list_sum_flatMap]
    have hlist :
        ((List.range (n - s + 2)).map fun x =>
          evalSegs z (myDegreeSegmentAt n x) f).sum =
        ∑ x ∈ range (n - s + 2), evalSegs z (myDegreeSegmentAt n x) f := by
      rw [← List.sum_toFinset _ List.nodup_range]
      congr 1
      ext x; simp
    change ((List.range (n - s + 2)).map fun x => evalSegs z (myDegreeSegmentAt n x) f).sum = _
    rw [hlist]
    calc
      _ = ∑ x ∈ range (n - s + 2),
          ∑ y ∈ (range (n + 1)).filter (fun y => 0 < x + y ∧ x + y ≤ n), g x y * z x y := by
        refine sum_congr rfl fun x hx => ?_
        have hx' : x ≤ n := by rw [mem_range] at hx; omega
        exact evalSegs_degreeSegmentAt z (by omega) hx' f g fun seg _ y _ => hfg seg.1 seg.2.1 y
      _ = ∑ p ∈ range (n - s + 2) ×ˢ range (n + 1),
          if 0 < p.1 + p.2 ∧ p.1 + p.2 ≤ n then g p.1 p.2 * z p.1 p.2 else 0 := by
        rw [sum_product]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_filter]
      _ = ∑ p ∈ xySet n s, g p.1 p.2 * z p.1 p.2 := by
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext ⟨x, y⟩
        simp only [xySet, mem_filter, mem_product, mem_range, hs2, false_implies, and_true]

private lemma evalSegs_vacant (z : ℕ → ℕ → ℚ) {n s x : ℕ}
    (hs3 : 3 ≤ s) (hsn : s ≤ n) (hx1 : 1 ≤ x) (hxu : x ≤ n - s + 1) :
    evalSegs z (myDegreeSegmentAt n x)
      (fun _ start => ((x : ℚ) + ((s - 2 : ℕ) : ℚ) - (n : ℚ) +
        (if 2 ≤ x + start then 1 else 0), 0, 0)) =
    ∑ p ∈ xySet n s,
      (if p.1 = x then (minUsed s p.1 p.2 : ℚ) - (n : ℚ) else 0) * z p.1 p.2 := by
  have h1 : evalSegs z (myDegreeSegmentAt n x)
      (fun _ start => ((x : ℚ) + ((s - 2 : ℕ) : ℚ) - (n : ℚ) +
        (if 2 ≤ x + start then 1 else 0), 0, 0)) =
      ∑ y ∈ (range (n + 1)).filter (fun y => 0 < x + y ∧ x + y ≤ n),
        ((minUsed s x y : ℚ) - (n : ℚ)) * z x y := by
    refine evalSegs_degreeSegmentAt z (by omega) (by omega) _ (fun a b => (minUsed s a b : ℚ) - (n : ℚ)) ?_
    intro seg hseg y hy
    unfold myDegreeSegmentAt at hseg
    have hx0 : x ≠ 0 := by omega
    rw [if_neg hx0] at hseg
    by_cases hx1' : x = 1
    · rw [if_pos hx1'] at hseg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
      rcases hseg with rfl | rfl
      · simp only [List.mem_range'_1] at hy
        have hy0 : y = 0 := by omega
        subst hy0
        simp [minUsed, hx1']
      · simp only [List.mem_range'_1] at hy
        have hy1 : 1 ≤ y := by omega
        have h2a : 2 ≤ x + 1 := by omega
        have h2b : 2 ≤ x + y := by omega
        simp [minUsed, h2a, h2b]; ring
    · rw [if_neg hx1'] at hseg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
      rcases hseg with rfl
      have h2a : 2 ≤ x := by omega
      have h2b : 2 ≤ x + y := by omega
      simp [minUsed, h2a, h2b]; ring
  rw [h1]
  have hs2 : s ≠ 2 := by omega
  have hfib : (xySet n s).filter (fun p => p.1 = x) =
      ((range (n + 1)).filter (fun y => 0 < x + y ∧ x + y ≤ n)).image (fun y => (x, y)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, xySet_iff, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hpos, hle, _⟩, rfl⟩
      exact ⟨b, ⟨by omega, hpos, hle⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨_, hpos, hle⟩, rfl, rfl⟩
      exact ⟨⟨hxu, hpos, hle, fun h => (hs2 h).elim⟩, rfl⟩
  calc
    _ = ∑ p ∈ ((range (n + 1)).filter (fun y => 0 < x + y ∧ x + y ≤ n)).image (fun y => (x, y)),
        ((minUsed s p.1 p.2 : ℚ) - (n : ℚ)) * z p.1 p.2 := by
      rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    _ = ∑ p ∈ (xySet n s).filter (fun p => p.1 = x),
        ((minUsed s p.1 p.2 : ℚ) - (n : ℚ)) * z p.1 p.2 := by rw [hfib]
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      split_ifs <;> simp

private lemma ranks_map_sum (n : ℕ) (f : ℕ × ℕ → ℚ) :
    ((myRanks n).map f).sum = ∑ tr ∈ (myRanks n).toFinset, f tr :=
  (List.sum_toFinset f (ranks_nodup n)).symm

private lemma ranks_filter_zero_sum (n : ℕ) (f : ℕ × ℕ → ℚ) :
    (((myRanks n).filter fun (t, _) => decide (t = 0)).map f).sum =
      ∑ tr ∈ (myRanks n).toFinset, if tr.1 = 0 then f tr else 0 := by
  have hnd : ((myRanks n).filter fun (t, _) => decide (t = 0)).Nodup :=
    (ranks_nodup n).filter _
  rw [← List.sum_toFinset f hnd]
  have hset : ((myRanks n).filter fun (t, _) => decide (t = 0)).toFinset =
      (myRanks n).toFinset.filter fun tr => tr.1 = 0 := by
    ext ⟨t, r⟩
    simp only [List.mem_toFinset, List.mem_filter, mem_filter, decide_eq_true_eq]
  rw [hset, sum_filter]

/- ### Part 7: Polymorphic row-list combinators (no private names needed) -/

private lemma all_append {α : Type} {P : α → Prop} {l₁ l₂ : List α}
    (h₁ : ∀ x ∈ l₁, P x) (h₂ : ∀ x ∈ l₂, P x) : ∀ x ∈ l₁ ++ l₂, P x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

private lemma all_flatMap {α β : Type} {P : β → Prop} {l : List α} {f : α → List β}
    (h : ∀ a ∈ l, ∀ x ∈ f a, P x) : ∀ x ∈ l.flatMap f, P x := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

private lemma all_map {α β : Type} {P : β → Prop} {l : List α} {f : α → β}
    (h : ∀ a ∈ l, P (f a)) : ∀ x ∈ l.map f, P x := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

private lemma all_cons {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hl x hx

private lemma all_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by
  intro _ h; cases h

private lemma all_ite {α : Type} {P : α → Prop} {p : Prop} [Decidable p] {l₁ l₂ : List α}
    (h₁ : p → ∀ x ∈ l₁, P x) (h₂ : ¬ p → ∀ x ∈ l₂, P x) :
    ∀ x ∈ (if p then l₁ else l₂), P x := by
  split_ifs with h
  · exact h₁ h
  · exact h₂ h

private lemma le_of_add_eq {a a' b b' c : ℚ} (ha : a = a') (hb : b = b') (h : a' + b' ≤ c) :
    a + b ≤ c := by rw [ha, hb]; exact h

private lemma eq_of_add_eq {a a' b b' c : ℚ} (ha : a = a') (hb : b = b') (h : a' + b' = c) :
    a + b = c := by rw [ha, hb]; exact h

private lemma map_map_sum {α β : Type} (f : α → β) (g : β → ℚ) (l : List α) :
    ((l.map f).map g).sum = (l.map fun x => g (f x)).sum := by
  rw [List.map_map]; rfl

private lemma map_append_map_sum {α β : Type} (g : β → ℚ) (l₁ : List β) (f : α → β) (l₂ : List α) :
    ((l₁ ++ l₂.map f).map g).sum = (l₁.map g).sum + (l₂.map fun x => g (f x)).sum := by
  rw [List.map_append, List.sum_append, List.map_map]; rfl

private lemma map_cons_map_sum {α β : Type} (g : β → ℚ) (b : β) (f : α → β) (l : List α) :
    ((b :: l.map f).map g).sum = g b + (l.map fun x => g (f x)).sum := by
  rw [List.map_cons, List.sum_cons, List.map_map]; rfl

private lemma lowLength_bounds {n : ℕ} (hn : 15 ≤ n) :
    2 ≤ myLowLength n ∧ myLowLength n < myHighLength n ∧ myHighLength n ≤ n - 2 := by
  unfold myLowLength myHighLength
  split_ifs <;> omega

private lemma localMoment_cast (i x y : ℕ) :
    (if i = 0 then (myChoose x 2 : ℚ) else 0) +
      (if i = 1 then (x : ℚ) else 0) * (y : ℚ) +
      (if i = 2 then (1 / 2 : ℚ) else 0) * ((y : ℚ) * ((y : ℚ) - 1)) =
      (localMoment i x y : ℚ) := by
  unfold localMoment
  have htwo : ∀ m : ℕ, (pairs m : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
    intro m
    have h2 := two_pairs m
    cases m with
    | zero => simp [pairs]
    | succ m =>
      have hcast : (2 : ℚ) * (pairs (m + 1) : ℚ) = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by
        exact_mod_cast h2
      push_cast at hcast ⊢
      linarith
  by_cases h0 : i = 0
  · subst h0; simp [myChoose_eq, pairs_eq]
  by_cases h1 : i = 1
  · subst h1; simp [h0]
  by_cases h2 : i = 2
  · subst h2; simp [h0, h1, htwo]; ring
  simp [h0, h1, h2]

end

/- ### Part 8: Main theorem -/

theorem main : OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H4_R1.H2 := by
  intro N A board
  obtain ⟨odd, low, high, short, valid, _, _, _, _⟩ := board
  have : NeZero N := ⟨by omega⟩
  have hvalid : Valid A := valid_of_isValidMod valid
  have hv : UniqueSums A := unique_of_valid hvalid
  have hd : Doubling A := doubling_of_odd odd A
  have hm : Fintype.card (ZMod N) < 2 ^ A.card := by rw [ZMod.card]; omega
  have hbounds := lowLength_bounds low
  refine ⟨fun lv => ?_, ?_, ?_⟩
  · cases lv
    · rename_i s; exact uValue A s
    · rename_i s x y; exact zValue A s x y
    · rename_i s x; exact vValue A s x
    · rename_i k; exact qValue A k
  · intro lv
    cases lv
    · rename_i s; exact uValue_bounds hm s
    · rename_i s x y; exact zValue_bounds hm s x y
    · rename_i s x; exact vValue_bounds hm (by omega) s x
    · rename_i k; exact qValue_bounds A k
  · refine all_append (all_append ?_ ?_) ?_
    · refine all_flatMap fun s hs => ?_
      have hs' : myLowLength A.card ≤ s ∧ s ≤ myHighLength A.card := by
        change s ∈ List.range' (myLowLength A.card) (myHighLength A.card + 1 - myLowLength A.card) at hs
        rw [List.mem_range'_1] at hs
        omega
      have hs2 : 2 ≤ s := by omega
      have hsn : s ≤ A.card := by omega
      refine all_ite (fun _ => ?_) (fun hne_lo => ?_)
      · -- Case s = lowLength A.card
        refine all_append (all_append ?_ ?_) ?_
        · -- opposite
          refine all_ite (fun hopp => all_cons ?_ all_nil) (fun _ => all_nil)
          change ((1 : ℚ) * uValue A s + ((1 : ℚ) * uValue A (A.card - s) + 0)) + 0 ≤
            1 - ((myChoose A.card s : ℚ) + 1) / scaleQ A.card
          rw [myChoose_eq]
          have h := normalized_opposite hv hm hsn
          linarith
        · -- support, plain, triple
          refine all_cons ?_ (all_cons ?_ (all_cons ?_ all_nil))
          · -- support
            refine le_of_add_eq rfl (map_map_sum _ _ _) ?_
            change ((-1 : ℚ) * uValue A s + 0) +
              evalSegs (zValue A s) (myDegreeSegments A.card s) (fun _ _ => (1, 0, 0)) ≤ 0
            rw [evalSegs_degreeSegments (zValue A s) hs2 hsn _ (fun _ _ => (1 : ℚ))
              (fun _ _ _ => by ring)]
            have h := normalized_support A s
            unfold freqZ at h
            linarith
          · -- plain
            refine eq_of_add_eq rfl (map_map_sum _ _ _) ?_
            change (0 : ℚ) +
              evalSegs (zValue A s) (myDegreeSegments A.card s) (fun x _ => ((x : ℚ), 0, 0)) =
              (A.card : ℚ) * (myChoose (A.card - 1) (s - 2) : ℚ) / scaleQ A.card
            rw [zero_add, myChoose_eq,
              evalSegs_degreeSegments (zValue A s) hs2 hsn _ (fun x _ => (x : ℚ))
                (fun _ _ _ => by ring)]
            exact normalized_plain hv hd hs2 hsn
          · -- triple
            refine eq_of_add_eq rfl (map_map_sum _ _ _) ?_
            change (0 : ℚ) +
              evalSegs (zValue A s) (myDegreeSegments A.card s) (fun _ _ => (0, 1, 0)) =
              (A.card : ℚ) * (myNatChoose (A.card - 1) (((s - 2 : ℕ) : ℤ) - 1) : ℚ) / scaleQ A.card
            rw [zero_add, natChoose_tripleCount,
              evalSegs_degreeSegments (zValue A s) hs2 hsn _ (fun _ y => (y : ℚ))
                (fun _ _ _ => by ring)]
            exact normalized_triple hv hd hs2 hsn
        · -- moments
          refine all_map fun (iz : ℤ) hi => ?_
          obtain ⟨i, hi', rfl⟩ : ∃ i : ℕ, (i = 0 ∨ i = 1 ∨ i = 2) ∧ (i : ℤ) = iz := by
            have h : iz = 0 ∨ iz = 1 ∨ iz = 2 := by simpa using hi
            rcases h with rfl | rfl | rfl
            · exact ⟨0, .inl rfl, rfl⟩
            · exact ⟨1, .inr (.inl rfl), rfl⟩
            · exact ⟨2, .inr (.inr rfl), rfl⟩
          refine eq_of_add_eq (map_map_sum _ _ _) (map_map_sum _ _ _) ?_
          change
            ((myRanks A.card).map fun (t, r) =>
              -(((myChoose A.card 2 : ℚ) * (4 : ℚ) ^ r *
                ((myNatChoose (2 - t) ((i : ℤ) - t) *
                  myNatChoose (A.card + t - 2 - 2 * r) (((s - 2 : ℕ) : ℤ) - r - i + t) : ℕ) : ℚ) /
                scaleQ A.card)) * myExchangeMass A (t, r)).sum +
            evalSegs (zValue A s) (myDegreeSegments A.card s)
              (fun x _ => if (i : ℤ) = 0 then ((myChoose x 2 : ℚ), 0, 0)
                else if (i : ℤ) = 1 then (0, (x : ℚ), 0) else (0, 0, (1 / 2 : ℚ))) = 0
          rw [ranks_map_sum]
          have hterm :
              (∑ tr ∈ (myRanks A.card).toFinset,
                -(((myChoose A.card 2 : ℚ) * (4 : ℚ) ^ tr.2 *
                  ((myNatChoose (2 - tr.1) ((i : ℤ) - tr.1) *
                    myNatChoose (A.card + tr.1 - 2 - 2 * tr.2) (((s - 2 : ℕ) : ℤ) - tr.2 - i + tr.1) : ℕ) : ℚ) /
                  scaleQ A.card)) * myExchangeMass A tr) =
              ∑ tr ∈ (myRanks A.card).toFinset,
                -(((A.card.choose 2 : ℚ) * (4 : ℚ) ^ tr.2 * (restorations A.card s tr.1 tr.2 i : ℚ) /
                  scaleQ A.card)) * myExchangeMass A tr := by
            refine sum_congr rfl fun tr _ => ?_
            rw [myChoose_eq, natChoose_restorations hs2]
          rw [hterm]
          have hseg :
              evalSegs (zValue A s) (myDegreeSegments A.card s)
                (fun x _ => if (i : ℤ) = 0 then ((myChoose x 2 : ℚ), 0, 0)
                  else if (i : ℤ) = 1 then (0, (x : ℚ), 0) else (0, 0, (1 / 2 : ℚ))) =
              freqZ A s (fun x y => (localMoment i x y : ℚ)) := by
            refine evalSegs_degreeSegments (zValue A s) hs2 hsn _
              (fun x y => (localMoment i x y : ℚ)) fun x _ y => ?_
            rcases hi' with rfl | rfl | rfl
            · simp [localMoment, myChoose_eq, pairs_eq]
            · simp [localMoment]
            · have hc := localMoment_cast 2 x y
              simpa using hc
          rw [hseg]
          exact normalized_moment hv hd hs2 hsn
      · -- Case s ≠ lowLength A.card
        have hs3 : 3 ≤ s := by
          change s ≠ myLowLength A.card at hne_lo
          omega
        refine all_append (all_append ?_ ?_) ?_
        · -- first = opposite ++ [support, plain, triple] ++ moments
          refine all_append (all_append ?_ ?_) ?_
          · refine all_ite (fun hopp => all_cons ?_ all_nil) (fun _ => all_nil)
            change ((1 : ℚ) * uValue A s + ((1 : ℚ) * uValue A (A.card - s) + 0)) + 0 ≤
              1 - ((myChoose A.card s : ℚ) + 1) / scaleQ A.card
            rw [myChoose_eq]
            have h := normalized_opposite hv hm hsn
            linarith
          · refine all_cons ?_ (all_cons ?_ (all_cons ?_ all_nil))
            · refine le_of_add_eq rfl (map_map_sum _ _ _) ?_
              change ((-1 : ℚ) * uValue A s + 0) +
                evalSegs (zValue A s) (myDegreeSegments A.card s) (fun _ _ => (1, 0, 0)) ≤ 0
              rw [evalSegs_degreeSegments (zValue A s) hs2 hsn _ (fun _ _ => (1 : ℚ))
                (fun _ _ _ => by ring)]
              have h := normalized_support A s
              unfold freqZ at h
              linarith
            · refine eq_of_add_eq rfl (map_map_sum _ _ _) ?_
              change (0 : ℚ) +
                evalSegs (zValue A s) (myDegreeSegments A.card s) (fun x _ => ((x : ℚ), 0, 0)) =
                (A.card : ℚ) * (myChoose (A.card - 1) (s - 2) : ℚ) / scaleQ A.card
              rw [zero_add, myChoose_eq,
                evalSegs_degreeSegments (zValue A s) hs2 hsn _ (fun x _ => (x : ℚ))
                  (fun _ _ _ => by ring)]
              exact normalized_plain hv hd hs2 hsn
            · refine eq_of_add_eq rfl (map_map_sum _ _ _) ?_
              change (0 : ℚ) +
                evalSegs (zValue A s) (myDegreeSegments A.card s) (fun _ _ => (0, 1, 0)) =
                (A.card : ℚ) * (myNatChoose (A.card - 1) (((s - 2 : ℕ) : ℤ) - 1) : ℚ) / scaleQ A.card
              rw [zero_add, natChoose_tripleCount,
                evalSegs_degreeSegments (zValue A s) hs2 hsn _ (fun _ y => (y : ℚ))
                  (fun _ _ _ => by ring)]
              exact normalized_triple hv hd hs2 hsn
          · refine all_map fun (iz : ℤ) hi => ?_
            obtain ⟨i, hi', rfl⟩ : ∃ i : ℕ, (i = 0 ∨ i = 1 ∨ i = 2) ∧ (i : ℤ) = iz := by
              have h : iz = 0 ∨ iz = 1 ∨ iz = 2 := by simpa using hi
              rcases h with rfl | rfl | rfl
              · exact ⟨0, .inl rfl, rfl⟩
              · exact ⟨1, .inr (.inl rfl), rfl⟩
              · exact ⟨2, .inr (.inr rfl), rfl⟩
            refine eq_of_add_eq (map_map_sum _ _ _) (map_map_sum _ _ _) ?_
            change
              ((myRanks A.card).map fun (t, r) =>
                -(((myChoose A.card 2 : ℚ) * (4 : ℚ) ^ r *
                  ((myNatChoose (2 - t) ((i : ℤ) - t) *
                    myNatChoose (A.card + t - 2 - 2 * r) (((s - 2 : ℕ) : ℤ) - r - i + t) : ℕ) : ℚ) /
                  scaleQ A.card)) * myExchangeMass A (t, r)).sum +
              evalSegs (zValue A s) (myDegreeSegments A.card s)
                (fun x _ => if (i : ℤ) = 0 then ((myChoose x 2 : ℚ), 0, 0)
                  else if (i : ℤ) = 1 then (0, (x : ℚ), 0) else (0, 0, (1 / 2 : ℚ))) = 0
            rw [ranks_map_sum]
            have hterm :
                (∑ tr ∈ (myRanks A.card).toFinset,
                  -(((myChoose A.card 2 : ℚ) * (4 : ℚ) ^ tr.2 *
                    ((myNatChoose (2 - tr.1) ((i : ℤ) - tr.1) *
                      myNatChoose (A.card + tr.1 - 2 - 2 * tr.2) (((s - 2 : ℕ) : ℤ) - tr.2 - i + tr.1) : ℕ) : ℚ) /
                    scaleQ A.card)) * myExchangeMass A tr) =
                ∑ tr ∈ (myRanks A.card).toFinset,
                  -(((A.card.choose 2 : ℚ) * (4 : ℚ) ^ tr.2 * (restorations A.card s tr.1 tr.2 i : ℚ) /
                    scaleQ A.card)) * myExchangeMass A tr := by
              refine sum_congr rfl fun tr _ => ?_
              rw [myChoose_eq, natChoose_restorations hs2]
            rw [hterm]
            have hseg :
                evalSegs (zValue A s) (myDegreeSegments A.card s)
                  (fun x _ => if (i : ℤ) = 0 then ((myChoose x 2 : ℚ), 0, 0)
                    else if (i : ℤ) = 1 then (0, (x : ℚ), 0) else (0, 0, (1 / 2 : ℚ))) =
                freqZ A s (fun x y => (localMoment i x y : ℚ)) := by
              refine evalSegs_degreeSegments (zValue A s) hs2 hsn _
                (fun x y => (localMoment i x y : ℚ)) fun x _ y => ?_
              rcases hi' with rfl | rfl | rfl
              · simp [localMoment, myChoose_eq, pairs_eq]
              · simp [localMoment]
              · have hc := localMoment_cast 2 x y
                simpa using hc
            rw [hseg]
            exact normalized_moment hv hd hs2 hsn
        · -- vacant rows
          refine all_map fun x hx => ?_
          rw [List.mem_range'_1] at hx
          have hx1 : 1 ≤ x := by omega
          have hxu : x ≤ A.card - s + 1 := by omega
          refine le_of_add_eq rfl (map_map_sum _ _ _) ?_
          change ((A.card : ℚ) * vValue A s x + 0) +
            evalSegs (zValue A s) (myDegreeSegmentAt A.card x)
              (fun _ start => ((x : ℚ) + ((s - 2 : ℕ) : ℚ) - (A.card : ℚ) +
                (if 2 ≤ x + start then 1 else 0), 0, 0)) ≤ 0
          rw [add_zero, evalSegs_vacant (zValue A s) hs3 hsn hx1 hxu]
          exact normalized_vacant hv hd hs2 hsn hx1
        · -- growth and uses rows
          refine all_cons ?_ (all_cons ?_ all_nil)
          · -- growth
            refine le_of_add_eq (map_append_map_sum _ _ _ _) rfl ?_
            change
              (((1 : ℚ) * uValue A (s - 1) + ((-1 : ℚ) * uValue A s + 0)) +
                ((List.range' 1 (A.card - (s - 1))).map fun x => (1 : ℚ) * vValue A s x).sum) + 0 ≤
              -(myChoose (A.card - 1) (s - 2) : ℚ) / scaleQ A.card
            have hlen : A.card - (s - 1) = A.card - s + 1 := by omega
            rw [hlen, range'_sum_eq, myChoose_eq]
            change ((1 : ℚ) * uValue A (s - 1) + ((-1 : ℚ) * uValue A s + 0) +
              ∑ x ∈ xSet A.card s, (1 : ℚ) * vValue A s x) + 0 ≤
              -((A.card - 1).choose (s - 2) : ℚ) / scaleQ A.card
            simp only [one_mul, neg_mul, add_zero]
            have hh := normalized_growth hv hs2 hsn
            linarith
          · -- uses
            refine eq_of_add_eq (map_cons_map_sum _ _ _ _) rfl ?_
            change
              (-((A.card : ℚ) * (myChoose (A.card - 1) (s - 2) : ℚ) / scaleQ A.card *
                  ((A.card - (s - 1) : ℕ) : ℚ)) * qValue A (s - 1) +
                ((List.range' 1 (A.card - (s - 1))).map fun (x : ℕ) =>
                  ((A.card : ℚ) * (x : ℚ)) * vValue A s x).sum) + 0 = 0
            have hlen : A.card - (s - 1) = A.card - s + 1 := by omega
            rw [add_zero, hlen, range'_sum_eq, myChoose_eq]
            have hh := normalized_uses hv hd hs2 hsn
            rw [hlen] at hh
            exact hh
    · -- cutAt rows
      refine all_flatMap fun k hk => ?_
      have hk' : myLowLength A.card ≤ k ∧ k ≤ A.card - myLowLength A.card := by
        change k ∈ List.range' (myLowLength A.card) (A.card + 1 - 2 * myLowLength A.card) at hk
        rw [List.mem_range'_1] at hk
        omega
      have hk2 : 2 ≤ k := by omega
      have hkn : k < A.card := by omega
      refine all_append ?_ ?_
      · -- complement cut
        refine all_ite (fun h2k => all_cons ?_ all_nil) (fun _ => all_nil)
        refine le_of_add_eq (map_append_map_sum _ _ _ _) rfl ?_
        change
          (((-1 : ℚ) * qValue A k + ((-1 : ℚ) * qValue A (A.card - k) + 0)) +
            (((myRanks A.card).filter fun (t, _) => decide (t = 0)).map fun (_, r) =>
              ((-1 : ℚ) * (4 : ℚ) ^ r *
                (myNatChoose (A.card - 2 - 2 * r) ((k : ℤ) - 1 - r) : ℚ) /
                (myChoose (A.card - 2) (k - 1) : ℚ)) * myExchangeMass A (0, r)).sum) + 0 ≤ -1
        rw [add_zero, ranks_filter_zero_sum]
        have hsum :
            (∑ tr ∈ (myRanks A.card).toFinset,
              if tr.1 = 0 then
                ((-1 : ℚ) * (4 : ℚ) ^ tr.2 *
                  (myNatChoose (A.card - 2 - 2 * tr.2) ((k : ℤ) - 1 - tr.2) : ℚ) /
                  (myChoose (A.card - 2) (k - 1) : ℚ)) * myExchangeMass A (0, tr.2)
              else 0) =
            ∑ tr ∈ (myRanks A.card).toFinset,
              if tr.1 = 0 then
                ((-1 : ℚ) * (4 : ℚ) ^ tr.2 * (edgeChoices A.card k 0 tr.2 : ℚ) /
                  ((A.card - 2).choose (k - 1) : ℚ)) * myExchangeMass A (0, tr.2)
              else 0 := by
          refine sum_congr rfl fun tr htr => ?_
          split_ifs with ht
          · have htr0 : (0, tr.2) ∈ (myRanks A.card).toFinset := by
              rcases tr with ⟨t, r⟩; dsimp only at ht ⊢; subst ht; exact htr
            rw [myChoose_eq, natChoose_edgeChoices htr0]
          · rfl
        rw [hsum]
        have hcomp := normalized_complement hv hd (by omega) hkn
        linarith
      · -- deletion cut
        refine all_ite (fun hklo => all_cons ?_ all_nil) (fun _ => all_nil)
        refine le_of_add_eq (map_append_map_sum _ _ _ _) rfl ?_
        change
          ((((k : ℚ) - 1) * qValue A k + ((1 - (k : ℚ)) * qValue A (k - 1) + 0)) +
            (((myRanks A.card).filter fun (t, _) => decide (t = 0)).map fun (_, r) =>
              ((r : ℚ) * (4 : ℚ) ^ r *
                (myNatChoose (A.card - 2 - 2 * r) ((k : ℤ) - 1 - r) : ℚ) /
                (myChoose (A.card - 2) (k - 1) : ℚ)) * myExchangeMass A (0, r)).sum) + 0 ≤ 0
        rw [add_zero, ranks_filter_zero_sum]
        have hsum :
            (∑ tr ∈ (myRanks A.card).toFinset,
              if tr.1 = 0 then
                ((tr.2 : ℚ) * (4 : ℚ) ^ tr.2 *
                  (myNatChoose (A.card - 2 - 2 * tr.2) ((k : ℤ) - 1 - tr.2) : ℚ) /
                  (myChoose (A.card - 2) (k - 1) : ℚ)) * myExchangeMass A (0, tr.2)
              else 0) =
            ∑ tr ∈ (myRanks A.card).toFinset,
              if tr.1 = 0 then
                ((tr.2 : ℚ) * (4 : ℚ) ^ tr.2 * (edgeChoices A.card k 0 tr.2 : ℚ) /
                  ((A.card - 2).choose (k - 1) : ℚ)) * myExchangeMass A (0, tr.2)
              else 0 := by
          refine sum_congr rfl fun tr htr => ?_
          split_ifs with ht
          · have htr0 : (0, tr.2) ∈ (myRanks A.card).toFinset := by
              rcases tr with ⟨t, r⟩; dsimp only at ht ⊢; subst ht; exact htr
            rw [myChoose_eq, natChoose_edgeChoices htr0]
          · rfl
        rw [hsum]
        have hdel := normalized_deletion hv hd hk2 hkn
        linarith
    · -- middle row (n even)
      refine all_ite (fun heven => all_cons ?_ all_nil) (fun _ => all_nil)
      change ((2 : ℚ) * uValue A (A.card / 2) + 0) + 0 ≤
        1 - ((myChoose A.card (A.card / 2) : ℚ) + 2) / scaleQ A.card
      rw [myChoose_eq]
      have hmid := normalized_middle hv hm (by omega : 2 * (A.card / 2) = A.card) (by omega)
      linarith

end OMA.Proof_Arxiv_2607_08366_H4_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H4_R1.H2 :=
  OMA.Proof_Arxiv_2607_08366_H4_R1_H2.main
