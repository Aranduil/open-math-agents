import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Data.List.Permutation
import Mathlib.Logic.Equiv.Fintype

/-!
# A compressed kernel check for the local marker obstruction

Matching data and the predicate are from the parent reduction PR #418966,
adapting @drdedge, PR #417091 (Apache 2.0), in turn adapting PR #396481.
The bit-table and include/skip gates are shared by source with sibling H1.

Every natural word stores one Boolean per selection. We split the 27
choices into 64 blocks of width 2^21. The threshold gates select exactly
the capped profiles with nine chosen rows in addition to the pivot.
The packet verifier extracts these bits in order, proving joint coverage
by a table with 27 membership columns and 30,689 positions.

In that table, order the four-user and three-user cells separately. Assign
three slots to the former and six to the latter. An injection into each
palette extends to a permutation, with empty slots absorbing unused masks.
The marker test rejects either two clashing carriers of the same marker or
a chosen row with neither type of witness. It suffices to test one marker
at a time using the at most four slots bearing it.
-/

namespace Placement
open Finset

abbrev C := Fin 7 × Fin 7 × Fin 7
def zs : List C :=
  [(0,3,6),(0,4,5),(0,5,4),(0,6,3),(1,2,6),(1,3,5),(1,4,4),(1,5,3),(1,6,2),
   (2,1,6),(2,2,5),(2,3,4),(2,4,3),(2,5,2),(2,6,1),(3,0,6),(3,1,5),(3,2,4),
   (3,3,3),(3,4,2),(3,5,1),(3,6,0),(4,0,5),(4,1,4),(4,2,3),(4,3,2),(4,4,1),
   (4,5,0),(5,0,4),(5,1,3),(5,2,2),(5,3,1),(5,4,0),(6,0,3),(6,1,2),(6,2,1),(6,3,0)]
def vecs : List (Fin 7 → Fin 7) :=
    [![5,3,1,6,4,2,0],![3,4,6,1,5,2,0],![4,2,5,6,1,3,0],![4,6,1,2,5,3,0],
    ![3,6,2,5,1,4,0],![5,2,6,1,3,4,0],![3,5,2,6,4,0,1],![4,2,6,3,5,0,1],
    ![5,2,4,6,0,3,1],![6,4,2,0,5,3,1],![3,5,6,2,0,4,1],![5,2,6,3,0,4,1],
    ![6,2,3,5,0,4,1],![5,3,6,0,2,4,1],![4,5,1,6,3,0,2],![3,6,4,1,5,0,2],
    ![4,6,1,3,5,0,2],![6,3,1,4,5,0,2],![3,4,5,6,0,1,2],![4,6,3,0,5,1,2],
    ![5,6,1,3,0,4,2],![6,3,5,0,1,4,2],![4,6,1,5,2,0,3],![6,2,5,1,4,0,3],
    ![5,2,6,4,0,1,3],![5,6,2,0,4,1,3],![6,4,1,5,0,2,3],![4,5,6,0,1,2,3]]
def row (v : Fin 7 → Fin 7) (i : Fin 7) : C := (i,v i,2-i-v i)
def pivot := ([(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)] : List C).toFinset
def parentDeck := (vecs.map fun v => univ.image (row v)).toFinset
def deck : List (Finset C) :=
  [{(0,5,4),(1,3,5),(2,1,6),(3,6,0),(4,4,1),(5,2,2),(6,0,3)},
   {(0,3,6),(1,4,4),(2,6,1),(3,1,5),(4,5,0),(5,2,2),(6,0,3)},
   {(0,4,5),(1,2,6),(2,5,2),(3,6,0),(4,1,4),(5,3,1),(6,0,3)},
   {(0,4,5),(1,6,2),(2,1,6),(3,2,4),(4,5,0),(5,3,1),(6,0,3)},
   {(0,3,6),(1,6,2),(2,2,5),(3,5,1),(4,1,4),(5,4,0),(6,0,3)},
   {(0,5,4),(1,2,6),(2,6,1),(3,1,5),(4,3,2),(5,4,0),(6,0,3)},
   {(0,3,6),(1,5,3),(2,2,5),(3,6,0),(4,4,1),(5,0,4),(6,1,2)},
   {(0,4,5),(1,2,6),(2,6,1),(3,3,3),(4,5,0),(5,0,4),(6,1,2)},
   {(0,5,4),(1,2,6),(2,4,3),(3,6,0),(4,0,5),(5,3,1),(6,1,2)},
   {(0,6,3),(1,4,4),(2,2,5),(3,0,6),(4,5,0),(5,3,1),(6,1,2)},
   {(0,3,6),(1,5,3),(2,6,1),(3,2,4),(4,0,5),(5,4,0),(6,1,2)},
   {(0,5,4),(1,2,6),(2,6,1),(3,3,3),(4,0,5),(5,4,0),(6,1,2)},
   {(0,6,3),(1,2,6),(2,3,4),(3,5,1),(4,0,5),(5,4,0),(6,1,2)},
   {(0,5,4),(1,3,5),(2,6,1),(3,0,6),(4,2,3),(5,4,0),(6,1,2)},
   {(0,4,5),(1,5,3),(2,1,6),(3,6,0),(4,3,2),(5,0,4),(6,2,1)},
   {(0,3,6),(1,6,2),(2,4,3),(3,1,5),(4,5,0),(5,0,4),(6,2,1)},
   {(0,4,5),(1,6,2),(2,1,6),(3,3,3),(4,5,0),(5,0,4),(6,2,1)},
   {(0,6,3),(1,3,5),(2,1,6),(3,4,2),(4,5,0),(5,0,4),(6,2,1)},
   {(0,3,6),(1,4,4),(2,5,2),(3,6,0),(4,0,5),(5,1,3),(6,2,1)},
   {(0,4,5),(1,6,2),(2,3,4),(3,0,6),(4,5,0),(5,1,3),(6,2,1)},
   {(0,5,4),(1,6,2),(2,1,6),(3,3,3),(4,0,5),(5,4,0),(6,2,1)},
   {(0,6,3),(1,3,5),(2,5,2),(3,0,6),(4,1,4),(5,4,0),(6,2,1)},
   {(0,4,5),(1,6,2),(2,1,6),(3,5,1),(4,2,3),(5,0,4),(6,3,0)},
   {(0,6,3),(1,2,6),(2,5,2),(3,1,5),(4,4,1),(5,0,4),(6,3,0)},
   {(0,5,4),(1,6,2),(2,2,5),(3,0,6),(4,4,1),(5,1,3),(6,3,0)},
   {(0,6,3),(1,4,4),(2,1,6),(3,5,1),(4,0,5),(5,2,2),(6,3,0)},
   {(0,4,5),(1,5,3),(2,6,1),(3,0,6),(4,1,4),(5,2,2),(6,3,0)}]

set_option maxHeartbeats 2000000 in
lemma data_ok : (pivot::deck).Nodup ∧ deck.length = 27 ∧ zs.Nodup ∧ zs.length = 37 ∧
    (pivot::deck).toFinset.biUnion id = zs.toFinset ∧ deck.toFinset = parentDeck.erase pivot := by
  decide +kernel

def allOn (k : Nat) : Nat := 2^(2^k)-1
def cube : Nat → List Nat
  | 0 => []
  | k+1 => (allOn k <<< (2^k)) :: (cube k).map (fun x => x ||| (x <<< (2^k)))

/-- Threshold gates by the include-or-skip recurrence for a list of masks. -/
def atleast (m : Nat) : List Nat → Nat → Nat
  | _, 0 => m
  | [], _+1 => 0
  | x::xs, k+1 => (x &&& atleast m xs k) ||| atleast m xs (k+1)

def exactN (m : Nat) (xs : List Nat) (k : Nat) :=
  atleast m xs k ^^^ atleast m xs (k+1)

abbrev Inputs := List (Finset C × Nat)
def hits (g : Inputs) (z : C) := g.filter fun p => decide (z ∈ p.1)
def masks (g : Inputs) := g.map Prod.snd

def screen (m : Nat) (xs : List Nat) : Nat :=
  let g := (pivot,m)::deck.zip xs
  let us := zs.map fun z => masks (hits g z)
  let a := us.map fun l => atleast m l 4
  let b := us.map fun l => exactN m l 3
  let cut := (us.map fun l => atleast m l 5).foldr Nat.lor 0 |||
    atleast m a 4 ||| atleast m b 7
  (exactN m xs 9) &&& (m ^^^ cut) &&& atleast m b 4 &&& atleast m a 1 &&& atleast m (a ++ b) 7

abbrev Pack := Nat × List Nat

def merge (a b : Pack) : Pack :=
  (a.1+b.1, List.zipWith (fun x y => (x &&& (2^a.1-1)) ||| (y <<< a.1)) a.2 b.2)

/-- Split at the middle, omit empty halves, and pack the surviving bits.
The new first column records the half that supplied each surviving bit. -/
def gather : Nat → Nat → Pack
  | 0, x => (x &&& 1,[])
  | k+1, x =>
    if x = 0 then (0,List.replicate (k+1) 0) else
    let a := gather k (x &&& allOn k)
    let b := gather k (x >>> (2^k))
    (a.1+b.1, ((2^b.1-1) <<< a.1) :: (merge a b).2)

def compress (p : List Nat) := gather 21 (screen (allOn 21) (p ++ cube 21))

abbrev full := allOn 21

def score (i : Nat) (xs : List Nat) := (xs.filter (fun x => x.testBit i)).length

lemma atleast_bit {i m : Nat} (hi : m.testBit i = true) (xs : List Nat) (k : Nat) :
    (atleast m xs k).testBit i = true ↔ k ≤ score i xs := by
  induction xs generalizing k with
  | nil => cases k <;> simp [atleast, score, hi]
  | cons x xs ih =>
    cases k with
    | zero => simp [atleast, hi]
    | succ k =>
      rw [atleast, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, ih, ih]
      cases hx : x.testBit i <;> simp [score, hx]
      omega

lemma exactN_bit {i m : Nat} (hi : m.testBit i = true) (xs : List Nat) (k : Nat) :
    (exactN m xs k).testBit i = true ↔ score i xs = k := by
  rw [exactN,Nat.testBit_xor]
  have ha := atleast_bit hi xs k
  have hb := atleast_bit hi xs (k+1)
  cases h : (atleast m xs k).testBit i <;> cases h' : (atleast m xs (k+1)).testBit i <;>
    simp [h,h'] at ha hb ⊢ <;> omega

lemma score_map {α : Type} (xs : List α) (f : α → Nat) (i : Nat) :
    score i (xs.map f) = (xs.filter (fun x => (f x).testBit i)).length := by
  simp [score,List.filter_map,Function.comp_def]

lemma fold_lor (xs : List Nat) (i : Nat) :
    (xs.foldr Nat.lor 0).testBit i = true ↔ ∃ x ∈ xs, x.testBit i = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (x ||| xs.foldr Nat.lor 0).testBit i = true ↔ _
    simp [ih]

def picked (i : Nat) (g : Inputs) :=
  (g.filter fun p => p.2.testBit i).map Prod.fst

lemma score_masks (i : Nat) (g : Inputs) :
    score i (masks g) = (picked i g).length := by
  simp [masks,score_map,picked]

lemma picked_hits (i : Nat) (g : Inputs) (z : C) :
    picked i (hits g z) = (picked i g).filter fun l => decide (z ∈ l) := by
  simp [picked,hits,List.filter_map,List.filter_filter,Function.comp_def,Bool.and_comm]

lemma count_hits {i : Nat} {g : Inputs} (nd : (picked i g).Nodup) (z : C) :
    score i (masks (hits g z)) = ((picked i g).toFinset.filter fun l => z ∈ l).card := by
  rw [score_masks,picked_hits,List.filter_toFinset,List.toFinset_card_of_nodup (nd.filter _)]

lemma count_joint {i : Nat} {g : Inputs} (nd : (picked i g).Nodup) (z w : C) :
    score i (masks (hits (hits g z) w)) =
    (((picked i g).toFinset.filter fun l => z ∈ l) ∩
      ((picked i g).toFinset.filter fun l => w ∈ l)).card := by
  have hn : (picked i (hits g z)).Nodup := by rw [picked_hits]; exact nd.filter _
  rw [count_hits hn, picked_hits, ← List.filter_toFinset]
  congr 1
  ext l
  simp +contextual

lemma score_filter (i : Nat) (f : C → Nat) (p : C → Prop) [DecidablePred p]
    (hp : ∀ z ∈ zs, (f z).testBit i = true ↔ p z) :
    score i (zs.map f) = (zs.toFinset.filter p).card := by
  rw [score_map,List.filter_toFinset,List.toFinset_card_of_nodup (data_ok.2.2.1.filter _)]
  congr 1
  apply List.filter_congr
  intro z hz
  exact Bool.eq_iff_iff.mpr ((hp z hz).trans decide_eq_true_iff.symm)

lemma fold_map {α : Type} (xs : List α) (f : α → Nat) (i : Nat) :
    ((xs.map f).foldr Nat.lor 0).testBit i = true ↔ ∃ z ∈ xs, (f z).testBit i = true := by
  simp [fold_lor]

lemma atleast_test {i m : Nat} (hi : m.testBit i = true) (xs : List Nat) (k : Nat) :
    (atleast m xs k).testBit i = decide (k ≤ score i xs) :=
  Bool.eq_iff_iff.mpr ((atleast_bit hi xs k).trans decide_eq_true_iff.symm)

lemma score_append (i : Nat) (xs ys : List Nat) :
    score i (xs ++ ys) = score i xs + score i ys := by
  simp [score]

lemma complement_bit {m i x : Nat} (hi : m.testBit i = true) (h : x.testBit i = true → False) :
    (m ^^^ x).testBit i = true := by
  rw [Nat.testBit_xor,hi,Bool.eq_false_iff.mpr h]
  rfl

lemma or_bit (i x y : Nat) :
    (x ||| y).testBit i = true ↔ x.testBit i = true ∨ y.testBit i = true := by simp

lemma and_bit (i x y : Nat) :
    (x &&& y).testBit i = true ↔ x.testBit i = true ∧ y.testBit i = true := by simp

/-- The kth cube has one mask per coordinate. Bits beyond the table are zero. -/
lemma cube_bound (k : Nat) (x : Nat) (hx : x ∈ cube k) (j : Nat) (hj : 2^k ≤ j) :
    x.testBit j = false := by
  induction k generalizing x j with
  | zero => simp [cube] at hx
  | succ k ih =>
    rw [Nat.pow_succ] at hj
    have lo : 2^k ≤ j := by omega
    have sub : 2^k ≤ j - 2^k := by omega
    rw [cube,List.mem_cons] at hx
    rcases hx with rfl|hx
    · simp [Nat.testBit_shiftLeft,allOn,Nat.testBit_two_pow_sub_one,not_lt.mpr sub]
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      simp [Nat.testBit_shiftLeft,ih y hy j lo,ih y hy _ sub]

def bits (i : Nat) (xs : List Nat) := xs.map fun x => x.testBit i

lemma allOn_bit {i k : Nat} (hi : i < 2^k) : (allOn k).testBit i = true := by
  simp [allOn,Nat.testBit_two_pow_sub_one,hi]

lemma cube_full (bs : List Bool) : ∃ i < 2^bs.length, bits i (cube bs.length) = bs := by
  induction bs with
  | nil => exact ⟨0,by decide,rfl⟩
  | cons b bs ih =>
    obtain ⟨i,hi,ei⟩ := ih
    rw [List.length_cons,Nat.pow_succ,cube]
    cases b
    · refine ⟨i,by omega,?_⟩
      unfold bits at ei ⊢
      simp [List.map_map,Nat.testBit_shiftLeft,show ¬i ≥ 2^bs.length by omega,Function.comp_def,ei]
    · refine ⟨i+2^bs.length,by omega,?_⟩
      unfold bits at ei ⊢
      rw [List.map_cons,List.map_map]
      have he : (allOn bs.length <<< (2^bs.length)).testBit (i+2^bs.length) = true := by
        simp [Nat.testBit_shiftLeft,allOn_bit hi]
      rw [he,List.cons.injEq]
      refine ⟨rfl,?_⟩
      refine Eq.trans ?_ ei
      apply List.map_congr_left
      intro x hx
      simp [Nat.testBit_shiftLeft, cube_bound _ _ hx _ (show 2^bs.length ≤ i+2^bs.length by omega)]

lemma picked_zip (i : Nat) (ls : List (Finset C)) (xs : List Nat) (p : Finset C → Bool)
    (h : bits i xs = ls.map p) : picked i (ls.zip xs) = ls.filter p := by
  induction ls generalizing xs with
  | nil => simp [picked]
  | cons l ls ih =>
    cases xs with
    | nil => simp [bits] at h
    | cons x xs =>
      obtain ⟨hx,hxs⟩ := List.cons.inj h
      have e := ih xs hxs
      unfold picked at e ⊢
      cases he : p l <;> simp [hx,he,e]

lemma score_zip (i : Nat) (ls : List (Finset C)) (xs : List Nat) (p : Finset C → Bool)
    (h : bits i xs = ls.map p) : score i xs = (ls.filter p).length := by
  have eql : ((bits i xs).filter id).length = ((ls.map p).filter id).length := by rw [h]
  simpa [score,bits,List.filter_map,Function.comp_def] using eql

lemma masksLen (k x : Nat) : (gather k x).2.length = k := by
  induction k generalizing x with
  | zero => simp [gather]
  | succ k ih =>
    rw [gather]
    split <;> simp [merge,ih]

lemma bits_zip (xs ys : List Nat) (len : xs.length = ys.length)
    (f : Nat → Nat → Nat) (i j : Nat) (h : ∀ x y, (f x y).testBit j = x.testBit i) :
    bits j (List.zipWith f xs ys) = bits i xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [bits]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      unfold bits at ih ⊢
      simp [h,ih _ len]

lemma bits_zip' (xs ys : List Nat) (len : xs.length = ys.length)
    (f : Nat → Nat → Nat) (i j : Nat) (h : ∀ x y, (f x y).testBit j = y.testBit i) :
    bits j (List.zipWith f xs ys) = bits i ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [bits]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      unfold bits at ih ⊢
      simp [h,ih _ len]

lemma mergeLo {a b : Pack} (h : a.2.length = b.2.length) {i : Nat} (hi : i < a.1) :
    bits i (merge a b).2 = bits i a.2 := by
  unfold merge
  dsimp only
  apply bits_zip _ _ h
  intro x y
  simp [hi,show ¬i ≥ a.1 by omega]

lemma mergeHi {a b : Pack} (h : a.2.length = b.2.length) (i : Nat) :
    bits (i+a.1) (merge a b).2 = bits i b.2 := by
  unfold merge
  dsimp only
  apply bits_zip' _ _ h
  intro x y
  simp

lemma gather_cover {k i x : Nat} (hi : i < 2^k) (hx : x.testBit i = true) :
    ∃ j < (gather k x).1, bits j (gather k x).2 = bits i (cube k) := by
  induction k generalizing i x with
  | zero =>
    have he : i = 0 := by simpa using hi
    subst i
    refine ⟨0,?_,rfl⟩
    simp only [gather]
    apply Nat.pos_of_ne_zero
    intro h
    have hh := congrArg (fun a : Nat => a.testBit 0) h
    simp only [Nat.testBit_and,hx] at hh
    contradiction
  | succ k ih =>
    have hn : x ≠ 0 := by intro h; simp [h] at hx
    let a := gather k (x &&& allOn k)
    let b := gather k (x >>> 2^k)
    have hl : a.2.length = b.2.length := by simp [a,b,masksLen]
    rw [gather,if_neg hn,cube]
    change ∃ j < a.1+b.1, bits j (((2^b.1-1) <<< a.1)::(merge a b).2) = _
    by_cases lo : i < 2^k
    · obtain ⟨j,hj,ej⟩ := ih (x := x &&& allOn k) lo (by simp [hx,allOn_bit lo])
      refine ⟨j,by change j < a.1 at hj;omega,?_⟩
      simp only [bits,List.map_cons,List.map_map,Function.comp_def]
      change ( ((2^b.1-1) <<< a.1).testBit j :: bits j (merge a b).2) = _
      rw [mergeLo hl hj]
      unfold bits at ej
      simp [bits,Nat.testBit_shiftLeft,show ¬j ≥ a.1 by exact not_le.mpr hj,show ¬i ≥ 2^k by omega,a,ej]
    · have hh : i-2^k < 2^k := by rw [Nat.pow_succ] at hi; omega
      obtain ⟨j,hj,ej⟩ := ih (x := x >>> 2^k) hh (by simp [Nat.testBit_shiftRight,show 2^k+(i-2^k) = i by omega,hx])
      change j < b.1 at hj
      refine ⟨j+a.1,by omega,?_⟩
      unfold bits at ej ⊢
      rw [List.map_cons,List.map_cons,List.map_map]
      change _ :: bits (j+a.1) (merge a b).2 = _
      rw [mergeHi hl]
      have he : (allOn k <<< (2^k)).testBit i = true := by
        simp [Nat.testBit_shiftLeft, allOn_bit hh,show i ≥ 2^k by omega]
      rw [Nat.testBit_shiftLeft] at he
      simp only [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Nat.add_sub_cancel,
        show j+a.1 ≥ a.1 by omega,hj,decide_true,Bool.true_and,List.cons.injEq]
      refine ⟨he.symm,?_⟩
      refine Eq.trans ej ?_
      apply List.map_congr_left
      intro y hy
      simp [Nat.testBit_shiftLeft,cube_bound _ _ hy _ (show 2^k ≤ i by omega),show i ≥ 2^k by omega]

def enlarge (p : List Nat) (w : Pack) : Pack :=
  (w.1, (p.map fun x => if x=0 then 0 else 2^w.1-1) ++ w.2)

def stable (u0 : Nat) (p : List Nat) : Prop := ∀ a ∈ p, a = 0 ∨ a = u0

def Valid (u0 : Nat) (k : Nat) (p : List Nat) (w : Pack) : Prop :=
  w.2.length = k + p.length + 21 ∧
  ∀ q : List Nat, q.length = k → stable u0 q → ∀ i < 2^21,
    (screen u0 ((q ++ p) ++ cube 21)).testBit i = true →
    ∃ j < w.1, bits j w.2 = bits i ((q ++ p) ++ cube 21)

variable {u0 : Nat}

lemma start (on : ∀ i < 2^21, u0.testBit i = true) (p : List Nat) (w : Pack) (hp : stable u0 p) (h : gather 21 (screen u0 (p ++ cube 21)) = w) :
    Valid u0 0 p (enlarge p w) := by
  subst w
  refine ⟨by simp [enlarge,masksLen],?_⟩
  intro q hq _ i hi hs
  rw [List.length_eq_zero_iff.mp hq,List.nil_append] at hs ⊢
  obtain ⟨j,hj,ej⟩ := gather_cover hi hs
  refine ⟨j,hj,?_⟩
  simp only [enlarge,bits,List.map_append,List.map_map,Function.comp_def]
  unfold bits at ej
  rw [ej]
  congr 1
  apply List.map_congr_left
  intro z hz
  rcases hp z hz with ez|ez
  · simp [ez]
  · have hne : u0 ≠ 0 := by
      intro h'
      have ht := on i hi
      rw [h'] at ht
      simp at ht
    rw [ez,if_neg hne]
    simp only [Nat.testBit_two_pow_sub_one,decide_eq_true hj, show u0.testBit i = true from on i hi]

lemma link {k : Nat} {p : List Nat} {x y : Pack}
    (hx : Valid u0 k (0::p) x) (hy : Valid u0 k (u0::p) y) :
    Valid u0 (k+1) p (merge x y) := by
  have hl := hx.1
  have hr := hy.1
  rw [List.length_cons] at hl hr
  have hlen : x.2.length = y.2.length := hl.trans hr.symm
  refine ⟨by simp [merge,hl]; omega,?_⟩
  intro q hq st i hi hs
  induction q using List.reverseRecOn with
  | nil => simp at hq
  | append_singleton r b _ =>
    have ln : r.length = k := by simpa using hq
    have sr : stable u0 r := fun a ha => st a (List.mem_append_left _ ha)
    rw [List.append_assoc r [b] p,List.singleton_append] at hs ⊢
    rcases st b (by simp) with eh|eh
    · rw [eh] at hs ⊢
      obtain ⟨j,hj,ej⟩ := hx.2 _ ln sr i hi hs
      exact ⟨j,Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _),(mergeLo hlen hj).trans ej⟩
    · rw [eh] at hs ⊢
      obtain ⟨j,hj,ej⟩ := hy.2 _ ln sr i hi hs
      refine ⟨j+x.1,?_,(mergeHi hlen j).trans ej⟩
      change j+x.1 < x.1+y.1
      omega

lemma transfer (on : ∀ i < 2^21, u0.testBit i = true) {w : Pack} (hw : Valid u0 6 [] w) (bs : List Bool) (h : bs.length = 27) :
    ∃ xs : List Nat, (∃ i < 2^21, bits i xs = bs) ∧
      (∀ i < 2^21, (screen u0 xs).testBit i = true → ∃ j < w.1, bits j w.2 = bits i xs) := by
  let p := (bs.take 6).map fun b => if b then u0 else 0
  have hp : p.length = 6 := by simp [p,h]
  have st : stable u0 p := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    cases b <;> simp
  have hq : (bs.drop 6).length = 21 := by simp [h]
  obtain ⟨i,hi,ei⟩ := cube_full (bs.drop 6)
  rw [hq] at hi ei
  refine ⟨(p ++ []) ++ cube 21, ⟨i,hi,?_⟩,hw.2 _ hp st⟩
  have eb : bits i p = bs.take 6 := by
    unfold bits p
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (bs.take 6)]
    apply List.map_congr_left
    intro b _
    cases b <;> simp [on i hi]
  rw [List.append_nil,bits,List.map_append,← bits,← bits,eb,ei,List.take_append_drop]

abbrev Mask := Finset (Fin 6)
def topMasks : List Mask := [{1,2,3},{2,0,4},{0,1,5}]
def lowerMasks : List Mask := [{0,3},{1,4},{2,5},{3,4},{3,5},{4,5}]
def clash (z w : C) := z.1 = w.1 ∨ z.2.1 = w.2.1 ∨ z.2.2 = w.2.2
instance (z w : C) : Decidable (clash z w) := by unfold clash; infer_instance

/-- Slots 0–2 are indexed by the number of preceding four-user cells.
Slots 3–8 are indexed by the number of preceding three-user cells. -/
def slot (m : Nat) (g : Inputs) (s : Nat) (z : C) :=
  let k := if s < 3 then 4 else 3
  let r := if s < 3 then s else s - 3
  let test y := exactN m (masks (hits g y)) k
  test z &&& exactN m ((zs.take (zs.idxOf z)).map test) r

def occ (m : Nat) (g : Inputs) (s : Nat) (z : C) : Nat :=
  ((zs.filter fun w => decide (clash z w)).map (slot m g s)).foldr Nat.lor 0

def played (m : Nat) (g : Inputs) (s : Nat) (l : Finset C) : Nat :=
  ((zs.filter fun z => decide (z ∈ l)).map (slot m g s)).foldr Nat.lor 0

def marker (m : Nat) (g : Inputs) (ss : List Nat) : Nat :=
  let bad := zs.map fun z =>
    let here := (ss.map fun s => slot m g s z).foldr Nat.lor 0
    let barred := (ss.map fun s => occ m g s z &&& (m ^^^ slot m g s z)).foldr Nat.lor 0
    here &&& barred
  let missing := g.map fun p =>
    let heavy := (ss.map fun s => played m g s p.1).foldr Nat.lor 0
    let light := (zs.map fun z =>
      if z ∈ p.1 then
        (m ^^^ atleast m (masks (hits g z)) 3) &&&
        (m ^^^ (ss.map fun s => occ m g s z).foldr Nat.lor 0)
      else 0).foldr Nat.lor 0
    p.2 &&& (m ^^^ (heavy ||| light))
  m ^^^ (bad.foldr Nat.lor 0 ||| missing.foldr Nat.lor 0)

def key (p : List Mask) (i : Fin 6) : List Nat :=
  (List.range 9).filter fun j => decide (i ∈ p[j]?.getD ∅)

/-- Four nested tables for the carrier sets. Padding by 9 lets us share
tests indexed by the same cells across different palette permutations. -/
def look : Nat → (List Nat → Nat) → List Nat → Nat
  | 0,f,_ => f []
  | k+1,f,ss =>
    let t := (List.range 10).map fun a => look k (fun xs => f (a::xs))
    let s := ss.headD 9
    (t[s]?.getD (fun _ => 0)) (ss.drop 1)

def wrap (m : Nat) (g : Inputs) (l : List Nat) : Nat :=
  marker m g (l.filter fun x => decide (x < 9))

def search (m : Nat) (xs : List Nat) (a : List Mask) : Nat :=
  let g := (pivot,m) :: deck.zip xs
  let tab := look 4 (wrap m g)
  (lowerMasks.permutations'.map fun b =>
      ((List.finRange 6).map fun i => tab (key (a++b) i)).foldr Nat.land m).foldr Nat.lor 0

abbrev Board := Finset (Finset C)

def unionOf (G : Board) := G.biUnion id
def users (G : Board) (z : C) := G.filter fun l => z ∈ l
def freq (G : Board) (z : C) := (users G z).card
def level (G : Board) (k : Nat) := (unionOf G).filter fun z => freq G z = k

def Shape (G : Board) : Prop :=
  (∀ z ∈ unionOf G, freq G z ≤ 4) ∧
  4 ≤ (level G 3).card ∧ (level G 3).card ≤ 6 ∧
  1 ≤ (level G 4).card ∧ (level G 4).card ≤ 3 ∧
  7 ≤ (level G 4).card + (level G 3).card

structure State (i m : Nat) (g : Inputs) (G : Board) : Prop where
  live : m.testBit i = true
  nd : (picked i g).Nodup
  pick : (picked i g).toFinset = G
  cells : ∀ p ∈ g, ∀ z ∈ p.1, z ∈ zs
  sub : unionOf G ⊆ zs.toFinset

lemma realize {m i : Nat} {xs : List Nat} {b : Board} (hm : m.testBit i = true)
    (hb : b ∈ (parentDeck.erase pivot).powersetCard 9)
    (he : bits i xs = deck.map (fun l => decide (l ∈ b))) :
    State i m ((pivot,m)::deck.zip xs) (insert pivot b) ∧ score i xs = 9 := by
  obtain ⟨sb,sz⟩ := mem_powersetCard.mp hb
  let p (l : Finset C) := decide (l ∈ b)
  obtain ⟨dd,_,_,_,united,base⟩ := data_ok
  have nd := (List.nodup_cons.mp dd).2.filter p
  have eb : (deck.filter p).toFinset = b := by
    unfold p
    rw [← List.filter_toFinset,base]
    ext l
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨sb h,h⟩⟩
  have pick : picked i ((pivot,m)::deck.zip xs) = pivot::deck.filter p := by
    have e := picked_zip i deck xs p he
    simp [picked] at e ⊢
    simp [hm,e]
  have np : (pivot::deck.filter p).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun h => (List.nodup_cons.mp dd).1 (List.mem_filter.mp h).1,nd⟩
  have hz (l : Finset C) (hl : l ∈ pivot::deck) (z : C) (hz : z ∈ l) : z ∈ zs := by
    rw [← List.mem_toFinset,← united]
    exact mem_biUnion.mpr ⟨l,List.mem_toFinset.mpr hl,hz⟩
  refine ⟨⟨hm,by rwa [pick],by rw [pick,List.toFinset_cons,eb],?_,?_⟩,?_⟩
  · intro q hq
    apply hz q.1
    have ln : deck.length = xs.length := by
      have := congrArg List.length he
      simpa [bits] using this.symm
    have hmem := List.mem_map_of_mem (f := Prod.fst) hq
    simpa [List.map_fst_zip ln.le] using hmem
  · intro z h
    obtain ⟨l,hl,hz'⟩ := mem_biUnion.mp h
    apply List.mem_toFinset.mpr
    apply hz l _ z hz'
    rcases mem_insert.mp hl with rfl|hl
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_toFinset.mp (base.symm ▸ sb hl))
  · rw [score_zip i deck xs p he,← List.toFinset_card_of_nodup nd,eb,sz]

variable {i m : Nat} {g : Inputs} {G : Board}

lemma count_cell (st : State i m g G) (z : C) :
    score i (masks (hits g z)) = freq G z := by
  rw [count_hits st.nd,st.pick]
  rfl

lemma live_cell (G : Board) (z : C) : z ∈ unionOf G ↔ 1 ≤ freq G z := by
  change z ∈ G.biUnion id ↔ 0 < (G.filter fun l => z ∈ l).card
  simp [card_pos,Finset.Nonempty]

lemma level_mem {z : C} {r : Nat} (hr : 1 ≤ r) :
    z ∈ level G r ↔ freq G z = r := by
  simp only [level,mem_filter,live_cell]
  exact and_iff_right_of_imp (by omega)

lemma screen_pass {xs : List Nat} (st : State i m ((pivot,m)::deck.zip xs) G)
    (size : score i xs = 9) (hs : Shape G) : (screen m xs).testBit i = true := by
  let g : Inputs := (pivot,m)::deck.zip xs
  let f z := masks (hits g z)
  let us := zs.map f
  let a := us.map fun l => atleast m l 4
  let b := us.map fun l => exactN m l 3
  have cc (z : C) : score i (f z) = freq G z := count_cell st z
  have cap (z : C) : freq G z ≤ 4 := by
    by_cases h : z ∈ unionOf G
    · exact hs.1 z h
    rw [live_cell] at h
    omega
  have ac : score i a = (level G 4).card := by
    unfold a us
    rw [List.map_map]
    have e : level G 4 = zs.toFinset.filter fun z => freq G z = 4 := by
      ext z
      rw [level_mem (by decide),mem_filter]
      exact ⟨fun h => ⟨st.sub ((live_cell G z).mpr (by omega)),h⟩,And.right⟩
    rw [e]
    apply score_filter
    intro z _
    rw [Function.comp_apply,atleast_bit st.live,cc]
    have := cap z
    omega
  have bc : score i b = (level G 3).card := by
    unfold b us
    rw [List.map_map]
    have e : level G 3 = zs.toFinset.filter fun z => freq G z = 3 := by
      ext z
      rw [level_mem (by decide),mem_filter]
      exact ⟨fun h => ⟨st.sub ((live_cell G z).mpr (by omega)),h⟩,And.right⟩
    rw [e]
    apply score_filter
    intro z _
    rw [Function.comp_apply,exactN_bit st.live,cc]
  obtain ⟨_,hb,hb',ha,ha',hab⟩ := hs
  unfold screen
  dsimp only
  simp only [and_bit,exactN_bit st.live,atleast_bit st.live,score_append]
  refine ⟨⟨⟨⟨size,?_⟩,bc.symm ▸ hb⟩,ac.symm ▸ ha⟩,?_⟩
  · apply complement_bit st.live
    simp only [or_bit,fold_map,atleast_bit st.live]
    rintro ((h|h)|h)
    · obtain ⟨l,hl,h⟩ := h
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hl
      rw [cc] at h
      exact Nat.not_lt_of_ge (cap z) h
    · exact (by omega : ¬4 ≤ score i a) h
    · exact (by omega : ¬7 ≤ score i b) h
  · change 7 ≤ score i a + score i b
    rw [ac,bc]
    exact hab

/-- The exact fold from the reduction, with names for its local operations. -/
def slate (G : Board) (z : C) : List Mask :=
  if freq G z = 4 then topMasks else lowerMasks

def feasible (z : C) (a : Mask) (q : C × Mask) : Prop :=
  a ≠ q.2 ∧ (clash z q.1 → Disjoint a q.2)

instance (z : C) (a : Mask) (q : C × Mask) : Decidable (feasible z a q) := by
  unfold feasible
  infer_instance

def cells : List C := (vecs.flatMap fun v => (List.finRange 7).map (row v)).dedup

def activeCells (G : Board) := cells.filter fun z => freq G z == 4 || freq G z == 3

def plans (G : Board) (s : List C) : List (List (C × Mask)) :=
  s.foldr (fun z ts => (slate G z).flatMap fun m =>
    (ts.filter fun t => t.all fun q => decide (feasible z m q)).map fun t => (z,m)::t)
      ([[]] : List (List (C × Mask)))

def witnesses (G : Board) (t : List (C × Mask)) : Prop :=
  ∀ l ∈ G, ∀ j : Fin 6, ∃ z ∈ l,
    (freq G z ≤ 2 ∧ ∀ q ∈ t, j ∈ q.2 → ¬ clash z q.1) ∨
    ∃ q ∈ t, z = q.1 ∧ j ∈ q.2

def heavy (G : Board) (z : C) := z ∈ level G 4 ∨ z ∈ level G 3
def owns (G : Board) (f : C → Mask) (j : Fin 6) (z : C) := heavy G z ∧ j ∈ f z

structure Palette (G : Board) (f : C → Mask) : Prop where
  menu : ∀ z, heavy G z → f z ∈ slate G z
  unique : ∀ z w, heavy G z → heavy G w → f z = f w → z = w
  apart : ∀ j z w, owns G f j z → owns G f j w → clash z w → z = w
  fill : ∀ l ∈ G, ∀ j : Fin 6, ∃ z ∈ l,
    (freq G z ≤ 2 ∧ ∀ w, owns G f j w → ¬ clash z w) ∨ owns G f j z

/-- Pull membership in the placement fold back to pairwise conditions. -/
lemma plan_ok {s : List C} {t : List (C × Mask)} (ht : t ∈ plans G s) :
    t.map Prod.fst = s ∧ (∀ q ∈ t, q.2 ∈ slate G q.1) ∧
    ∀ q ∈ t, ∀ r ∈ t, q.1 ≠ r.1 → feasible q.1 q.2 r := by
  induction s generalizing t with
  | nil =>
    simp [plans] at ht
    simp [ht]
  | cons z s ih =>
    rw [plans,List.foldr_cons,List.mem_flatMap] at ht
    obtain ⟨a,ha,m⟩ := ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    obtain ⟨hup,huv⟩ := List.mem_filter.mp hu
    obtain ⟨eq,menu,good⟩ := ih hup
    have hf (p) (hp : p ∈ u) : feasible z a p :=
      of_decide_eq_true (List.all_eq_true.mp huv p hp)
    refine ⟨by rw [List.map_cons,eq],?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact ha
      · exact menu _ h
    intro q hq r hr ne
    rcases List.mem_cons.mp hq with rfl|h
    · rcases List.mem_cons.mp hr with rfl|h'
      · exact (ne rfl).elim
      · exact hf r h'
    · rcases List.mem_cons.mp hr with rfl|h'
      · have hq' := hf q h
        refine ⟨hq'.1.symm,fun hc => (hq'.2 ?_).symm⟩
        unfold clash at hc ⊢
        exact hc.imp Eq.symm (fun h => h.imp Eq.symm Eq.symm)
      · exact good _ h _ h' ne

set_option maxHeartbeats 2000000 in
lemma cells_ok : cells.toFinset = zs.toFinset ∧ cells.Nodup := by decide +kernel

/-- Read a function on the heavy cells from a purported placement. -/
lemma palette_exists (cov : unionOf G ⊆ zs.toFinset)
    {t : List (C × Mask)} (ht : t ∈ plans G (activeCells G)) (hw : witnesses G t) :
    ∃ f, Palette G f := by
  obtain ⟨eq,menu,good⟩ := plan_ok ht
  have mem (z : C) : z ∈ activeCells G ↔ heavy G z := by
    rw [activeCells,List.mem_filter]
    have h : heavy G z ↔ freq G z = 4 ∨ freq G z = 3 := by
      rw [heavy,level_mem (by decide),level_mem (by decide)]
    rw [h]
    simp only [Bool.or_eq_true,beq_iff_eq,and_iff_right_iff_imp]
    intro e
    rw [← List.mem_toFinset,cells_ok.1]
    exact cov ((live_cell _ _).mpr (by omega))
  have nd : (t.map Prod.fst).Nodup := by
    rw [eq]
    exact cells_ok.2.filter _
  let f (z : C) : Mask := (t.map Prod.snd)[(t.map Prod.fst).idxOf z]?.getD ∅
  have paint (q : C × Mask) (hq : q ∈ t) : f q.1 = q.2 := by
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hq
    have h' : (t.map Prod.fst)[k]? = some q.1 := by simp [hk]
    have hn : k < (t.map Prod.fst).length := by
      by_contra! hh
      rw [List.getElem?_eq_none hh] at h'
      cases h'
    have hh : (t.map Prod.fst).idxOf q.1 = k := by
      have hm := List.idxOf_lt_length_of_mem (List.mem_iff_getElem?.mpr ⟨k,h'⟩)
      apply congrArg Fin.val (nd.get_inj_iff.mp
        (show (t.map Prod.fst).get ⟨_,hm⟩ = (t.map Prod.fst).get ⟨_,hn⟩ from
          (List.getElem_idxOf hm).trans
            (Option.some.inj ((List.getElem?_eq_getElem hn).symm.trans h')).symm))
    simp [f,hh,hk]
  have find (z : C) (hz : heavy G z) : (z,f z) ∈ t := by
    have hm := (mem z).mpr hz
    rw [← eq] at hm
    obtain ⟨⟨_,a⟩,ha,rfl⟩ := List.mem_map.mp hm
    rw [paint _ ha]
    exact ha
  refine ⟨f,fun z hz => menu (z,f z) (find z hz),?_,?_,?_⟩
  · intro z w hz hw' h
    by_contra ne
    exact (good _ (find z hz) _ (find w hw') ne).1 h
  · intro j z w hz hw' hc
    by_contra ne
    have d := (good _ (find z hz.1) _ (find w hw'.1) ne).2 hc
    exact disjoint_left.mp d hz.2 hw'.2
  · intro l hl j
    obtain ⟨z,hz,hc⟩ := hw l hl j
    refine ⟨z,hz,?_⟩
    rcases hc with ⟨h,hc⟩|⟨q,hq,rfl,hj⟩
    · exact .inl ⟨h,fun w hw' => hc _ (find w hw'.1) hw'.2⟩
    · have hm := List.mem_map_of_mem (f := Prod.fst) hq
      rw [eq] at hm
      exact .inr ⟨(mem q.1).mp hm,(paint q hq).symm ▸ hj⟩

def before (G : Board) (k : Nat) (z : C) :=
  ((zs.take (zs.idxOf z)).filter (fun w => decide (freq G w = k))).length

lemma before_card (G : Board) (k : Nat) (z : C) :
    before G k z = ((zs.take (zs.idxOf z)).toFinset.filter fun w => freq G w = k).card := by
  rw [before,List.filter_toFinset,List.toFinset_card_of_nodup]
  exact (data_ok.2.2.1.sublist (List.take_sublist _ _)).filter _

lemma before_lt (cv : unionOf G ⊆ zs.toFinset) {k : Nat} (hk : 1 ≤ k)
    {z : C} (hz : z ∈ level G k) : before G k z < (level G k).card := by
  rw [before_card]
  apply card_lt_card
  refine ⟨?_,fun hp => ?_⟩
  · intro w hw
    exact (level_mem hk).mpr (mem_filter.mp hw).2
  · have ez := List.mem_toFinset.mp (cv (mem_filter.mp hz).1)
    have ht := List.mem_toFinset.mp (mem_filter.mp (hp hz)).1
    exact lt_irrefl _ ((List.mem_take_iff_idxOf_lt ez).mp ht)

lemma before_strict (cv : unionOf G ⊆ zs.toFinset) {k : Nat}
    {z w : C} (hz : z ∈ level G k) (h : zs.idxOf z < zs.idxOf w) :
    before G k z < before G k w := by
  rw [before_card,before_card]
  have ez := List.mem_toFinset.mp (cv (mem_filter.mp hz).1)
  have zw := (List.take_sublist_take_left (l := zs) h.le).subset
  apply card_lt_card
  refine ⟨?_,fun hp => ?_⟩
  · intro x hx
    obtain ⟨hm,hn⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (zw (List.mem_toFinset.mp hm)),hn⟩
  · have hz' := hp (mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((List.mem_take_iff_idxOf_lt ez).mpr h),(mem_filter.mp hz).2⟩)
    exact lt_irrefl _ ((List.mem_take_iff_idxOf_lt ez).mp (List.mem_toFinset.mp (mem_filter.mp hz').1))

lemma before_inj (cv : unionOf G ⊆ zs.toFinset) (k : Nat) (z w : level G k)
    (eq : before G k z = before G k w) : z = w := by
  rcases Nat.lt_trichotomy (zs.idxOf z.val) (zs.idxOf w.val) with h|h|h
  · exact (Nat.ne_of_lt (before_strict cv z.property h) eq).elim
  · have hz := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (cv (mem_filter.mp z.property).1))
    have hw := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (cv (mem_filter.mp w.property).1))
    apply Subtype.ext
    have ee : zs[zs.idxOf z.val]? = some z.val := by rw [List.getElem?_eq_getElem hz,List.getElem_idxOf hz]
    rw [h,List.getElem?_eq_getElem hw,List.getElem_idxOf hw] at ee
    exact (Option.some.inj ee).symm
  · exact (Nat.ne_of_lt (before_strict cv w.property h) eq.symm).elim

/-- Extend the injective partial assignment on each tier independently.
This handles missing slots without assigning them to any actual cell. -/
lemma permuted_palette {k r : Nat} {ms : List Mask} {f : C → Mask}
    (cv : unionOf G ⊆ zs.toFinset) (hk : 1 ≤ k)
    (lim : (level G k).card ≤ r) (len : ms.length = r)
    (fm : ∀ z ∈ level G k, f z ∈ ms)
    (fi : ∀ z ∈ level G k, ∀ w ∈ level G k, f z = f w → z = w) :
    ∃ a ∈ ms.permutations', ∀ z ∈ level G k,
      a[before G k z]? = some (f z) := by
  let pos : level G k → Fin r := fun z =>
    ⟨before G k z,(before_lt cv hk z.property).trans_le lim⟩
  let num : level G k → Fin r := fun z =>
    ⟨ms.idxOf (f z),len ▸ List.idxOf_lt_length_of_mem (fm z z.property)⟩
  let color : Fin r → Mask := fun j => ms[j.val]'(by rw [len]; exact j.isLt)
  have recover (z : level G k) : color (num z) = f z :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (fm z z.property))
  have pin : Function.Injective pos :=
    fun z w e => before_inj cv k z w (congrArg Fin.val e)
  have nin : Function.Injective num := by
    intro z w e
    apply Subtype.ext
    exact fi _ z.property _ w.property ((recover z).symm.trans ((congrArg color e).trans (recover w)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair pos num pin nin
  have un : ((List.finRange r).map σ).Perm (List.finRange r) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
      (List.nodup_finRange _)).mpr
    intro j
    exact iff_of_true (List.mem_map.mpr ⟨σ.symm j,List.mem_finRange _,σ.apply_symm_apply j⟩)
      (List.mem_finRange _)
  have tab : (List.finRange r).map color = ms := by
    apply List.ext_getElem
    · simp [len]
    intro j hj hj'
    simp [color]
  refine ⟨_,List.mem_permutations'.mpr ((un.map color).trans (List.Perm.of_eq tab)),?_⟩
  intro z hz
  have ln := (before_lt cv hk hz).trans_le lim
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem (by simpa using ln)]
  rw [List.getElem_finRange]
  change some (color (σ (pos ⟨z,hz⟩))) = some (f z)
  rw [hσ,recover]

lemma slot_bit (st : State i m g G) (s : Nat) (z : C) :
    (slot m g s z).testBit i = true ↔
      freq G z = (if s < 3 then 4 else 3) ∧
      before G (if s < 3 then 4 else 3) z = (if s < 3 then s else s-3) := by
  unfold slot
  dsimp only
  rw [and_bit,exactN_bit st.live,exactN_bit st.live,count_cell st,score_map]
  simp only [before]
  rw [and_congr_right_iff]
  intro _
  apply iff_of_eq
  apply congrArg (fun l : List C => l.length = (if s < 3 then s else s - 3))
  apply List.filter_congr
  intro w _
  exact Bool.eq_iff_iff.mpr (((exactN_bit st.live _ _).trans (by rw [count_cell st])).trans
    decide_eq_true_iff.symm)

lemma key_size (a b : List Mask) (ha : a ∈ topMasks.permutations')
    (hb : b ∈ lowerMasks.permutations') (j : Fin 6) : (key (a++b) j).length ≤ 4 := by
  have ph := (List.mem_permutations'.mp ha).append (List.mem_permutations'.mp hb)
  let p := a++b
  let pred (q : Mask) := decide (j ∈ q)
  have hl : p.length = 9 := ph.length_eq
  have he : ((List.range 9).map fun h => p[h]?.getD ∅) = p := by
    apply List.ext_getElem
    · simp [hl]
    intro h h1 h2
    simp [List.getElem?_eq_getElem h2]
  have bound : ∀ j : Fin 6, ((topMasks++lowerMasks).filter fun m => decide (j ∈ m)).length ≤ 4 := by
    decide +kernel
  have hf : (p.filter pred).length ≤ 4 := (ph.filter pred).length_eq.trans_le (bound j)
  rw [← he,List.filter_map,List.length_map] at hf
  exact hf

lemma lookup_spec (d : Nat) (f : List Nat → Nat) (ss : List Nat)
    (sml : ∀ r ∈ ss, r < 9) (hl : ss.length ≤ d) :
    look d f ss = f (ss ++ List.replicate (d-ss.length) 9) := by
  induction d generalizing ss f with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst ss
    rfl
  | succ d ih =>
    cases ss with
    | nil =>
      rw [look]
      simp only [List.headD_nil,List.getElem?_map,List.getElem?_range (by decide : 9 < 10),
        Option.map_some,Option.getD_some,List.drop_nil]
      rw [ih _ [] (by simp) (by simp)]
      simp [List.replicate_succ]
    | cons x xs =>
      rw [List.length_cons] at hl
      have hx : x < 10 := Nat.lt_trans (sml x (by simp)) (by decide)
      rw [look]
      simp only [List.headD_cons,List.getElem?_map,List.getElem?_range hx,
        Option.map_some,Option.getD_some,List.drop_one,List.tail_cons]
      rw [ih _ xs (fun r hr => sml r (List.mem_cons_of_mem _ hr)) (by omega)]
      simp

lemma eval_tab (a b : List Mask) (ha : a ∈ topMasks.permutations')
    (hb : b ∈ lowerMasks.permutations') (j : Fin 6) (m : Nat) (g : Inputs) :
    look 4 (wrap m g) (key (a++b) j) = marker m g (key (a++b) j) := by
  have sm : ∀ s ∈ key (a++b) j, s < 9 :=
    fun s hs => List.mem_range.mp (List.mem_filter.mp hs).1
  rw [lookup_spec _ _ _ sm (key_size a b ha hb j),wrap,List.filter_append]
  have he : ((key (a++b) j).filter fun x => decide (x<9)) = key (a++b) j :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (sm x hx)
  rw [he]
  simp

lemma get_upper {a b : List Mask} {s : Nat} (h : s < a.length) :
    (a++b)[s]?.getD ∅ = a[s]?.getD ∅ := by rw [List.getElem?_append_left h]
lemma get_lower {a b : List Mask} {s : Nat} (h : a.length ≤ s) :
    (a++b)[s]?.getD ∅ = b[s-a.length]?.getD ∅ := by rw [List.getElem?_append_right h]

lemma palette_order {f : C → Mask} (st : State i m g G) (sh : Shape G) (pal : Palette G f) :
    ∃ a ∈ topMasks.permutations', ∃ b ∈ lowerMasks.permutations', ∀ j : Fin 6, ∀ z ∈ zs,
       (∃ s ∈ key (a++b) j, (slot m g s z).testBit i = true) ↔ owns G f j z := by
  have gt := sh.2.2.2.2.1
  have gb := sh.2.2.1
  obtain ⟨a,ha,ea⟩ := permuted_palette (f := f) st.sub (k := 4) (by decide) gt
    (ms := topMasks) (by decide)
    (fun z hz => by simpa [slate,(mem_filter.mp hz).2] using pal.menu z (.inl hz))
    (fun z hz w hw => pal.unique _ _ (.inl hz) (.inl hw))
  obtain ⟨b,hb,eb⟩ := permuted_palette (f := f) st.sub (k := 3) (by decide) gb
    (ms := lowerMasks) (by decide)
    (fun z hz => by simpa [slate,(mem_filter.mp hz).2] using pal.menu z (.inr hz))
    (fun z hz w hw => pal.unique _ _ (.inr hz) (.inr hw))
  have al : a.length = 3 := (List.mem_permutations'.mp ha).length_eq
  refine ⟨a,ha,b,hb,?_⟩
  intro j z _
  constructor
  · rintro ⟨s,hk,hs⟩
    obtain ⟨le,hh⟩ := List.mem_filter.mp hk
    have hv := of_decide_eq_true hh
    rw [slot_bit st] at hs
    by_cases h : s < 3
    · simp [h] at hs
      have hm := (level_mem (G:=G) (by decide : 1 ≤ 4)).mpr hs.1
      have he := ea z hm
      rw [hs.2] at he
      rw [get_upper (by omega),he] at hv
      exact ⟨.inl hm,hv⟩
    · simp [h] at hs
      have hm := (level_mem (G:=G) (by decide : 1 ≤ 3)).mpr hs.1
      have he := eb z hm
      rw [hs.2] at he
      rw [get_lower (by omega),al,he] at hv
      exact ⟨.inr hm,hv⟩
  · rintro ⟨hz,hj⟩
    rcases hz with hz|hz
    · have h := (before_lt st.sub (by decide : 1 ≤ 4) hz).trans_le gt
      refine ⟨before G 4 z,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
      · rw [get_upper (by omega),ea z hz]
        simpa using hj
      · rw [slot_bit st]
        simp [h,(mem_filter.mp hz).2]
    · have h := (before_lt st.sub (by decide : 1 ≤ 3) hz).trans_le gb
      refine ⟨before G 3 z + 3,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
      · rw [get_lower (by omega),al,Nat.add_sub_cancel,eb z hz]
        simpa using hj
      · rw [slot_bit st]
        simp [(mem_filter.mp hz).2,show ¬ before G 3 z + 3 < 3 by omega]

lemma fold_land {α : Type} (xs : List α) (f : α → Nat) (hi : m.testBit i = true) :
    ((xs.map f).foldr Nat.land m).testBit i = true ↔ ∀ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [hi]
  | cons x xs ih =>
    rw [List.map_cons,List.foldr_cons]
    change (f x &&& _).testBit _ = true ↔ _
    simp [ih]

lemma occupied (z : C) (s : Nat) :
    (occ m g s z).testBit i = true ↔
    ∃ w ∈ zs, clash z w ∧ (slot m g s w).testBit i = true := by
  rw [occ,fold_map]
  simp only [List.mem_filter,decide_eq_true_eq,and_assoc]

/-- An actual cover forces the bit of every single-marker test. -/
lemma marker_pass {f : C → Mask} (st : State i m g G) (pal : Palette G f)
    (ss : List Nat) (j : Fin 6)
    (ks : ∀ z ∈ zs, (∃ s ∈ ss, (slot m g s z).testBit i = true) ↔ owns G f j z) :
    (marker m g ss).testBit i = true := by
  unfold marker
  dsimp only
  apply complement_bit st.live
  rw [or_bit,fold_map,fold_map]
  rintro (⟨z,hz,h⟩|⟨p,hp,h⟩)
  · rw [and_bit,fold_map,fold_map] at h
    obtain ⟨ph,s,hs,sh⟩ := h
    rw [and_bit,occupied] at sh
    obtain ⟨⟨w,hw,c,h⟩,miss⟩ := sh
    have e := pal.apart j z w ((ks z hz).mp ph) ((ks w hw).mp ⟨s,hs,h⟩) c
    subst w
    rw [Nat.testBit_xor,h,st.live] at miss
    contradiction
  · rw [and_bit] at h
    have hpG : p.1 ∈ G := by
      rw [← st.pick,List.mem_toFinset]
      exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,h.1⟩,rfl⟩
    obtain ⟨z,hz,hcov⟩ := pal.fill p.1 hpG j
    have hz' := st.cells p hp z hz
    have bad := h.2
    rw [Nat.testBit_xor,st.live] at bad
    have bit : ∀ u : Bool, (true ^^ u) = true → u = false := by decide
    replace bad := bit _ bad
    rw [Bool.eq_false_iff] at bad
    apply bad
    rw [or_bit,fold_map,fold_map]
    rcases hcov with ⟨light,free⟩ | owner
    · right
      refine ⟨z,hz',?_⟩
      rw [if_pos hz,and_bit]
      constructor
      · apply complement_bit st.live
        rw [atleast_bit st.live,count_cell st]
        omega
      · apply complement_bit st.live
        rw [fold_map]
        rintro ⟨s,hs,hs'⟩
        obtain ⟨w,hw,c,act⟩ := (occupied _ _).mp hs'
        exact free w ((ks w hw).mp ⟨s,hs,act⟩) c
    · left
      obtain ⟨s,hs,act⟩ := (ks z hz').mpr owner
      refine ⟨s,hs,?_⟩
      rw [played,fold_map]
      exact ⟨z,List.mem_filter.mpr ⟨hz',decide_eq_true hz⟩,act⟩

lemma search_pass {xs : List Nat} {f : C → Mask}
    (st : State i m ((pivot,m)::deck.zip xs) G)
    (sh : Shape G) (pal : Palette G f) :
    ∃ a ∈ topMasks.permutations', (search m xs a).testBit i = true := by
  obtain ⟨a,ha,b,hb,hk⟩ := palette_order st sh pal
  refine ⟨a,ha,?_⟩
  unfold search
  dsimp only
  rw [fold_map]
  refine ⟨b,hb,?_⟩
  rw [fold_land _ _ st.live]
  intro j _
  rw [eval_tab a b ha hb j]
  exact marker_pass st pal _ j (hk j)

theorem reject (w : Pack) (hc : Valid full 6 [] w)
    (check : ∀ a ∈ topMasks.permutations', search (2^w.1-1) w.2 a = 0)
    (b : Board) (hb : b ∈ (parentDeck.erase pivot).powersetCard 9)
    (sh : Shape (insert pivot b)) (t : List (C × Mask))
    (ht : t ∈ plans (insert pivot b) (activeCells (insert pivot b)))
    (hw : witnesses (insert pivot b) t) : False := by
  let bs := deck.map fun l => decide (l ∈ b)
  have hl : bs.length = 27 := by simp [bs,data_ok.2.1]
  obtain ⟨xs,⟨i,hi,ei⟩,hs⟩ := transfer (fun _ h => allOn_bit h) hc bs hl
  obtain ⟨st,size⟩ := realize (allOn_bit hi) hb ei
  obtain ⟨j,hj,ej⟩ := hs i hi (screen_pass st size sh)
  have hp : (2^w.1-1 : Nat).testBit j = true := by simp [hj]
  obtain ⟨st',_⟩ := realize hp hb (ej.trans ei)
  obtain ⟨f,pal⟩ := palette_exists st'.sub ht hw
  obtain ⟨a,ha,e⟩ := search_pass st' sh pal
  rw [check a ha] at e
  simp at e

/- The large hexadecimal words are untrusted packet data. Each check certifies
an exact output of the kernel-evaluated compressor. Transparent PLift
certificates keep the large checks in separate declarations. -/
lemma stable_cons {p : List Nat} (h : stable full p) {x : Nat} (e : x = 0 ∨ x = full) :
    stable full (x::p) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hp
  · exact e
  · exact h _ hp

lemma stable_empty : stable full [] := by intro a ha; simp at ha

lemma seed {p : List Nat} {w : Pack} (hp : stable full p) (h : PLift (compress p = w)) :
    Valid full 0 p (enlarge p w) := start (fun _ hi => allOn_bit hi) p w hp h.down

def word000000 : Pack := (47,[0x7fffffffff80,
  0x400000000000,
  0x3ffffe00007e,
  0x3fff81fff07f,
  0x3c0040000078,
  0x20001000000,
  0x1c038ff8f05,
  0x403004f06c82,
  0x2001c80871,
  0x63bfffee5ff7,
  0x110804102680,
  0xcc43805810c,
  0x404020b7f78f,
  0x1c2353400840,
  0x282031000,
  0x7fffff8dfbff,
  0x6ed460b7f10f,
  0x1809c3727ce0,
  0xc088339,
  0x773fdf480ef2,
  0x63dfbe3ff79f])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check000000 : PLift (compress [0,0,0,0,0,0] = word000000) := ⟨by decide +kernel⟩
def block000000 : Pack := enlarge [0,0,0,0,0,0] word000000
lemma ok000000 : Valid full 0 [0,0,0,0,0,0] block000000 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) check000000

def word000001 : Pack := (445,[0x1ffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000,
  0x1ffffffe000000000000000000000000000000000000000001ffffffffc00000000000000000000000000000000000000000000000000000,
  0x1c000001ffffffffffffffffe0000000000000000000000001fe0000003fffffffffffffffffffff00000000000000000000000000000000,
  0x13fffff1fffffffffffff8001fffffffffffffffffffff0001fdfffff03fffffffffffffffff0000fffffffffffffffffffffffffffffe00,
  0x3f0000dffc00000000004001fffffff80000000000000f001f3fffc0f3ffffffffff0000000ffc0fffffffffffffffc00000000000001ff,
  0x80000003e0000000000001e0000007ff0000000000008000000000000000000000c0000000000fc00000000000003fff8000000000000,
  0xc07f8020001ffff000003f801ffff80400fffffffc000c7fe09800380fff800000003ff8000f83f03fffff0000000030007ffffffffc1f0,
  0x60000000000ffc0020400000040200ffe00003e000400006002400007f8000003007800042003e0000fff000000c007c00000003d0f,
  0x60181800100008038050401000000180e01f00021800f8000500028bc0607f00000f067808310821fe00f00ffe0003f87bffff0003ac8,
  0x1fcdf5ff0039ff80ff3fe7f7f0ffe07c7feff9efe03dfceffdcf7fe3ffffffe78ffc0fffffffffffe39f9f0ff8f81f83ffffffffcfff3fff,
  0x2210040700080704084108a08e01c301409040e1800409072000800000301144c038a00104000ac5170700006071c700040200028000084,
  0x8000008000200010410020002108009160002000a0000000000c000020060000000400008081c800000126800001c0007c08022,
  0x1102024c6600f07f308198cbd08e006829144798172102e6023dae1ff7c0009b30024bfc747c003f7de05ae0c784117ff87c5be03ffef727,
  0x880ed3a8df60c068e67576ca7599b93c681b05785c2bd7d8d0010100020b468af0010020003a740040409103172ec840000001c14214c59,
  0x1000a001000b0000104820200001020190670011102300000404081000000000800000003a004000000000844800582034030203100400,
  0x1ffffffff7ff66e56dff7dfffb2575b5dfe010f6edeffdfbfffe9df53fd00807ff7fbcc3dbf79bdfc016607008afef849fe824fff8bfcad0,
  0x15fa9a055f8f515f39c8a8115e1e67ef28760aa04aff3a7b46bba3dfeec82ada31f1758dee2c7e133cc346ff6b9cc33fd63a5291324fe32a,
  0x1200400000000080100000ce5f804008414a9edf10b880338bc46233b800cc942b2d1bb46a3c3087deff7ffffe6111288985797f7f,
  0x200000000000002000002000000064624064191d4800d13be01483c449858209a029000120010fcbc542c0849080,
  0xa34559e98ec048086480706ed61b887d04a1024a04ad53c914241200b0004644864100000810780020fa10512f3a98414808024480228dd,
  0x4492a602212bbbb5337fafbe2820008a7b1ef1bffd56f837e158efcf7c7d101069fef7f9fff78fffde01ff2fd0056fbebffff7fffffd737])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check000001 : PLift (compress [full,0,0,0,0,0] = word000001) := ⟨by decide +kernel⟩
def block000001 : Pack := enlarge [full,0,0,0,0,0] word000001
lemma ok000001 : Valid full 0 [full,0,0,0,0,0] block000001 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) check000001

def block00000 : Pack := merge block000000 block000001
lemma ok00000 : Valid full 1 [0,0,0,0,0] block00000 := link ok000000 ok000001

def word000010 : Pack := (563,[0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000,
  0x7ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000,
  0x7ffe00000fffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000004ffffffffffffffffffffffff80000000000,
  0x400180000ffffffffffffffffffc00000000000000000000000000003fffffffffffffffffffc00000000000000000000000000002fffffffffffffe00000000007fffffc0000,
  0x380078000ffe0000000000000003ffffe000000000000000000000003e0000000000000000003ff000000000000000000000000006ffffffe0000001fffffc00007f80003f800,
  0x4000001c00000000000000000001ff80000000000000000000001ffffe0000000000000200fffff000000000000000000000000000018000000000003800000600000400,
  0x780038000003ffffc000000000200000007ffffffffe000000000000100001fffffffe00000000e0000fffffffffffffff0000001c0000007f800018000007fe0601fff3e7ff,
  0x70037e0000000003ffffc00001fc000007ffe000001fffe00000003cf0001ffff0001ffff81f01c000fffffe000000000ffffff03800000407c0007e0000401f981e00c1bff,
  0x641677188013f0003c0003f000002001007e01fc00018001ff8000031fff01ff80ff01fc00610c9ff80fe0001fffff0000fff0007ffff001ff7fffd7dfe037fdf7ffffefdfff,
  0x20420c0f0000e000380020c00003800c0410003e0004001007fe00008c081c060f0818200000842040c1f001fe000fe00c0080000700c013c63f02610003fc1e8059e0a07e0,
  0x2110000000e0809e0227f0103c01e07c02020f1839e003800c0601e008020403018886001c010c001830018f0001f00e1003007000a000380000200010c1c0022004011010018,
  0x108818816098205180000f0c23f01963818118c4251f02700bc5c19fc2010b8080000dc40384837237efb060e1000e09dfc0e04f8814c02703081ce280bdbea10052100d0b204,
  0x1008704010000000008200000003000000921000004002013010000800500464001032400a26003c41c89ce00105ee2800ef49020080000000000001f882a0802409e379f,
  0x805004204344f29f8170c78dbe39e626078e46f8c98902fc1b8c94f2767832ae013412c0933731986038c00421909f009b0de18f049e004c08600104a322400d901000004802,
  0x40038001d002080561008246d30c0000000000010004f00c30302e3ec00000400040c08701adc000000808001804848024529944380010002000038c000000100000800200000,
  0x7ffffdffffeff6ba9eff79ffffdf67fffff8033ffff37f9bffffffffdedfffa17bbfff78ec5fecfd7fff4f9737ffffffbbff77b3ff0feffffffffffff7ffffffffafe3fffed79,
  0x5caebdeeffdff1c0ddfc6fef8cbe7d9bfff992e2467eedf7a76bfcc9bffdfffc9ff63bf3f6fabff6cdff777efed46477e7692dafef5e3cd7ec7dda5b8e6b7d8ee6fa6e85eb6d7,
  0x4005801210198d067102941126fad058c060c649c3f8cdfe608801453f3266635110b2a7dfffff188217000cca0b1ae01752df7efae09b0ae87180750e16540d675f82d25d886,
  0x37da7fb5a000000006804000000400841b97291040472b011e5606b24000108000082440800000e379c0323325b6ff1b58a5200107b057791e2977efb5cc8b79157fffff3f969,
  0x2b766e7f82200200080100010409aeb47f5e650488831005ddf29aadc00040002001400a4c1275d9df02a801012bd1c0009fef9094010a00800240007bfc05201981002014820,
  0x880807106407f2448b3807974010da4a818a0332de6fae00d7772c000bde40ee01fe133edc02620fd16fffe40223efff412ff790025ff7198adbe8103fad7eaa4fd7fc27ff])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check000010 : PLift (compress [0,full,0,0,0,0] = word000010) := ⟨by decide +kernel⟩
def block000010 : Pack := enlarge [0,full,0,0,0,0] word000010
lemma ok000010 : Valid full 0 [0,full,0,0,0,0] block000010 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) check000010

def word000011 : Pack := (974,[0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3ffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3ff000000000000001fffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000007fffffff800000000000003ffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000,
  0x3e0fffffff80000001fffffffffffffc0000000000000fffffffffffffffffffffffffffffffffffc000000000000000000000000007fff80007ffffffff800003fffffffffffffffffffffffffff0000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000,
  0x10ff800007f000001fc000000000003f800000000000fffffffff000000000000000000000000003fffffe000000000000000000007f807fc07fffe00007fc003fffffffffff8000000000000000ffffffffffe00000000007fffffffffffffffffffffffe0000000000000000000003ffffffffffffe000000,
  0x6000000c0000003f800000000000700000000000f80000000ffffff800000000000000000003000001ffffc0000000000000000000000000001c00000200000000000000780000000000000000000000001f0000000007ff0000000000000000000001ffff800000000000000003f800000000001f80000,
  0xf001ff8040bff0000007fffc00000380ffff000000007fff8000fc00007fffffffffffc00000000ffe00180003fffffffffffff00007c003fff8003e00403fffffff000000007fffffe00000000ffe000000010ffffffff8400ffffffc00000000000000100007fffffffffffff000207fffffffc001f7ffff,
  0x400030080000000003fc000040f800e000000000007e0003f0007ffffe0000003f0000000f0000000003e000000000000fe000000000000021000000000000ffc000007fc0001e0000000001c00000000f00000006000ffc0003fff000000000001c0007ff00000000000ffc007e0000003f8007fff8,
  0x2008050030000c07800307c00383fe000684009ff0000060000100038c007f0001ffe00030ff0000000180078003dfffe0000000081e0406000787e198fc3fbfc3fc00fc3c0006703c0011fff8000c013f800000c0ff800005ffefe3fe03ffcfffffff00001fff87fcfffffff0000fe3ff7dffe0003f7dcfff06,
  0x108001e02c383a0c79e0062000438102204300de0fe0087f0041fcc04b0060f801e01f0000e0f80028e160107e021f001fffc0000601023183c44719e4fb703c3b0380820380056f03e01dfc07f80300007fc001e8e07fc007b01c120183000f000000ff001ffc77e3fff8000ff00e031861801f800003bffc85,
  0x8440018000603f00100c01c002060c11034e001c81e0610e030e3b028e050c781101cf82818840006985f04418130e01f003ff001008000722220840000001020807041a07f818883180383870700f8b8603f000618783c0000030d8002e028ff0000c0f0038264128007c0080f010000127018602040600062,
  0x201000000002000001010a000000000040101001c081208069e0820000f8287000003f8006010833040809c10f0200e00000000000100000000080800400c00226060000084004000c08b84201000c000000002002e000260401804c0fe00000f006002007c00200600c00004080e06181030040014,
  0x200000800000860000003000800101903d8400a008000830000000000000040c050000004c000101e000040020c038ccfb00000004100083810102182e0423400000000000204a002002300206000470e00203fd64023e400108801a00010000100b000c000400800003c040c811c0003c91fff8083e002fb,
  0x521f2079165e9c610dab512e3764d60cff89739b78177cc7e2f0d7f155d8614302f017784d07fe43df5707a303c421fc3bc0c09fcf82089450088621200160102324a30411c54d250758a1040141647d6d9209fd5053c31985d88150140042338f8c02e88280119c503e61001cabcd0328039c1065eac030309,
  0x601808663800001461c0028d8010b780000060021c1e00000840004001b010b4c0840403f2e37dbc00000080020414040031f0d00d000280000000000770002100000001813580018010008c4344000008030900020000010010000de10821024813800048018000840118f01240bcbc0000080000008000240,
  0x3fff7f79ffffdfffffa7d8c5348fffdfff07fdfffffffc9a01c3fb00e9e58004abb4bf3ec2ffffb7f39fffeffffc3fffff7ffff2f7bffffffff87fffdffffffffc08210b158e8f800edaffffffbfb03a3fffff7ff0fffffd7f90d0401c1d41ab9e7587eff363dff900b3eff8ffdff4a7ffd7f1b981e97ffb8007,
  0x389a4e515e19d12aa6753a839edcb2bed98e18f60719d9a793da9e06f692b9b27e52eacd5ba7627fdb468ecbaffa8332286a7ac60b79fbd008185c5f6b81cfc5c407dfafd8422a0fe927ec0a726af802450ecc6f3b86a3cbff4a72fb33bc3b54034ff6bd6ff411be0f0e186fedb4f23ea78f6675dff5f61c799f,
  0xa80400064491040801142520000004282709300412000834442110000000000124297d5b017b00019fa409150008220040b3e9fc101c6400028c1a40050184200254c8115090565fc30088155477c2803bbc9701963cda012004287ab6fa73ae7d12deae000800010d42984b3ffec18004c0777ffe006768,
  0x540000009204118a000040000004052000680450361000000000000020040000000000400100028000898584d1a8c1210042a4d0020c46baf7a122c52da9fac9dd350026e8a00025a820e53bcbbda82904c742000ac38f29a6e520c6054dc5cd122b49314166a0b2a89297f2b16021cd7c8f2a2c8b515edcbd,
  0x1201000806820069a0000000000000822500102c0fa6000400000000000000000000000800008056400647082ac5004c0148579bf48000395800000000012c00800000000000000000000002000000198618a0a40090d500180000000000000000004004000008000004000400000001aa01020004688081000,
  0x20000aa058002607c0048284800000400010220086ea001240021d8036f82499600019287009c8cc02a23705f4c24201481815f76a0002000480000041e80047c00800007a5b921000074141dcbe3dc003355f4287000c6e280000000ec00000000db57bfe0af58755420013273505d40000246fb8006b1adf2])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check000011 : PLift (compress [full,full,0,0,0,0] = word000011) := ⟨by decide +kernel⟩
def block000011 : Pack := enlarge [full,full,0,0,0,0] word000011
lemma ok000011 : Valid full 0 [full,full,0,0,0,0] block000011 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) check000011

def block00001 : Pack := merge block000010 block000011
lemma ok00001 : Valid full 1 [full,0,0,0,0] block00001 := link ok000010 ok000011

def block0000 : Pack := merge block00000 block00001
lemma ok0000 : Valid full 2 [0,0,0,0] block0000 := link ok00000 ok00001

def word000100 : Pack := (609,[0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000,
  0x1fffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000000000000000,
  0x1ff00000007ffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000020fffffe0000000000000000000000000000000000,
  0xffe00007e00000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000001cf00001fffffffffffffffffffffffffff8000000,
  0x1e0801fc0061fffc0000000007fffffffffffffffffff0000000000000000000000000000000000007fffffffffffc000000000000000003feffffdfffffffffffffffff80000000007ffff00,
  0x4000200100003c000000007e000000000000000000fffffff000000000000000000000000000004000000000003ffff000000000000000000001f00000000000000007e000000000000080,
  0x301c1f801c0003fffc000001fff800000000000000ff00000fffffffffffffe0000000000000003fe0000000003f000fffffff000000100c00000fffc00000000000071ffff00007f0007f,
  0x180f039870c3fc03fc03ffe0000007fffffff000000000f8000ffffffffff0001ffffffffff800003f9fff00000000f80fffe000ffffffc093e0020f003fffffe0000000dff00fffff0fffff,
  0x4000010408003000203801000000600000000000000e087800fff0000000e001ffe000000070000000000c0000030060f001000f800001fca1e01ccfc3f80001ffff807bfcf8fffe6ef007c,
  0x11f7ef33ff9e3033fffffffffe1fc01fff8000fff8000feffff8fe0ffffc00ff81ff1ffff0007ffe0785fe03fff803fffffff9ffcfffffc3fdfffffeeffbffffe1ffc07e7fffffffffffffeff,
  0x800808400010e023010260001103818007f0080070001040600000e0003e0004000de000f000000027181cb80078080100e04c0007f00200000180000040600100030400000000000000c142,
  0x6000860e261e9e9cf0f91c1e4ec2417c070e0ff86ff809241808109f0001c9039c011e000f84fe1e40e7d3c7f877e7e0c8183bf3800f03c82f90623183205fe0ff02e79810384e0011dcbfb1,
  0x4008000000c300000604000005020006180080212402438100008040001000170027040400000c000002c40083c00000021300405011e000001c402679c01800ffeb,
  0x85008044095dd08c0083857c217e3084cdc1f04c0682111c718f1c7c1cf0e0304add804e7881899ec42f00c30f901eb616620f3b8c7100004c5c006038080880009840080000380423200c,
  0x2a260010860000000801303801030006023258f0bc5000003c04000020007d36b2019700133f17f8000201023c34000600587cc00434ec0000000001004100410e002200006300710000000,
  0x1ff5ddde4df9c23fe0a6642708bbdac0040a9fa6cfa3b4007d830060241921a8c84ec814f308f4eefb57020fefffff407128419317778bc2b383fbc08589400020cdffdfa280985b4ec900000,
  0x514105e08b8c1048401008c006983e6b1ad3b247b7b74d2b16353c53b220b010e09621eebcfa2df500a29a4cb6aac2d5120200a06036f8a235e93d1704d20713e2b9717c462539e0c80a18a1,
  0x826000002158c00000b5c53400121615504112946100c0e760c120ae28017262021609ea29d0408a884c004811801ab1fb62480c89c0054256f184a62106cd09744b10b5e2235aaa675417,
  0x1ef109e7fb816a62c23dd083a8046c0000000180101382000008000000142080d8020007401840a22412011ffbdfc6fa149489cf782612d7fff33abf89fc1a1a05f2ffdfbb799d60733fc0310,
  0x1bffffbffff63edf79f6feffffb6fc985fb3ef0bbffdfb2dcedfa030949df52ed1d5ee6bf7fdf3fdfff7ffffb5fffddfff5f7fd3ffffefff7f1efdee0698eac7e37d7beebe950c63defbbefce,
  0x2020033060000175bc342f80000008a804040000ce1f3823d020e414c5e53fe0116a93d770f7bfc009c70100000b68e029e7df199717c004804673034bfbffe008028542dff8cb5155ffff])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check000100 : PLift (compress [0,0,full,0,0,0] = word000100) := ⟨by decide +kernel⟩
def block000100 : Pack := enlarge [0,0,full,0,0,0] word000100
lemma ok000100 : Valid full 0 [0,0,full,0,0,0] block000100 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) check000100

def word000101 : Pack := (1330,[0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3ffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3c0000000000000003fffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe0000000000000000000003ffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x23fffffffffc000003ffffff8000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000181ffffffffffffffe0000003fffffff8000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000,
  0x3f800000003fc0003ff80007ff0000007ffffffffffffffffffffffffff000000000000000000000000000000000000000000000000001ffffffffff8000000000000001f9fffffff80000001fffc003ffff8007fffffffffff8003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000003fffffffffffffffffffff00000000,
  0x7800000000000000000000008000007e0000000000000000000000000fffffffffff000000000000000000000000000000000000000000000000007fff80000000000001000000000000001000300000004000000000000004003fffffff0000000000000000000000000000000000000000000000000000000000000000003fffffffffffffe00000000000000000000000000000003f80000000000000000000ff000000,
  0x7ffc0003e3ffc0007f000007ffe0001fffffffff0000000000000000fff00000000fffffffffffffffffe0000000000000000000001fc000000007f807fffffff800000ffe00007ffff800e000fffe0003f07fe0000000003f820000000ffffffffffffffffff8000000000000000000000000000000000000000000000003fffc0000000001ffffffffffffffffffe000000000000307ffffffffff800000000fcffffff,
  0x3e0000300000000f800000018000000000000fffff80000000000000fffc0000ffffffffc000000001fffffff80000000000000103c000000000407fe000007ffc00001f8007e0004001000e001f8000c001fe0000000007c0000000ffe0000000000000007fffffffff8000000000000000000000000000000000000000003fc00000001ffffe00000000000001fffffffffffc00700000000007ffffff8003fffffe,
  0x2100000e00000000000000000041f80000000f00007ffc0000000e00c003f800ff0000003ffc000001ffe00007fe000000000000003f80000070387c1f00007000440010600418003800c001c0007030200181ff800003061f800000e01fffff80000000007fe00000007ffffffffffffffe00000000000000000000003c003e3ff000001f8001ffffc000000001fffffc000003c80ff000000007e0000078c0ffc000,
  0x3b067e03dfe393df3b807eff700ffe1ffa1c7e000000cf8007803fff0000ff8bfc3f780f8ffe0003fe3fc0001fe1fc007f9ffffffc00001e3bc7fe0007f777bdfffc06fffe7fc1fdf07ffff77ddbf3fffffff7ffff9fdffffff07fff87ffe00df1ff0007ffffc0000781ffff0007fffffff00000001ffffffffffffc0000000003fff3fffefffff1c7ffdfffc3ffffff001ffffc3ffffc3ffeffffffff807dffff87fffffffff,
  0x2e0010100180810007040800e060180000041ff8000287804603c00fc001062022000084801f80301203e0010110380001c000003f00000200601f000004c430e03c08001082081c8006000000208002180008060463004000c080040001e000e00e00780003f0000718000fc040000000fe000001ffe0000000003ffffe000003808100080000834003c0003f00000f01c00023c0000000180fc00007f01c00070420c03000,
  0x800c0400002008200001818047010021007e00004700183200c3f80c018100460000000000001821f8080182700013fff8020ff0098625c00ff08802008902387c000410002400180040200000100008401e610803e00b2600360011e001801e007f8030ffc000780083e3ff0000081ffc001001fffe000003e0001fff80040402007e000403000380300f00008f02000003e00202e07083fe007cc03fc04c21c200e01,
  0x1140c0aa14100cd40000000000000001c000f871c00c34c0000fffb3800000438025800701f70000061de7000063ce000fc007c3cf8f8d3800398e088c683a0df3f86200033c4003394608703002f3000008fd000000020000051121000d8b8e7891e0400008e020680600431000ff000e1e03c00001f001c000031f001fc003278f8bc0c1c00520c010702b08f800ecdff000231e03304048020100623000384211abe09f1,
  0x4ccb03c01c26422e64f1140e9f871fcc6a390844d3c1202b067818002468a7430d0c26030800ffcc0d00014e41e112fe0623f0430206f73d5b1256ff66eb9e062c3e511a0800224108401820903040a086080001138e7c01f07c06e08c00250404049dc784024981c0461c0209b8080f00191c3be0c018f803e000280c0103c7c004000303038020e30224c02c4078000a00801d201e1c31536c3c0ffc3a20007b9b931d010e,
  0x830700000001400000700000002a0000802023201812a0440602f750000000837f4007000e02084139b8388f8cd5c4120c32bee58c2040304518000101001a838d3200000020780046c220000008000c000000000011002000004a0000000040402003c001602010438120860608f004022311b807071b1ff811c3e1e23400000000041a60480800022000ac470ca618e010111188c00000000000000000000000000889,
  0x3fbba74c1539fefffdb68d34de7e4fb2b8400c4380af00081d5a6918282b4100006e01100000001219730a00464410303fe898e7a5384ca643fe3ff90d53f801f46587887ff00a05c800b3d3bfcfff1ec4042622c8801fbc08fcd9d00038000000262001206382001100100400441c1e7c05e9a1f9e7800f094d807c1ab9e900bc906001b1a115fa0008080d0580320f11006502b080047d088c6180801140000007de0000000,
  0x152b8448a39d4e0b89058b288549286011d2032023c3944159938256d18f05114bc599d2240904089401a50660268ad3832cc6b0d59db7e40858b2a4780181041004132d20b20e0102008109d28dfd844e181c3d85a0042086e5c79a0827e8330000113406134b4da85a01a70ef0121142f02d596ee27e404eaff87055e5ffdffa033c44090d5fee212701113c20a94e77e002f0c9d9dfe13a0250397e288f3f372de05010444,
  0x600400000000022020000c4021420108184000000100040000000020124820184c80844229c041a100000010800108dc011200c1004200600000840204000080000010a18000043c01c4000152e0090017e251dfc3802c01d7075029110088950e65f3e8140052380a494800c4205684887008a5426748aa5700327400027c069aab820bd6a489c0557fac2cf142c94804b1c017232d75f1838bb88cb930351f6ae,
  0x8000000000001800020000012948c01180000100000000800000000041000000000000100024000000000000040040008000000080000010208ca128930020b80180800d76df50a2c621c308674ab55c0071b02fec0191e60b83a81f20cd0a41408064200b890055182db05c56020042b2b523c03614d24529956bc61a8c48b846e94036f065179502d40029c21807b1302112e246e261ce8491a2e4d1c54e6e24646c22f353,
  0x3c541b2704eab9647edb80dd7ff253197e28b40484052120e2acd48b1cfd12cc14019270c224225429824a3898bb4c38e6f0357a0452e1f0fcff9dffda77fc6a445947bfebe080fa14162af38f5e5f6b80a93404000ca0ec2d7cc87cd852b05010836a198ac19608122b00291425058385b282845fc4aa82ba70adeca35ba1f4ecd86104cd3464da805ac802c192049100080db6dcf37cc89c952ccaab953f557bf2de30aa17a,
  0x40904a040011080076038001b6e7e80400081040029600000021400220b28c002c8001921929064cf4ef6000250781174a1d7af7bf6800004000308800143bbef846400040005b89400c40a030a1720041d3a3634003f313378407096fa0e200802001044922ec84aedae9988220105004080030161104061b974406624d190198b8124a8a345c01f7f47e7f5bf7ffe4b05d062ecb366300941716ee80cbdd9821cc45eb5])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check000101 : PLift (compress [full,0,full,0,0,0] = word000101) := ⟨by decide +kernel⟩
def block000101 : Pack := enlarge [full,0,full,0,0,0] word000101
lemma ok000101 : Valid full 0 [full,0,full,0,0,0] block000101 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) check000101

def block00010 : Pack := merge block000100 block000101
lemma ok00010 : Valid full 1 [0,full,0,0,0] block00010 := link ok000100 ok000101

def word000110 : Pack := (2278,[0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3ffc0000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffc00000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3ffe0000000000000000000003fffff800000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffc000000003ffffffffff00000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000,
  0x2003c01fffe000000000000000002000007fffffff0000000000000000000000000000000000000000000000000fffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fc003f0003fffe00003ffffe00000fffffffffffffffffffffffffff80000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffe00000000000000000000000000000,
  0x1fe00000000000000010000000000000fffe000000000000000000000000000000000000000000000fe00000000000000000003ffffffffffe0000000000000000000000000000000000000000000000000000001fff80000000000000000000000000000000001ffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000c00000018000000000000008000000000000000000000000007ff80000000000000000000000000000001fff80000000000000000000000000000000000000000007fffffffffffff0000000000000000000000000000000000000000000003ffe000000000000000000000000000000001fffffc00000000000000000000000,
  0x381c00001ffffffc000000000ffc007fe000000001fffffffffffffffffffe000000000000000000000000001ffff0000000000000003ff000000001fffffffffffffffffffffff000000000000000000000000000000000007fffffffe00000000000000000000000001ffff8000000000003ffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000203e03f0007fc03fc001ff8007fc0000000000000000000000000007fffffffffffffffffffc000000000000007ffffffffff800000000000000000000000000000007ffe0000000000ffffffffffffffffffffffffff80000000000000000000001ffffffffffffffffc0000000000000001fffc03ffffffffffffffffffff000,
  0x1e00078000001fff0003fffe00000003f8001ffc000001fffff000000000000001fffffffc00000000000000000000000fffffffffc00000000fffc00001ffffffffffffc0000000000fffffffffffffe0000000000000000000007fff00001fffffffffffc0000000000000100007ffe000000003fffffffffffc000000000000000000000000007ffffffffffffffffffffffffffe0000000003f00001f00000603f003c0180600003ffffff8000000000000000000007ffffff80000000000003fffffffffe00007fff80000007fffffffffc0000000000000000000004001fff8000000fffffff00000000000000000007fffffffffffffffc000001fffff000000000003ffffffffffff8001c003fbffffffffffffffffe000fff,
  0x1c0006200181c00c003c001c0001c000600000200fe0100000fffff0000000001ffc00003ffffffc0000000000000000fe0000000200000380f803f8001fff0000000003ffc0000000fffc0000000001fffffff00000000000000400000001c00000000003f000000000000000007001ff0000003ff8000000003fffffffe0000000000000000007ffffff800000000000000000001fffc0003020c38f9efcf805e3efe2201601e0603fe00007ffff80000000000007e07f000007ffffe00000003fff00000011ffc7fc07ff00007fffffc0003ffffffffff000000000007fc1ffc7ffffc0ffffc00ffffffffffe000000007ffffffffc0000003fc3fe1fff00ffffffc00003fffffffe00007fe1ff03e7fffffffffc0000001ff8ff8,
  0x10202641f006038038003c003e00020200001003f0c100fe000fe000ff0000000100300003f800003ff8000000081e00081e0000003fffc0260860307001e00ffe0000003003e000000f803ffe0000001fc00000ffffe000001f802000fc001bfffc00000038ffffff8000000f0004c0180ff00003c07f80000003fe000001ffffff0000000000007f000007ffffffff800000000001f803fe00e1c380851a2841b9b1e11101fe7981c201f800700007fffe0000000071e78fff807ffc01ffffe003f00fffc001f0004030400e0007f80003c003ff80000000ffffe0000007fbdf03fff803cfc003e0fffffe00001fffe00007ffffc0003ffc0003e3f011800f0ff00003f0003ffc00001ff004019fcfbdfffffc00003fff8001f86f86,
  0x81a11100e000070a78223c001c0010184700f0000208081f0001c0000ffe00000c00fe00307c0003c07f800000611fc0401ff80001800300100502800011e0c01fff8002c031ffc0008603001ffc00018380000e0001e000010601f00830003c003fe000020f800007c000000c00030040c0fc00020707ffc000201e00001e00000ffff0000000040f00007f80000007fffc0000000040381e01920142001103000001080c0014000318107f80f00070001fffc000009104f807c600001e0001f00080e0038000002300e2001f80607e0023c02007ff80000c0001fc000000400c00004000e3c0398fc0001e00018001f0004000020003003f0000000087808e00e00020f800003e000100f03800000403e0003c00020007f80064040,
  0x21318808091180081c701a20383800e241cf88e18c1078718f8803e0e0e01fff81300e1fc0c43c003b0707ff800508030301807f0027f02c01e60f176fe0800381c007c003c0de03fe04100f81f03ff00727ff001ff001fff80c1c20f0c0fe103e0301ffc01787fc007bfff81e3fc78f13cfe83fc21c4e7e03fe01c11ff8019ffc00fc00ffffe000388ff00707ffe0007f003ffffc0107e27d9c9402431200064125e0887d3e9db16dac60c78780fe06ff81fc03fffe44f83c7e7b9803e19fff18fe0609f827fcce038029980d87e1c41801b3e1f07007f8003fe01e3fff0203b8227f03e3b003805f0300011f8007fc1cff83ff801e000f038f839b8c0600061801ff01ee7ffc001fc00f8cc07c703f712180023ff83ff0707fc57e31,
  0x80000000000000000181e0060000000000000000080070040000000000040408000000b000000000000000040200000000000000003082c400000000000008018081000040000000000c0000000c1e0300400000003f80400300000000200200180018000000030180780180380000080001000060c0c0087801e0040002000000082004000000000000000080040000000000000000000040080008000000200000008004163000210100014e100000007c000000805000240000004010a010800000400381c002000c0006001000000000002000000008000160018e063004001e02c83ee7000000000048c0100018070230000000e42a401402c4010400338043c0e4f7c001001,
  0x48800a1048d40040240011004242090210c44d9c20c46084e66021cd0c601c0582e0800382203f80344c0c03f01c5c28080303c78000f149c91bcce9fd01100301c073c1b2001f3f980d6003c0f3f0c0097c0700007c1fe03825b58ce40b1e6218221102e024603c0430403dd0f320ecb21c41c3a230871c381e10817077047e040e380ff000fffa1630bc04478010038e01fc003fc401d205800910000000004000900083000888a101ca643cc01c17001c201fc01a2800230008781080fc000d801c006003a3de10600b4000700231b8045e0070e07c3000003011f802180001800c3100122000400ff801c7e00038018100020011800000108402f8067c2400980f0014e10c31e3f910138400b002008300027039b80000220a00c,
  0x454ce080c00000000c000d3017e35d7000000004000000000000000c0181b8140d219e301923e7047227bc3cf0023bf0100c2246170e8a0010020000080000000000a30090910b87640d827308b88f86c73cecd78fd9f1c76000000030218001401c0e0d8831c3b020e783a008200c0080002224000100004118008e80e816137c8278f0ff1ff81808e230226418f0301e1c3fe3f231981a340008c208c4000200400003ee5025d0000000002061200e402101c3000000000000006080003000048105860431e3100000438820d0100070001084498022fc841ac19c78b860000060001a00006000c0f06093619de350d778f05c3c9f0a720d4417400000000204400810090020002040205232e00000404e00188204094860001833,
  0x3ffef37fff7ffb67f7fff5dfffffdc288eb3731779ffbf063055db9bbabd51676ec3d0410fffffd7ffeebea3e3fa2024404c0b00bd1cc961c04000b95c3600802813001aee08fcc670588350280e64037978fae3e74737ffbafba3862938294990f8980819fe7ff33fe6c47c60c4b830bf3fdfc1dc000001002096e9c1c6d7e99343734768e0e807c7f68f0ee118148f8091da201f0fffffffeffffffdf7bdffffdf9fc580002fdbba5c0218386ec1bfec7fe1fd23fffff80000847f515fde2eff9dc03c45d807e01001124000008c18820a610e7327c78103e617305347581204949ec705710058003a0e7102586bdaaf888c0e3a3154f14c50bfffffff1e29a60ce08c1080cac3d83879700fefa7d29ac60e008000420980813fe5ce,
  0x20000066322e002412984bb873fd8be1faaf02c2b0a254001b1015200101c147e9080188c009a1482889c535be9e70072ba42d1a7caa417f6fd0bc4e33e496a0508c412d12f6b0444f232490185407be048275f2cf4ef0df7e916842f24040d1c7522d5f3c3093a4f149b7f72a279e36e733fdbbd52a448b338cc0c41b434296a320b260cdc97e70117dcb09197876f4449a39f9bea7b5cff7e40170c42288d6ed71547dc108a9abb5c181004021890807900e210f9028c00010394093e1908c7f404a02197c6a8ddadb7826256b92077cddf9c4281347ff0319fe8a867fd0b721f90b2c8f891112701091c02156313e3aefa090309f792fd6afe2ecb7e159591801c6518f5ce98d79f2cfdf9cfa689878521c00465814f8418b1074e,
  0x80000000004048408720013380008002000000000000000000000000688fb43000452a4009d85bbfc08090a520208910800030000080438aec24d01406b08584fc20bd0ff04000006102648084109e8000ac8961405910840215e440222291860000000c4802628000022a41301715702f9a26eeb7280224483e00042b15dd5f9a5f1e804004e008404448236d211c5094003400980000020040029000020002ec0004700154257319376801249b99fec58000000000000000000000022bf3137b3c05ab92c03dd12d7a8641249478000c2a50cf01400fd69cb00003680128bc243b8c1604805a68ffc0206277788000822a4020316c0002c44150516212d8452a801ea566c08b711040000000b139065bc0f43bd65a9031,
  0x2177b81e5b70b6dbfdb50a26ebca84008855aa2015b3fa252918b4e70f09eabaa7125461c695f48be431312ec0b418000041010201603140410201000002000002000a400046040020100180821090925520810160b002423824a4a3119fce300a0c542b4175ac2cea9f79dd2050cdd1b0d822a3c4008000385e17b7787b8f644c971c378637e4d19408721c300720b6861654736e4bafe3d7e7be6effffffffffffeefa668b454774abe349aeb1fe780bd63f7e8fb6dd7b790cde083ef76495bb2e7e7a79facfc20e8048097599784888be20df29f0791d3fcbe1fe63bf48448de6c97deff0446cfba4458f6d8ee89cef2dcc4494f601d77896b7ffd07e80303ff77f7effb7e13429d5e29ecfbff077dfe009b4d1fd4071b7affffaff,
  0x1e8c4781b4ef6dbd0a56fff7dfe940000000055ef345d68a54626c2d732660478a05612a656a087dd1fa68e4f6726044080694044ac04281080074000084001100a0210c00100028810128204cc20540681a4b1a026a34229cd7efc9524f1a62e79dcf66fec9d28df5b115b5e9458855e4c4915c7c88008404857052a2214a0290dd40d93365aabceab131fb5c0afb3d9debc1cab47fdcefafed6ffdc1041271bfa2bfc0000022000002affad9d70cdd50be56d4382bbf52e3aa9442944c60cfea19bfd69ee8ab70644000040480000124500a241c029086aa00248425f250900001040004000006001022224122000400000023614081e19c18d958b5bbaaeb605aa9b22300556d62cbb777befba952afc8046c4090d2a222830fefee,
  0x8800000050c3444000000004000810828000000542a609900032c7d80000000815431d0d10000910000000000110cec2200000355a0224ca415861400102501aa004d79630cbbda201042519194a144fa00000000142800000000000000054138c2a8ac7bb5000000068ee8855779b5d4aec04001800902dacacaa010b716b000001490aa1ebd3cbb6eee5edb400000010000000080400000840000156102645e4000000000202378a0c2e455e002594d729a1eea2a37365605001e805500000000002ba7a00000000000080904828555ee873c809aa2de000221c73d2ccb1e94b1084b481b46d1553b1108fce6e0c87e700a54000000000b00707eedf000000000000000440ad4013d2dfeb2e2d16dd7cc01191])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check000110 : PLift (compress [0,full,full,0,0,0] = word000110) := ⟨by decide +kernel⟩
def block000110 : Pack := enlarge [0,full,full,0,0,0] word000110
lemma ok000110 : Valid full 0 [0,full,full,0,0,0] block000110 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) check000110

def word000111 : Pack := (506,[0x3ffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3ffff00000000000000000000000000000000003ffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000fffffffe000000000000000000000000003fc0000000000001fffffffffffff00000000000000000000000000000000000000000000000000000000000,
  0x1ff80fc000001ffffffffffffffe00000000000203fffffff000001ffc0000000000fffffffffffffffffffffffffffffffffffffffff000000000000000000,
  0x1804003000001fffc00000000001ff0000000001f3fffc000ffe001003ffff000000fffffffffffffffffe00000000000000000000000ffffffffffffe00000,
  0x402000c000010003fc00000000000c000000000000003800001e000000000c00000ff8000000000000001fffff000000000000000000f000000000001ff800,
  0x3e1ee03ffc00c003e3fe0000001c0bfffff00000380007fce001fef83f8003ffffe007ffe000000000001f8000fffffffffffe0000000fffffe000001ff7fe,
  0x100002003c001f81e00000020300000f8000000000000001e08000700200000007f01ffff0000000007e00fc0000000001ffe0000e00001fff80000fe0,
  0x211000000000000303f9dfffe00188ffe00c7f00a400200210111067c00e01ff001806001f000ffc000010600003fe00000001e01fc001e0001f00781c0411,
  0x104003bc01c0e3e090001c001f01f2e01f037030c38017c3881ffedfb0090fe0ff17010010e00e03f0001f5dfcf381ffc00001df1c3e891e0000e0471febcf,
  0x1088c8003000092104044020000e045901000000800700020040000100c400010c0c4e1ce089f01c30fe00c81008061803fc0001002016601e0101c2000002c,
  0xc3310990202601c018d0200e0880800440080018c200080c2b2081083012980980588838ce1c0390c20b1878383fc00c813010911e0e9b1cc39002,
  0xc00000000161e02001f82000000000000000000000001000008a00000000004028000000000000600040020200080091800004040001010,
  0x2863a4860b9ad5842e852303e012b6051c46c0c82040780047f0885020270ca86b021580704060330319b002a3268f80703be1902584c104591c100b0a30c3a,
  0x4010c0000fc04080201abb1ed80000902c9ea40020c461100c001014000c000040000004200c02d0c44c000aa000704a061842e67fb00a24da00088400205,
  0x3fbffb7df7ffe026504085f6987e5fcf4b510ffffd5f3b9ef3ffe5623d48f7cdfeff00000412167822102a0011502c0e2561033919fffe4224168927b30601f,
  0x241e674d02612253c1c35045f4a5e802689b695c3194219262b241680419134050ea000302a14f8d01377201e01051440d1497e2bb0ef080808256312a051d0,
  0x1080000080000010a000460000500607000000025400011a001000074e000000974ada002104002a140662b0c289b4faffe0060005240b3c00580e00fa0,
  0x1020ad402000000804080a0000d0a6050437dea98ec99c0f7687cbf8e313b535eaa5055e9300d484cfa8155d40334a854c6d18f17f7a26e3eff4d5ef14d,
  0x125084600000000800200001001000d3fc000000040044aa00000021e4001400000000000040000000000000001000000000000a00410532ca7082803,
  0x800000200010201200022300800000020000000a000000002000000002a0000000f4bbe500cc300008008208446000005da6800007e586e0])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check000111 : PLift (compress [full,full,full,0,0,0] = word000111) := ⟨by decide +kernel⟩
def block000111 : Pack := enlarge [full,full,full,0,0,0] word000111
lemma ok000111 : Valid full 0 [full,full,full,0,0,0] block000111 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) check000111

def block00011 : Pack := merge block000110 block000111
lemma ok00011 : Valid full 1 [full,full,0,0,0] block00011 := link ok000110 ok000111

def block0001 : Pack := merge block00010 block00011
lemma ok0001 : Valid full 2 [full,0,0,0] block0001 := link ok00010 ok00011

def block000 : Pack := merge block0000 block0001
lemma ok000 : Valid full 3 [0,0,0] block000 := link ok0000 ok0001

def word001000 : Pack := (405,[0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000,
  0x1fffffffc000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000,
  0x1fe000003ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000007fffe00000000000,
  0x1fc0003fffe00000000000000000000fffffffffffffffffffffffffffffffff8000000000000000000070001fffffffe000,
  0x100038003f801ffff0000000000000000ffffff0000000000000000000000000007ffc00000000000000007fc01fffc0001f00,
  0x100400000000000f800000000000000e00000ffffff0000000000000000000000003fff800000000000000000000200000c0,
  0xc08038000781800007fffff8000000001e0000fe0000ffffffffffffc0000000070000007fffffffe0000003e1e001ff0103f,
  0x387f3ff80070700007ff8007fffc000001ffe001fc00ffffffffe0003fffffe000fe3f007ff000001fffe8e21f1fe380feffe,
  0x6004000000000006004007c0020000110010800300ffe0000010003fc00018040000c0400e00001f000c999fdf1b7efdcf9,
  0xe450238387496fc0e7fc7f063e03ffc089e008f1e2e0e01ffc000ffc303fe01702c1a0b03c0dffc018c01bdffe9093f1fbbff,
  0x400010000002000001000020001000081000001003000002083818000020100842000030043e00000000000000000,
  0x434880e3c1101a0e000e1f83e0418004701d8180c00f80f0384040004c5984cef2183e00fc0a182340070440880624,
  0x1bbffe7e00a008000083c097c0d2003fcff7846fdd9e1e1b03ffee83c7341786f2fdff5fdbe19e3ff63ffa23f97eefcfe6fff,
  0x1000000412854860308401809200d07012008420002118180c0c6004020030440080602008010010c214060000000000000000,
  0x88002400220000000004001000c4d80004110000000000000108210400022fb8000000100018c3081190000000000000000,
  0x1ff7fdddfffdffffffc3c77ffef3ffffffe027f96bbff45e23a21f55f78fee9f97f43c1ffd47fffffffce7f5dff413f7f5f193,
  0x3321412100181f380300218889c3295ce83ac040dac10482015c018c300d743e210491687005022924f602b710c300564008,
  0x124800320fa3e858ccde33adc140908c223fdff280667eb51b59222b09febffffd8bf3e212add2491affdd5eec4bffca2bff5e,
  0x9001c0880001516a321c85606f70a14810000000000000200000110c008000000700c0d4042a6b68400004982ee35c3f11401,
  0x1fe47effdc95672ff7a481923fbf65f2730497f90602f26a7cf0a90e47acbaaf83d6ff7ffe9fe87d47ffabdd41a8989d01bff7,
  0x4f8cfbfc07ae2815f987eff817efffff4026837bfc5300045c6c7fffc1557dbff9ffbf2bbff7ffffe1b7fb67e626e6ffeebef])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check001000 : PLift (compress [0,0,0,full,0,0] = word001000) := ⟨by decide +kernel⟩
def block001000 : Pack := enlarge [0,0,0,full,0,0] word001000
lemma ok001000 : Valid full 0 [0,0,0,full,0,0] block001000 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) check001000

def word001001 : Pack := (1074,[0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fc0000000000000003fffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ff800000000000000007ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fffffffffe000003fffff80000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000003c07fffffffffc0000007fffff8000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000,
  0x203ff80000001f80003f80007fff0000000000003fffffffffffffffffff0000000000000000000000000000000000000001ffffffffff0000000000000000000003fc7fffff00003ffff807fffe07ffffffffff00000000fffffffffffffffffffffffffffffffffffffe000000000000000000000000000001ffffffffffffffffe00000000,
  0x60000001060000040000000fe00000000003fff8000000000000000fffffffffffff000000000000000000000000001c000000000fffff80000000000000000004000008000000004000001040000000000f0000000ffff0000000000000000000000000000000001ffffffff8000000000000000000001fe000000000000001ff000000,
  0x1e0001ffe0000c5f00003fc0700001ffff00000000007ffffffc00000000ffff800000000fffffffffffffffc000000000013fffc00000e00007ffffffffffff800003be00007f803c0007ff0000c3c0000000000fffff008000ffffffffffff8000000000000000000001ffc000007ffffffffffffe0000000101ffffffffc000001e0ffffff,
  0x1f0002008000003c0f0001f000ff0000000000000003ffc0000000007fff80000ffffffc000000003ff0000000003f802000009c0007fe00000000007ff80001c000787002000000f800c03f800000000fc000fc4000ffc0000000007ff0000000000000000001003f00007fc00000000001fffffc0001f80000003fff8001cffff00,
  0x18000e000100020000000c0000c00e0c00030007c000000003c0000f000780070000ff00003fe0000003c0ff8000000200018000002000781ff80000000780020003c00040f8180030407e020387f000000083800c0ff00e03fff8000007c0ffffff0000000000000e020ff80783ffff8000001fe000381c187ff8000380070192fc00f0,
  0x183e0770189c006f781078384cb0c1fb00d8ffe00e0043f80003e023f8008fe067f00ff80c0ff00381ffc00023cf87ffe000987007f000d3ff0679f07ffe000077e7c3392380ffef21f807f7e619dff67efffc00ffbff8fff8f0903e007ff800620ffc000ffffff8000001de3ef07e673f8007ffff01e1ffc37ff9e7f87fe03fe06f1fffbfcff,
  0x1800c00000108000c0400200820008000001c01000007000318020600000000084004020c0e0061c03c00120000001c00440c040c000980c064006001f000000000008078000010000080101c0201008003c00040040000000c2180600780410002000f000007fe000000000800078070078000c001002000000404601c000000c00020308,
  0x2000044000200000610006004201208f00004fe000401c1e0001000060f0300000102003c23e0000007e01b00024383030000402003081c000ff000100004000000000044000200000000c060023e8000002024ce0200601e067e200e018000e0000401f8000110804100200c007000b0008000602410021c13801800000000000,
  0x1e0000b9e430a10e7cb27e78034b803fe1f1c1f84cc23c2c180d3322010681e160ff002e38008e07c0013181c2c7e181be0813000cae01d20f5868fd201efcc7c1c1af7c27ffb7fff67fef89d83f005b1100338cf7706fb04af7fc1dc7d07ff91f183ff08fe0007c1c7f13fffce799ff84be76ff0ff9dfe3efe267a07531fe7dffcf7fe7ffef,
  0x60060026121f504021000101b4107841123920162331c31b8780c883dc01709898000c50063c51c00038ce701820016021d26eb738a1fa040a94004018108038a080400500400000032006040000408098c000524808100100000103301e0600a0061608019f00031260e10002030401402100f0800024110108001809282402713200800004,
  0x100100004408080b300100300000000000023808000000004040200000800800000083ac00000c011004214a921658d8082000020000040300012003b008e02030c00000000000080000000000010000000000000004002000000000000000011c1105800050f0200858000000409104a010000c0290030084c0000000000040000000000000,
  0x3ffffff5e3ffffffffefc98ef6fffe4e8ff6ffffd50ea20823e4203fe73f4065800076b5b01222194ae37c8bc01ff97ff67fd9bedfffff6ffff881ffe2fff53fe8e7ffea3ff207fedffffff805fe3fe27fffffe7f02efff7031001090ac090110008eeb4ffd9f8ff3f387e888879fe80057f9fde2f06d349c7bbff4767e27c2000fffcb4200ff,
  0x904c40401a400004e2814480254c004800094940a991225310014518b4041400452560f94100248e10805e44d01a0b015901081071fe040c18006200f0408b049010c0094300104a0fe0080900a102045bc1b312052715000d4b801c1351dd80b0082240b684e088576d24c51364a44100e009a45c18acbe8e061a010b8fc2368fa6d05e286,
  0x90001100400270880000111000321158100208000008008ca02c092ef024b5120800010080090028800013f79d0c56dfe00057e2599220b020810044e10a4d7da0c01c80dc28924919119f8450cdda18338dd77d3d38e422100446108282bfff75ddff4677f9bffff9e1bc3078718c5a05c241aff2ef7fdf41a285080e15fffdbe34159b11,
  0x304000000000008219000000600a00002200406000000000000000000003000000000000008010000000000000000000c02040008c14550287422c410c3c027080612314048020404008680402b20b804676b42a000c3800ad5a202200a20500040c10092b0042700408c044001082a202142a904702e40e00035084be6d489188201c0395440,
  0x2cc4b0a0a1b47391bb54c8108fcb46dc017bdc877301c81800399d504b5e9120acd0125934148e2900465928c2f6802224d676c7e9feeebddafdf411c12b315d3feca10010201504032b5a50026c003a0a2d6c452088881d1b00801e0380b8000420a405b602a9c966027ac0246004098080000031006211c500c981f8a4603b65fe69bfabd7b,
  0x3020a1e0e09ac6844c136eb0010b833fe0c27fec85604450404608c04012882023b898e40207146b53da7f7c0002ff0ffae88100001235035181baebfd6ffff81345c8a279f88b3fcd4bdab200378459000dfdad9737f6b00f714c084044a868a5202025108173cdaf9b6235b8f9bc03afff9f3dffe1d027bfe3e78091db7ccdb05c270c6fbf])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check001001 : PLift (compress [full,0,0,full,0,0] = word001001) := ⟨by decide +kernel⟩
def block001001 : Pack := enlarge [full,0,0,full,0,0] word001001
lemma ok001001 : Valid full 0 [full,0,0,full,0,0] block001001 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) check001001

def block00100 : Pack := merge block001000 block001001
lemma ok00100 : Valid full 1 [0,0,full,0,0] block00100 := link ok001000 ok001001

def word001010 : Pack := (1371,[0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffff80000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff8001fffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000,
  0x600007ffe0000000000007fffffffffe0000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000008007c01fffff00000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffff800000000000000000000,
  0x180006001fe00000000007f800000001ffffffffffe00000000000000000000000000000000000000000000001fffffffff0000000000000000000000000000000000000000001ffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000f806381fe000fffffffffffffffffffe000000000000000000000000000000007ffffffffff000000000000000007ffffffffff8000000000,
  0x180001f000000000007c000000000000000001fffe0000000000000000000000000000000000000000001f00000000ffffffffff000000000000000000000000000000001fc00000000000000001ffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000c0000000000000000001ffffc00000000000000000000000000000000000000fffc0000000000000700000000007fe0000000,
  0x7f000401810fff8000000003ffc0001ffc000000010001ffffffffffffffffe000000000000000000000000000ff800000ffe0000000fffffffffffffffff000000000000000003ffffff00000000001ffffe0000000000000fffffffffffffffffffffffffffffffc00000000000000000000705071c1fc03fc0000000000000000180003fffffffffffffffff00000000007fc00000000e003ffffffff800000ffffff80007e1ffffff0,
  0xfe03c0000f007ff8000000003ff80003ffc000000001ffffffffe00000001ffffffff8000000000000000000007ff000001ff80000fffffffffe0000000fffffffc0000000003ffe000fffe0000001e0001ff00000000000fffffffffff000000000000000000003ffffffffffffffffe0000e0c0e3183c003ffc0000000000000040003fffe0000000000000fffffffff07e3ff0000001003fff000007ffff8ff00007ffc41dfffff8f,
  0x80522041e0807007c00003803807000300200000c001e00000001f8000001f00000007fffffc00000000001080780e00fc1f87f000ffffc00001ffff000fff00003fffc000003e00000c001f000001fc001fcfffe0000000fffc0000000ffffffff0000000000003fffffff0000000001e08487feff1f3bf83f03ffffe000000001fffc3f801fffffc0000000fffffc000f7fff8fffc00ffffff8ffffc7fff07fefe007ffbffffffe07f,
  0x404000002008604e002040404000001800801ff00020001f000000007f800010fc000007f00003fff000000000c00009808218440c00f0003c0001c000c00e00fe003c003800100001c00b8000f800000200002f001fc00000c003ffc0000fff00000ffff800000003e000000ff8000000110426004909e3406208380001ffc000001fc0200701fe0003ff80000fc0003f00c41300c002008e03c06e00007000808081c040002118001840,
  0x202000000000980180003030000000060060180c00000000ff0000000078000083c00000000002000ff00000082004000001003203800c0003e0003000200180018000000400000181200060008700000100000080003c00003e030030000000c000080007fe0000001e00000807f0000008000000000000001100060001003f000000001000e1810003007000083000388000000400018000002001800008004000003020000007001408,
  0x1100100015c840000461c0c083c0006c1e018070b001c0018c0ff80186007f000733fc0060fe001e0080ffe000418000470008009c07c0200001f000f00180060007003e003e00e00409c041c1044f00100fc1e087c1e33ff00e180f82f000e003f0007800701fffe0201ffc000070ffc0007c3910380860808680725f8008030fff803382e069e00e000fc6fff078e0004f0ba00003c007c01c010107c0386002640400e1e031010c00824,
  0xc10099812065429441202000000000000002006c0a2010030c07c075004081040203801801e0390000f8100000443000e00402c0a4081002218c10080840c00e14c000023de0d80003b807bc004eff003c38026401123e0f00043c780f001c020800e7e00c1f001e1c1c0300f870c03fe0102158e1e080c00008e1184007028fc0700b71dc5fe419f82e07ff0e031f834ff299280820062e9b2281963c3eff8fc39b1add9847dbfbf1fbf,
  0x88000005102103101018602278121901600c1011180040c3c43840c670608081807004e11000f040c40e0130320e009700600300200f0000030007803e01c000b001e000182207844071618208808d0ba580132000b980c1920045e0c003810600041c081cc011021380e0460030301c03000000020102400050a02000804e380c0408020103c5e40020e08100004000000407200000000000400002001040000000014000000008200,
  0x600002576000004000099810061044000000000002009000000000000031001c600a030e0318dc01ccc03b9dfe00280900c0001000040000810048800469301401022bb99bf3d60000000600020004c06080001000b0000400300580200c3000680fe003120613bc19c108721820000c0e136f00080000000000000000000000000002000000000000020000000000182004808080001c05b0000000c038204800000000000408000200104,
  0x7fffffefffffbfbfffffffefd9efbbfff5fedffffffefff800000327fbadff1fd8cdc2fffffffffffffffffffef7d961ff30fb057cfbf008709c26db8b57cfa3a9fd5ff7fffbbffddb777fac1ffff9ffe2e35e1bfffffffdfff047601488bfdfdffd9ffe9dffeff3f6dfc74ac7f7ef23e1efffffffffe0e7fffdd78fff7ffffffd3fffffffc1801fffd7fffedcfff7947ffaff8294ff93f951fed0767fb7d7147dfbdefd3c17fffef30f8fb,
  0x800088c080021246802c200108234f00c818480b9007e0000002c000040cd20000306980042bc63b3f227be06548b41c240e0c921314040a40326440976c0174834400552d2e9d02603408d841313cc2001201040ecc436cc0400b0052e81012c81e10c981e24b9910040104010cc2399a0b0012816080cd20448c147e06f0a9b46a004410000009118838926d00021830769202300b3064538826012980272b8212dc9893648a49c47e2,
  0x400052140043006838989092701c54a84181240004413f0402a2249d280aaaee2220291504928300a27805439d9236dfd6d2825b0b02a282401301aa22b6135ed64bbe4d7d5efc1095c003dbf7e02ff3e956ef541a4829825ab128008317560204215908016188c347cbfafdba095aff9f56ef10891247454259ca7c2299c10876cb5e003d8f17c220af41113fff007bf425c10ceff27ffff301c0d9005369fbf791312377eef86606be71f,
  0x1f7835003ffa4a9801666800008102008a249302032c44cf281918021071011819555cc0d2080c94072692b55a088100290000000048500124080004f0008900000001260080034c6838ad00003ff20f1080006d80978460812200c200202da938b2f751e7d7642eeca020241714870944ebd0ffa77f1d302192eb294187b4670047b122a668a4b1020ad49d095a4ce58cb32d6151dfecfad124450c6dc6dc009074edf7ea2db82404620d1,
  0x827e8210a25b02debb64a080800080400126ca791e40aa2705090128ac895206018140a814336c20d1545acb6000002002140a004210050808401011c605008182010c28841ed26208441362e5b902a644104af417c105037588980480113246417e50022124034a6e0a18f7dce8d94ca3d864a600aa0020000351483b578dd102e844480210000a20490c80000aa412e903d0048013688000220800004020a713c64a1027bd81c2410010,
  0x20100842e00005d0000ff14586748592264000116ce3e1609524696c051202e697e6efb728244169508b08426e0000002358340021dcf1201d62dc600108a72023fcec1826865200000b9a0000b48755a13cfa0028027f8ffff43255bfffcf4081402aaf7ea8b11d6b444010eb3bb37ff7e43d04180500681f2f00020c4aeb3cf3d1fe995bd6fa6c5479636367b715aed14fd2800004c147beeddf3bbac9f9858e80034ef80003e399fffef])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check001010 : PLift (compress [0,full,0,full,0,0] = word001010) := ⟨by decide +kernel⟩
def block001010 : Pack := enlarge [0,full,0,full,0,0] word001010
lemma ok001010 : Valid full 0 [0,full,0,full,0,0] block001010 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) check001010

def word001011 : Pack := (340,[0xffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000,
  0xfffff80000000000000000000000000000001ffffffc00000000000000000000000000000000000000000,
  0xc00007ffffffe000000000000000000000001fc00003ffffffffffc000000000000000000000000000000,
  0x3f00060000001fffffffffffff8000000000003ff003f0000000003ffffffffffffffffffffe000000000,
  0x3cf0050000001ffe00000000007ff80000001e300fc20ffff800003fffffffff000000000001ffffc0000,
  0x208008000001c01f00000000040070000000008000000000700002000000000ffe000000001800000000,
  0xc187007f800003c18fffff00003f80fffffe01e7083dcc0000ffff1ff8000000801fffffff007ff83ffff,
  0x40700000304ff800c000200080000000008020020000f000dc07f80000701f000000f878073f800,
  0x482306fe000000c07003f0000007e0001803e671a09e0000f80bfc7e7f000efdeffff00f7f787be7fc,
  0x6064080000030d230480b080106041f00011800091301c0688703024140e004831fc00c0c4046038783,
  0x200000000102008c070486000042108000000000480138040480002020180140803803008000000042,
  0x1800008000220800100c001087c0080004020e020000044319010070820400600e014016a0400,
  0x418e0018004002000004004b106d40000041d0a40188017f00c030140c00100002000c080c7807863,
  0x8099904004060c12901107030e144012770004000a68460004a026008088e00c2102001e01220005c03a1,
  0x20000a0102160000040884669d00808028316000a000004060000000404000480000800080be020005800,
  0xffffffbffffffa0e70127bbffbe3fffffcffffdf7fddf1ffff0fffc0082f9bb70fe0f3ddfb47bfc0c07ff,
  0x12141185558dc1c840adcc11cfead38a92a8000451402101511419c8b800d12a01a34c13fe00a91953039,
  0x8080040834124308000224874800a000087e6038a69c6407ff2070203db64ff7000212b25be02afc5814,
  0x4440002288e1a0000000000001000b000825db78258238b38801f925442003018e7d08605241d0023060e,
  0x20b810202ac0000000100020943504055ea000000000249000820000000082000010000000008008104,
  0x1036800001060073140018002012c00035a60801014100c2a00000000003e5500c00484011001784a8d8])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check001011 : PLift (compress [full,full,0,full,0,0] = word001011) := ⟨by decide +kernel⟩
def block001011 : Pack := enlarge [full,full,0,full,0,0] word001011
lemma ok001011 : Valid full 0 [full,full,0,full,0,0] block001011 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) check001011

def block00101 : Pack := merge block001010 block001011
lemma ok00101 : Valid full 1 [full,0,full,0,0] block00101 := link ok001010 ok001011

def block0010 : Pack := merge block00100 block00101
lemma ok0010 : Valid full 2 [0,full,0,0] block0010 := link ok00100 ok00101

def word001100 : Pack := (674,[0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000,
  0x3fffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000,
  0x2000000000fffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffe0000000000000000000000000000000000000000,
  0x1800000000fc00000fffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffe000000000000000000000000000000,
  0x37ff800000fbf0000ffffffffe000000000000001ffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000feffc1fffffc0001ffffffffffffffffffffc000000000,
  0xc00780000000c000f80000001ff0000000000001f80000000000000000000000007ffffffffffffff000000000000000000000000000000000000000000000018000038001fe0000000000000000003c00000000,
  0x3c007ffe00383fe007f800001f0ffffffc00000007fffffffe00000000000000007fffe0000000000ffffffffffffffffffff8000000000000000000008080007c0003ff8101ffffffc0000000000023ffffffe0,
  0x3c47e0180463e180007ffe000cfffffc3fffe0187ffffc001fffff0000000000078001ff80000000fffffffffe00000000007fffffffffffffffffe0041003e43c000707e81ff00003fffffffffe03fffffffdf,
  0x200041c04001001000000000008fe00023e00000060000000000000f800000000004000007f000000ffc0000001e0000000007ffffe000000000000180b04020623f020c79e1c0ffe03ffc0000001c1bff00003c,
  0x8027a1393820bf968607e01c1cfc1fe01b1f81f001f0003801f000087ffff000007bf81fc78fffe00f03fffc0019fffffe0007fe001fffffff800001fc2dffbf1938e3fff7ffb8ff1f3fc3fffe0013bff8ffff3f,
  0x121000010410000001041e020000100000004000000f8007000fe00000000e0000000000200000000003f0038001000001800001001f0000007f8000400000000080000000000480802023000100000000800080,
  0x401200a4400c60697083d993d2600c1c0618380df9006000c00f1e067e000dffe06307fc1c6fc01e00e30f027c06fe00017fe600fc00fe0000407ff133012041bd84d9624018070070dc10fc00ff8e6307fe00d3,
  0x1003c4080400049000220000b03c01a20e02000000050000180800041e001001000060022003001889c0001438001c000f01100c310c18000387f0803430039c6c097fbe000370008d20ac3c1ff69f6e4f9fcfb,
  0x10081021023031104ec60074d20102205d0077df1e60c2f84bc4c01c4311800e00f96e590104c0c11745888002070f03f804818c03280207c000440860c0070000020000000404078000000b030c0d00080600200,
  0x80000002005000a9c0000002348081ca1000002232305c300c178aff0c00000200020b08000000e01000003c706f103000889d03e0337864bf000000001ab40b00000000000000000800000000000002,
  0x3ffffdbf77ff9cc3213380076a11001818004d32610c39e726b2051bffbde7a98f38d914207ff2aeff0004490005cec320e06ededa3f8507b1faea01feafefff6003108002fc600e0c7200c0007003fc44010010c,
  0x860100402c0000000110144211a084101720202000219000240032b020c7100c308820001b000e4e2204008234c01000820800c014000e01f08071c004a9e44c2411c818404220017800c0f25bc63400001f049,
  0x100200144844941040a523724848049945a90598bc4a2240208940163e00001d9001f5935d503f56eea00e896600508318166ac4dc09064a0430099a144664540a3359162c49b12ab832e48d5a0f8f40,
  0x27c3a45ee703ce8eb0088000020000000000080041800006f4630091b9663ff4dbbc05869493a826a222220e8185f9b42dd95e8380c651d13f2c690e1f1be8d463d0f68049f3e08dfffc1740d420d1fc813056924,
  0x387cdae1bfd87d7afbfa82aabc40084accfbf5f7eaa7482ddcd95fef5cdf7a7fffd9579e3eed17fdff08c8235dda340e5b79faf57ffef873eabf7fdf7ffdf77fe2a3f68301eeec82dc236efd5ffebffdead5e5fbf,
  0x8800a800003c5000040001e6050003c012efe681060011083a4c08020942344a22ea4f804d5349105110f87a337dffbfb7a024423228d65d18bba5f05028981c0978ff019b70339cfd372de5780313fa2b6f7])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check001100 : PLift (compress [0,0,full,full,0,0] = word001100) := ⟨by decide +kernel⟩
def block001100 : Pack := enlarge [0,0,full,full,0,0] word001100
lemma ok001100 : Valid full 0 [0,0,full,full,0,0] block001100 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) check001100

def word001101 : Pack := (209,[0x1fffffffffffffffffffffffffffe000000000000000000000000,
  0x1fff0000000000000000000000001ffe000000000000000000000,
  0xf800000000000000000000000001800000000000000000000,
  0x1800c7ffff0000000000000000001c007fffffe00000000000000,
  0x1400e7f800fffffe00000000000013e1fffffe1ffffffffffc000,
  0x400000001ff800000000000000000001c0000000003c00,
  0xff01e0300f80001807ffff000000e1f780001e3fffff800033fe,
  0x100c007c000607f800ffffc001004000100000007fc00ff9,
  0x20800c7a00420001870600fe000000887800103c000040300305,
  0x984992018c31801664e580f1c03ff97f37fe0fb3ff807e3fbeff,
  0x2010002087000101060002000000004018002007020000080,
  0x8161840e0800095c001f80000483c14949804e01880000,
  0x73052047d3dcf1e18987f003f40850048011408406941800e05,
  0x15000098ac24228c10306038d80701042b03c42e53001906c4140,
  0x200004100000a0404010011028000000000000000008000000,
  0x1ffffa4738883f5e1f806204a0cbf7ef82a38a404c814803ff007,
  0xc5444e4310011c0080108008a56062249a6b000261a1557e062,
  0x10000262082244000180580446ed07da18e404d78,
  0x2081000000001220a0208012418c02b00512810a03162293309a,
  0x2f2ab1b02eeef65d9da25ffe5fe46c9164261378984f8eedb91,
  0x1000000f410001a0001df003203a90000890ac016eb0701842e])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check001101 : PLift (compress [full,0,full,full,0,0] = word001101) := ⟨by decide +kernel⟩
def block001101 : Pack := enlarge [full,0,full,full,0,0] word001101
lemma ok001101 : Valid full 0 [full,0,full,full,0,0] block001101 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) check001101

def block00110 : Pack := merge block001100 block001101
lemma ok00110 : Valid full 1 [0,full,full,0,0] block00110 := link ok001100 ok001101

def word001110 : Pack := (480,[0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000,
  0xffffffff000000000000000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000,
  0x80000000ffffc0000000000000000000000000000000000000000000000000000000000000003000000fffc000000000000000000000000000000000,
  0x40000000e0003ffffffff80000000000000000000000000000000000000000000000000000000c00000c003fffff0000000000000000000000000000,
  0x3f00000000003f00000007ffffffffffff0000000000000000000000000000000000000000002bff8003e03ffe00ffffffffffffe000000000000000,
  0xe00000180000e0000007800000000000ffffffe000000000000000000000000000000000000000600018000100e000000000001fffc00000000000,
  0x201ff80087fc001fff00007ff000000000ff00001fffffffffffffffff80000000000000000007001fc807f000f81ffff00000001f003ffffffffe00,
  0x1c070004003f1fc0f8007f0ffffc000000f0001fffff8000000000007fffffffffffc0000010001e33060c00c61fe00fffffe000ff3fffffc001fc,
  0x82008053c38090208600000000020000808e001f80007f80000000007fe0000000003f00000ef051a0802ff1f9ff1e0fffc01f9cf8fff8003fe1f3,
  0x1840040000000008006004008f8001ffc0604100007c00407f80000000601ff800000030fe001080293c1f8001a500810c0030105a04bc07c030198b,
  0x4010200000030441000004000780100201000e01043c000607f000000180007f000000001000008000001080800001083800e000000000430000000,
  0x22080f004304e220c05c3204e67c0f01c4e7c9e083330381040ffe000471f060ffc0028f0f8214604c3565386128041f87829cc67c62383af880506,
  0x800000040000000043000020800000400000000000010002018840802000080000000060000000002002140003100410300463c440604,
  0x8100610c22224191a3923bb8c11b800e3ca4a959820cbc640f38fc0f800600710fc1f0140df60000000200a440407848044404b800209b004a200088,
  0x4000104a000500000a07b80020004c0112000005000000060e04821c7c00040884390e0668e5c0000000000000010000000200020000002000420041,
  0xfffbfffffbdfa06015bf744628803feceb130ff0e0000871497263d343b1d0416000e9fffffffffffbfcb9c26d0567a002211219f019d0104021ffbb,
  0x20e10888014218e8040002008081010700690802191182110a3301a2e04337858b161fc005021c800308260424603183e1201140094401923c,
  0xe000255a4b9000a90305120000600b26393a2e58380214dbdee8c010212865700000000228003603c1258524e1146c4a680ab0ee893df6e64,
  0x36b7c8b11c8402000400000314000b5be100500640000308f09f10e219806408a0288a6bd38baffff5c57d51fe3d8017b098e84fefce4018019ffe53,
  0x894c2705085180000041458993acd40750a6000c20000086044caa61ccdaa233d14d30d52f5f5019e870a8c00000a99a0f8f5f730074c1000320c9fb,
  0x400018530020404a40289000400002300d5900bbe4d55f80a2810404b700499c3cd27fc00020c00000004200b78a0000f0000004bf0024f7bcde3004])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check001110 : PLift (compress [0,full,full,full,0,0] = word001110) := ⟨by decide +kernel⟩
def block001110 : Pack := enlarge [0,full,full,full,0,0] word001110
lemma ok001110 : Valid full 0 [0,full,full,full,0,0] block001110 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) check001110

def word001111 : Pack := (211,[0x7ffffffffffffffffffffffe00000000000000000000000000000,
  0x700000000000000000000001fffc0000000000000000000000000,
  0xff00000000000000000000000038000000000000000000000000,
  0x80ffff8000000000000000100027ffffffffc000000000000000,
  0x80007fff0000000000001fe017fffe00003fffffffc0000000,
  0xf000000000000000000001c0003c0000003c000000,
  0x6707e0000008fffffff0000081f8c00003ffe03ff000033ffffff,
  0x400040000e000000ffc0000043800030018200ff8003fff800,
  0x1c030007dfc0000c03004101078010f012180f07823f80780,
  0x448e1004f800203c0002028030c6a0700f8f0d0608c041e07e47c,
  0x300060000030000000000001000000000018004700000240,
  0x4100e081001000fc01e0600820040f004080856030209061000,
  0xc020308202100000100000000000004000000c00002,
  0x1230c0124524880e71c1005000004b00e000407234aa180211931,
  0xac80010040008200cac00000008000018000000000000008,
  0x7ffb3fbffeff0feb07beffffffff82f6dc3ee7c88247ffc1007ff,
  0x2920803802a0000183008812041a00c5b0296408d0098c4108c87,
  0x1060000000020040d010080200790a2a10387235b9100a97923,
  0xc00000204a5100081841afefa98421454587810b54e7d4cc2dc,
  0x100005011111008024252756104400000002000000020c0000000,
  0x40080000541040000000000010008000040000002022000])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check001111 : PLift (compress [full,full,full,full,0,0] = word001111) := ⟨by decide +kernel⟩
def block001111 : Pack := enlarge [full,full,full,full,0,0] word001111
lemma ok001111 : Valid full 0 [full,full,full,full,0,0] block001111 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) check001111

def block00111 : Pack := merge block001110 block001111
lemma ok00111 : Valid full 1 [full,full,full,0,0] block00111 := link ok001110 ok001111

def block0011 : Pack := merge block00110 block00111
lemma ok0011 : Valid full 2 [full,full,0,0] block0011 := link ok00110 ok00111

def block001 : Pack := merge block0010 block0011
lemma ok001 : Valid full 3 [full,0,0] block001 := link ok0010 ok0011

def block00 : Pack := merge block000 block001
lemma ok00 : Valid full 4 [0,0] block00 := link ok000 ok001

def word010000 : Pack := (456,[0xffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000,
  0xffffffff80000000000000000000000000000000000000007ffffffff000000000000000000000000000000000000000000000000000000000,
  0xffff80007ffffffffffffffffffffe0000000000000000007fffc0000ffffffffffffffffffffffffffffffffffffffc000000000000000000,
  0xe00078007ffffffc00000000000001fffffffc00000000007ffc3fe00fffffffffffffffffffffffffffffe000000003fffffffffffffffc00,
  0x100000007f800003fc000000000001c0000003c000000000700230180ffffffffe000000000000000000001fffc00003ffffe0000000000380,
  0x40000003f000000000003c0000003ff0000000000000000000000001ff800000000000000000000038000380001f000000000070,
  0x380000000fe00000000003000000000f800000000000040000000000007fff00000000000000000007e000400010fffc00000008,
  0xf8077f80007e003000c1ff0000001a2fff002380f7fffff0e003f83fffc000000006000fffc00000000001c00001ff87f8000fe03fffffbf7,
  0x88406c040047180082081e080000003af80f01840e7fc0006dc3ff7fefc3fffe01fc5f80ffc3ffffff000013ff3fdfe77e7fdfffffffffc67f,
  0x430070700000700f90201c7ffff0014860ec123ed7e3ffc09a1c8531c03fc01c1e21870fc03ffe000fff013f8bf1f94397e28e1c3ffc0367f,
  0x2080280602400c20085d1070000f1000180221213013e0200000400023802003001604e0002001000e00f03040030486080041c2200303104,
  0x45a619729f1a9cb9467dac28ff80eecb45609aedd9c0e1f39238028ed027e3e1ac00976dc3b9e00ff89f0ccc87e6ec7e9041bb93bdc00f29eb,
  0x814017efd827120004011f84e07081d58248fa7bf9f839fa963c37b7f13e18014813e6ff0234001f04fccfe80080e07af9fd37ff7dbc3effff,
  0x78e7801006d86807fffa6e7b9e6f5e2a303505c526a7c785c001000020c18118060c0001e0491800c70230b4725d830106004000002221ca80,
  0x100098000012000000010180c18002008f40000048048800400200000001000000000020496080050e22000000000002000421010080400,
  0xf27cee077580585ef640930e67db6638b8970d86c61254052173e1580bd0739f13080408300249e6ff099953efd012870c13c22c0a03c48000,
  0x80009040590393183420204045130dd58a50280880000024363c33a001941c854a93889230640ddc2631c268c8800202891ba600043d1e5000,
  0x3a9fc0b8a3f5efb42bffe8db12a7ffcf7fffffdc36bfdfdfefdfdcedf0494e7effdffbb7895f6fb5b3e777ae5b5fef05f7ffff99f7ffffffdf,
  0x280400000048000000200100000000000000000000000042805c80000442002001001da0034018000003bd227dbc0002c000880880000a,
  0x7fffefffa6c864e7d9d257ffaafef6205db755f770ffff3fc9c3c85b7e00a1eeb76c0000049ab0a3490e3dd5377919f9068449004343c18fb5,
  0x51b11fb8838a7fd09b7e0b5fdfdba4547ebfe7bf9c92afb908c4fa7f42e0020fcf7bfff4ffdf67bffffffec00efe4fc83ec3d67fcc4737dff])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check010000 : PLift (compress [0,0,0,0,full,0] = word010000) := ⟨by decide +kernel⟩
def block010000 : Pack := enlarge [0,0,0,0,full,0] word010000
lemma ok010000 : Valid full 0 [0,0,0,0,full,0] block010000 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) check010000

def word010001 : Pack := (1873,[0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1ffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1fffff8000000000000000000007fffffffffffffffffffffffffffffffc000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1ff0007fffffffff000000000007ffffffffffffff000000000000000003fffffffffffffffff8000000000000000000000003ffffffffffffffffffff80000000000000fffffffffffffffffffffffffffffffffffffffff8000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000,
  0xc007ff0000000ff000000000780000000000000ff0000000000000003ffffe0000000000007fffffc000000000000000003ffffff000000000000007c000000000000fffffffffffffffff8000000000000000000000007ffffffffff00000000001ffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000fffffffffffffffff0000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffc00000000000,
  0x800000000c0000000007f80000000000000f000000000000003c0001fe00000000006000003ffe0000000000000000000008000000000000002000000000000e00000000000000007f000000000000000000000060000000000f800000000100000000000000000000000000ffffffffc000000000000000000000000000000000000000000000000000000000000000000fffe000000000000000000000fffff8000000000000000000000000000000000000000000000fffffffffffffffff800000000000000000000000000000000000000000000003f8000000000000003fffe0000000,
  0x3800007f00000c0bfc0000000007fe000000000c00fff0000000000003ff0101ff000000001ff8002001fffffffc00000000000007ffc000000000001f000000000001fff800000000000040ffffffc0000000000000001fc0000000087ffffe0000fffff800000000000000000000000000003ffffffffffff0000000000000000000000000000000000000ffe000000000000008001ffffffffffc0000000000000007fffffffffff8000000000000000000000000000000000fff000000000000007fffffffffffffffffe0000000000000000000000000000007fffffff00000003f001ffffc00,
  0x6000000ff80038383e00000000001fffffe000300e00fffe0000000000080c1f8e0000000180400000180000003ffff8000000000003ffff000000000ffc0000000000007ffe00000000020c000003ffe000000000000003e00000000780001fff8000007ffffff00000000000000000000003fffe00000000fffffffff8000000000000000000000000000001800000000000000001fc000000003ffffffc000000007ffe000000007fffc00000000000000000000000000000000ffc000000000007ffe000000000000001fffffffffffffffe0000000000000060000000ff0000020fe1ffe03ff,
  0x18025c00040f0780002421fe000460601f80001e0008c000f801fc00000020040b986ffff00000402001f007f800003ffc040380000070038000fc0000400c03ffc00000ff007fc1ffe0000007ebffc003f81ffffff0000007839ffc0000f7ffc01f804ffc007e00000ffffc000000000ffe000003f001fff00000fffff80007ffffffffffff000000000000000f017fffc0000000007c0103fffc00003fff0003f00ff0007fe1ffffe0007e003fffffffffffff0000000000000000ff0f83fffffff80007f01fffffffe0000001ffffffffc0000001fffffff00000381ffff000e0ffe003ef1ffe1e3fc,
  0x140903600300e078261a3f81ffc3981018600001800409f08781c3fff8033c07f2546de00fff06707f01cfd787fff03f03c3fe7c0000cf027f00e3fc0023cfc3f03ff80010804039801fffc007cbe03e03041ffe000ffffc01425c03ff00ff7e3e1e706e03c061ff000e0003fff000000f01ff00038fe1c00ffc00fe0007ff07ffff80000000fffffffff800000ce07f003ffff00000fbe1f3fe03ffc03ff8ffc3ffe80fc07011e0001fe001803fffffc0000000fffffffc00000000f00c63ffff0007ff078f1fffe0001ffff001fff800003fffe001fff0000fffe0361fe00ff09cff1ff3ffdffdddbf2,
  0x200100002c88400100180018030060c001f001070a0070864703300060083030c03011c0800010818c10c0007c00fa0c0370003f00008c040e003c0000120300020040000703004781e00300002183002000001000e0002003023820080004100010001c03c0180ff01c003c00ffe0000c000f800481e380c038001e007808400007f000000ff00000007f8000298e0e03c000ffc0000188e018380203800f0300e0708380e1e1e00101040703000003f800000fe000003ffffc0000c82130000c00780000cdc001f001f800fc1c00780003f001f01000fc00f001f00781e0e0ec2e0180c1001e13238b,
  0x401001f09a0036604d15040702001030000e00e0c1a20841a0d0cfe05e000c081401203c780f084043aa228743c0e503828e0420fc00430001000238078100a081803c0008c00018601f02c01000601e1031c00fe01c001e0490079f0700800f1100e502000104080c03fc0200fe1f00031c007c00000060300788018006003f80040ffe00080ffc0000607f80005189e03f00f83fec21601007a783f87040c2381d08404000011f80c0e00000ff000207ffe0081fe0003f8003f00006000ff00bf8078e000038018fc187e0e383c047e00208000f0f8083c08f018cdc411c9093018f70c0838000b46d,
  0x1800398e00674d0010a3c39ee20000ac01cdc01cb0321ee077a02f9c79802a017106efb3470800a00b419870f33890ff302d101883c02ed38fe98007c1833bd8f0403f80e7b8836011dcf03c0140521dce3f380ffedfe03f07c7e03ccfe08210fe17fa00000000060af383a3e00000808ac30f7b80619fdc0836479d7e000c207807ef01fe000803c000187c700008011238800030002154df1f5041e44e7823e401c0fb7098d88061ffd214c280fe0387c0180f1f1ffc307c038e088f21c8080e04466f863e26014f31761effd200779c03cfc1fecc40f3b0fce1fc566092dcc0b149efd10a002a3e0f,
  0x46ecc78c700a0cefe5c174190f55e0a76233e000fffe57d8cefd87bb76587ac0e88000ee6c0ff7feeef7fcfaa374d83eddac3067232110840940034306000446b20037c10600086480089830a1000d309e8270c1803df1de8401c4280f4098a0e081b01b238c3010102431910c19078013ce8c3431c4012a605304071e7e398070010c1810607c03f0006424f977175d92478870ffbdceb888468399c39669cc31b0400080610185e2009803c60c180443c07c0d8d8030c43c079f0349c860403077501618011c0208c67d08261b00013e12e3901a238086f439e4aa83e5f337250ee1f2c6471845c50,
  0x600000100110000000008005000015200000086f000011000000043064000000a60002030a60000042003000504d800010200000000000000014007a000000000002040000000001600403080001800840400c20402188000000000000000008000000000000000000020401c2148660000000000000021458820000000000406c0008041810833bce018736c0000000000400000000000000000001000000000130400000000040000266ea000204163001620040702a0733845040000010f80070259863f042048281118590028260a188425c0412602180a503400000002000000000000002e0800,
  0x1bbe9fa0701005bbdb0041fffdf8ea8000810b1510c5d0202025ff436309c5190229c1dca8691e7fb7e17f8ae9c341a488075d00001090880000279aa587e843ffebfc2f2841070211d00002280091ca040001eb1ddf99f5df22bb830f01f47408800069149a02080c01812f08a10645d04800400800012000020145000010243f9239861b0778782229f958093f7a66eb79027e6c0135e802490082403000f0007e66326a80006d278199901111c1d00b8321516c29082ca222403fbe01020e30582b0005100c3f024ae0009122008010104020200209d7c2f20be0b019feb29ea0e360c1d606940c100,
  0x9100a344004409b0200080c008a200044d09e96024100000180002208c9142961609a011157d42343186340900ab04007c85c00001c800d00060a1490808040208be10a200184a2100120ccb01000428400a1001231164e3000000003490000054049100693122c48e810081c5888eb740d2d236c05100000140c82b891ddd02409a4e3828e0446d4358472bfa04200000029655af101a2200000654640191d8828c02307010800304349040e81212fc108b88d5207e794318f72ee00102488070e08dfd8000001c0600082508a20611c2945394ace85061263ced641010000c01c0345a800a40000007,
  0x2102402041200058066c62203580040020800400100940b9082a91008940114e00014345097f800ef5c04414084a20367ffbe2954ab0000a28de97fffb40f7c54d79f97942262904a0a92f5d8fdfefff81062d3a83a676f2d9e5574b3ef7fbff7eded84896588032734009403a0571ef702bbfefe68a691bbabff226ced0b791041004344fd46248b9f76b956f13e8011c40dd19dcd6f7efc24acd7b5eadf5fdf2db050d980c656132837fffffc9aafb7aeffff1b3ede79ffffefff27f5fc45668d7e913852aa92a921ecca285f96f7cfffff5fffbf7ffdfdff75ffc7b280f277ffdffffeadf5c3fafff,
  0x200d0000000000000100000000000000000000000000000000000000000000000000c02000000008000405000000000800049f00339487ce90000004000200000000000000021080c01040010100180381214a242501a16e260000000000048404010a0010000000000000000400400000000000402029000a1438b004401e8080906804da6ccf2762fab0000021e19386a80000001964180004400000800000000002012400014000000050400000088000003000102800a03840008000420041000411881440014036000200000020018085f040040a10000201a6d15010,
  0xecf1c0b0298b277d0023df5ef59fa011000121a43c5a00687a5408d73ec8420880018cc8812b1598ad98a02801107edcbd0894220200005741040907c646a48365547d4000194d226009004a004004174c0c27044280b48a01eeae4cb6000402beb2e0000045121210c5c0c0256b70925246080100000020200010024280a88904021472342111014ada10c050013b6ed8539ae45e1cc81002000a801962a37cd203b048a0202288e000000142544148c546bb24100ac948d8df35110201230c71990060000421611500006244cd488296c000a49302d1cdd010a93a80225013436caa54434a20007f0,
  0x40100090bc0384000df9e00a208001fe82764eaff0221ff071502fdfcfc22843407306337bef8880116007f177cffc10162f44e99c52f7609321064083811980014abd2039c80008c86777ff5762a1068bff41042b04a0a68fc005df5fb198bff67ff00004ca0c581420200265200b829a41111d4926a4ed5ddbf080138275a40bfcf39edeb9f8bfcf63feffbf08c800027bca19336c23745f7ff7dffc42906f7cff80db71212804014e68bb4c0000080100a0682c231d61845b94340bcfc109b0780afe8ad71c4ff9f7bbff7fe0038264b838fe17dfc3a7f3dff7fc7e4000de91f101f3d39f81fffcaf])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check010001 : PLift (compress [full,0,0,0,full,0] = word010001) := ⟨by decide +kernel⟩
def block010001 : Pack := enlarge [full,0,0,0,full,0] word010001
lemma ok010001 : Valid full 0 [full,0,0,0,full,0] block010001 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) check010001

def block01000 : Pack := merge block010000 block010001
lemma ok01000 : Valid full 1 [0,0,0,full,0] block01000 := link ok010000 ok010001

def word010010 : Pack := (1460,[0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xfffffff80000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffff8000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000,
  0xfc000007fe00000000000000ffffffffffffc0000000000000000000000000000000000000ffffffffffffffffc000000000000000000000000000000000000000000000000000000000000007fffff0000000000007ffe000000000003fffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffc00000000000000000000000000,
  0x1c0000000000000fc00000000003fffc000000000000000000000000000000000f8000000000000003fffffffe000000000000000000000000000000000000000000000000000000780000ff80000000004001ffc000000003fffffffffe00000000000000000000000000000000000001fffffffffffffffffff800000000000000000000000000000000000000000000ffffffffff800000000000000000000000000003fffffffffff800000000000000,
  0x4003e0000000000000300000000000000300000000000000000000000000000000007fc0000000000003c0000001fffffffffffffc000000000000000000000000000000000000000004000000600000000020000030000000000000000001fff0000000000000000000000000000000000000000000000000000007ffffc000000000000000000000000000000000000000c0000000007ffffffffc00000000000000000003f00000000007ffff0000000000,
  0x20000000001f0000000000000ff8000000000000ffffffc000000000000000000000000000003fff800000000030000001e0000000000003fffffffffffffe000000000000000000000000000200000010000000001001800fff800003f800000000000fffffff0000000000000000000000000001fc00000000000000000400003fffffffffffffc00000000000000000000000003c000000007f00000003ffffffffc000000000000ffe00000007fc00fffffff000,
  0x1fc0003c001cfffffe0000000007ff8000030000ff00003ffffffe00000000000000000008783fe07fe00000000ffff0001ffc0000000003fffff800000001fffffffffffffffffffc00000001e000000fc00000000f80000c007fffe007fe000001000f000000fffffff00000000000000000000003fff80000000000000300003fc000000000003fffffffffffffffffff80000033ffc0000000c0000003ffc000003ffffffffe000801fffffe0003feffffff8ffc,
  0x81038007b13deffc001fe00080c07007f0000800080f0003ff00001fffffff000000000000e7c3f9f601fffe0033ff00f011fc3ffff000003ff8007ffffe001ffffffffe00000000003fff00077df80fc6f3ffff0007f7fff3fff7fffdffff9fff001fe0efffc00ffffc00ffffffffffff000000001fbffe7fffffffc000007ff803e3ffffffff8003fffffffffff800000007fffe0ffffbffe007fffffffc3ffbfffffbffffff001fffffdffffe1f7fffffffffe7ffb,
  0x80600020200c0300181000003840070fc000000400800200f8001fe00000fffe000000000003010001c000000000000001003f000e00003f06007e0000001ff0000001e0000000003c0000001100080003800080000000003007800100401fe0e000000800300f800300ffffe0000000ffe000001030007ff0000030000000000213fc0000006003ffe000000007f8000007f00108300000000403f800023003fc0003e00000c00000701c00000000300ff00004c00,
  0x40005c0000000000f000000062a70f00c03807e02bc0f80180c780101f0000c001ffff000004300689c03001e000c0e088188320e001fe0000c1f001c001e0100ff000001fffc000000300e00000e700008060006000800000000060003830501098001c16002c007000e0c0001ff00000c01ffc00080e01600e00002fff800006010803e000005f02001fc000000707ff00040f00c20802001e02000780000c0703e0041f80003000200023800190f00f0c0e0012304,
  0x306233e01fc312000e071ff81f102e848e24379c340ce782703c7e0e10ff003f01fc00ffe05a3885f9f00fe11f8a2010478e40d89f8ff1fe20270c603e019e0c080ffc019f803fff0022fcdfc4a210c4350f5f00fff46f870eb80c1c03c60c2e0847981b9df01be84f02183e00100fe0003e1e03ff0441809c09ffc00fc07f7f87f897021ffc0030f9e0183ffc0000e700ffe200f1f00801e019e183c67e038a04f39f861c78008e1e184e207c004e8f80d301f80b3e7,
  0x1180104c0211c0ed84cf860004100070120000100a1441fe0261000ce0fc0001e3e0fc1c002402058e281198400000000e22c07e41cdf98091fb013dc1d980078fc3c01e7c3fe0f800c2fe380204a0210880005e08ee4680070a53028000001f1f44140000321400020021c008001c00b199e2008000008007f8300f387c0f07035ef11803c07cc51c000003c00690f8ff01c0013486011f17844025618241028810619a0700ed910009a263814eee489aed061ced6,
  0xa4e0b02009802221a020874d90a804201893f5bc031427c08a000c1821ce338e01f18e213d0006060291700473d3edfee641006116c39c5501c009833ff346384080039c1433018e7983319f80800121a0420c0118010200000010800050a21c024820241cc05832ec1dc003f860f1300004111f84760600381043f108672f041c401021f033e1204c01838003f810004009820c8a101859880512c10dc6122c00458104140e01b60d685415270290860210085c0019,
  0x200000810a0030100151c767000000a00000800200010030010110e041130200800094998b200010000084c066400000246000000020002040000004c93cb5c040642220002288041641a185b80000e0000000000c01056040068002e000000000002b0000030040002002013055c080f001109984a0000000000008800000800000000c00800100000004000220600080c050080e1040005445180000211041000c2c7000009c0249800000004001000000004618020,
  0xdfbbfe7cf5f6e99bc5fffedf20418133edf7cc7783a72939054100ffffcfdef77fff9f78640900484005faee55ad99eefdf1ffbfed7baf929ef8c2ffc6fc277b6b6323263c32c0038dff5f7363c5ef19fef3fefff9fb12dcff6c7352dd60a1d914a041800f08c4022819a1dc8e4bcf5a0ff8edd7f37e9d5f7f6ec438fcb9c98c7cbd20e986e221e33a1a063400387f0803003fffbfe8a5fcc0602a3f31194c94b16264794300db10f67d76d9993fb1453e84dfa12780b,
  0x5531001cc442010185e00481140058393b4fe001500201a04250cd80200a99c67f024b576e1bce000616089cbbcc041d19426bc10813021f88020f0204224ba0020291963259e7975b404b3ff0c28a01204810b8814a4a00280040111a00c16486f671610020c130409db71289a138e3cc6fe78766e010189200a32418316c80b87c008000589889b4218003f01e145c43b8db37656cb7662282f81a9807ebc060000340202406c5fc812080ad8d74000090801085896,
  0x8c0c0ff9021c20fc72e0a17948c38448102c1286ea747fdca20c89210224710958906b067bfcdc883f7af57ffff477bbfff0894453907227c5602591a3126ee2b5dd6fff69fffe7fffd5b7fffa055b7788ec0ff727ffa9b33fcbf8efbed100800109a6efa2bf8ff000644f802126306dbb4c0e78dbebc0278015329fc20e97a273f46c11f57fff0ffc8155838be7f856fe67fc3efed75adffffffbf44a92b5c89c11fb9e35ffff7fffd78557ffffffb3cd70009ffbfff,
  0x11418404000c3008000020000041c00000000000000006082880040406080601800000009000002a0002000011800411008000080000004a508800001000180000000540002e4c00042010044532492ea274009ffffdfca5f7c004000000004000020000951020420060a480f702200c25708b9440d249c2e5650509a828a144683554856a22e3ee6d95182b7716a79d3f7000320128000000001c001943028c00921500066b7bac04aaded59764526867163,
  0x2c4e14a20ac4e6f3a3b781ea00000000412097dc1000a0c0d833274d1112ea1b4453420d7000000000143060011cb6702a1142aa06c0d40400090000044007df83014dde08d02aa20bf3c004918051ada15a51510a01049d50027ac6d4012006000808000444004000000084408421c2a008062080026eb29f8054370c7831048840000c30026820014a9415d41cba92d0d20c192800008084000000108000000000001c0096130216e925e0256a1003360280020509,
  0x200014a00a001000000003a3073c03dc028040a834d894c6103eff020460015a8a20e18fbd207d370afe0011a8c20000020e00000696d6ffe30f7fa40803db840090cc4ac78459fdffc080ee980020e00100124b4e18052000139800008a00022b5b6c3f70113af993ee5f25529011275597722c1f81400004201ac5035aba47975ade3e208ccb7cdd4f62dcb6caa0f798fb48424010400027bffcc1eee6fff76ebc85aeaeff2aef8b800820000002bac01b377bd86fc])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check010010 : PLift (compress [0,full,0,0,full,0] = word010010) := ⟨by decide +kernel⟩
def block010010 : Pack := enlarge [0,full,0,0,full,0] word010010
lemma ok010010 : Valid full 0 [0,full,0,0,full,0] block010010 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) check010010

def word010011 : Pack := (553,[0x1fffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1fffff00000000000000000000001ffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000ffffffff000000000000001fffffff8000000000000000000ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000,
  0xe0000fe000000fffe00000000001ffc00007fffffffffff8000000ffffffffffffffffff00000000000000000000ffffffffffffffffffffffffffff000000000000000000,
  0x9f80080000000f801ffc0000000100300007ffe000000007fe0000fff000000000000000fffff000000000000000fffffffffc000000000000000000fffffffffff0000000,
  0x601803f800000000000000001c00000000018000000ff800000000000000000fe0000000000000f000000003fffe00000000000000fc000000000ffc0000,
  0x40001f00000f10070007ffc000e00f00060003fff00007007ff0000007ff0000000000f000001fffffc00000000ffc0000038001ffffff0000000003fffff8000e03ff00,
  0x200610e000000000e200003f001000fc000003c00f800000700ef0000600ffe00000000800001e00003fc000000f020000007c01e00000fffc000003800007f001e3e0fc,
  0x1401c07901fe0000f800107e030f8c008c207f81bff0e7f86e1ff0fcc0c05c0801ff8000087000e11ff803c3ff000ef83ff00027bfdfffff0fc03fffcfffc0007ce0ddff8f3,
  0x602380409e1e00784000e61f88840000010184022089407098008003c30020781c07f00000f800010060223c0ff09071fcff0002021f800c0003c0000073c0040000021788,
  0x1002000c01118c040490059c6401280021004300184400000000002200e23c6783c70fe06884010ec05c00238c0e084982c0e105c000600a8382000282023e002003000444,
  0xe406902008842c020188053000206270080209000003e08460ce8018298121613808c180463e08020331902620800206330d0c3e21c1f0180403f81410121e20dc0111a02,
  0x1c502f6001f007800101e0327a0010000003e0008140700600900c000100000824000003070009fe0006996180000c0000ac000202000c00200000000c3ff839b202070c,
  0xd716c50d04d7aba7b7fda6bc9f481a69884184d06208181540e600049580b89c410631e12409ef01978c0440f0504101c0e10a400039e874359bc4330c181198268ac9333,
  0x4000002004100040000540004000000010b800200014003000810000784ac400001000010080000004000200000800318170603a956273000000010000084021,
  0x1fb9fd0a93ffff50f5fe73726c0fd3a98777b06240172467fb9e04500300044000e4f31b3f99819649442503ffffff085108803181850c8da2002d36efc7edc14f01deb8523,
  0xa2880361e9962131f2461004924e1010043014a0000105480b0000986100004d301ab5ef0112404000001bd0d3fb521409ad44521108013430acc9e90808d0921d30600109,
  0x110c400000420000088b0088037ae0be0fef8694cb57ca38dc7db76741c77df00e12046545a053ffe4b8fcdc008470182c7577fad040405c3dfff3f9f24800a4ffffffc60ff,
  0x8002220000000000000000400d032880104002100228b10b01000020000081902ba4b8600024bf0027b0fb2000000000008c60202000000020cf264420448411bc40,
  0x523b00000009000010868000d100000080800000000002010000b00000000000000000004088420000060001420000000000000000002100400041c1000000002400408d6,
  0xb006000000c00408e8190f02044300d000000a8008900007b10286a800b2600008010067e3830285a7c8001000682073bc006ea000014d7c0094001123e803f2146a9c])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check010011 : PLift (compress [full,full,0,0,full,0] = word010011) := ⟨by decide +kernel⟩
def block010011 : Pack := enlarge [full,full,0,0,full,0] word010011
lemma ok010011 : Valid full 0 [full,full,0,0,full,0] block010011 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) check010011

def block01001 : Pack := merge block010010 block010011
lemma ok01001 : Valid full 1 [full,0,0,full,0] block01001 := link ok010010 ok010011

def block0100 : Pack := merge block01000 block01001
lemma ok0100 : Valid full 2 [0,0,full,0] block0100 := link ok01000 ok01001

def word010100 : Pack := (1065,[0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1ffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1ff8000000000001fffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000001ffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffff00000001ff0000000000000000000003ffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000006001fffffffffff8000000001fffffffff000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000,
  0x18040000e0000001c0fff0000000000000000003ffffffffff000000000000000000000000007ffffffff0000000000000000000000000001001fff000000007fffc00001fffe00000ffffffffff80000000000000000003fffffffffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffff80000000000,
  0x300001800000020000e000000000000000003c000000000ffffff00000000000000000000600000000fffffe0000000000000000000000000000f8000000000000000000018000000000000007fc00000000000000003fc000000000000000000000001ffffffffffe000000000000000000000000000007fc000000000007fff0000000,
  0x6000000000001ff80000000000000003000000000c00000ffff80000000000000001fc000000000001ffffff80000000000000000000000700000000003c000100007c000c000000000003ffc0000000000000003fffff000000000000000000100000000001fffffffffe0000000000000000000003ffe000000006000ffff000,
  0x600ffc0f7ffc0001ffc01f07ffffff0000000000fffe000003f0000ffe07fffffff000000001e3fe0000f00001fff0007ffffffffffff804c01ff8c4fffc007f0003fff8800063c003800000000403e03ffffffffffff0203ffe00fffe000000000000000e0000000001ffff800001ffffffffffffffffc00603c01ffffff005ff0fffeffe,
  0x1c2e03007803c0118030d087fc0000fc00000000800180000fcf800f0107f800000fe0000000000100000fc001e008007ffff00000000001381f84b7fe03f87cf83bfe0770015830087ff0000003c21f3fffff0000000e3f3ff1ffff81ffffffffc000001dfffff80001ffe07fffc1ffffffffe00000003ff7f3bffff8000fe7f8fff81ff1,
  0x5001c0c014023c080c0c080703fc00e3ff000020fe017ff002087c0c808707fc000e1ff8000603e1ff80803f011f07807f000fffff0007c63f8040b2e183e642843be1c60e01d7cfe2700fff8007ffdefff000ffff000fc0b001f08061ffff80003fff000dfff807ffc1f81c7ff831ffffe0001fffffc03f818a3c1f07f80f17f7fff7dfcf,
  0x209380803c0020063020660c203801300ff80104180600f01240302f040e403e000100780018018e0004830e090c07800f80fe000ff842000102400997800000000000089f00300060e0f8070000120000c00e000f001000e0c006040000078003800c0118004060030040360062180001f001fc0003c0000017200f70708c0000f060c38,
  0x16910a4f1c33d21c35aabb5dcb9c37ccaf0fc7e0b30719808f8f37bf009f09bc21fc98f847fc07fc79c7ff78edc48afe760c7cc1fe0f8739ee6605b4a44f4002377f61db94508ae2f1de1c87e6fff3df9fe0bf89ff8cff8f8c10b085c5ffc0067f837c0bf827003c1fc0f07989e01de7e0010fe1c3ff833b87e6e49d8e4f4f7bfcfc8fdf23f,
  0x142000002000005003b2f2008082700801608004800800080007d600000000000000001600700408010004001c270e1f10800300c04c304d52f801820304007800003820000000000000002131e3c440042f8080898e009071c38004002c3e3c12400021823c824780042e618008e19b30043a406800491c87c2e4380000812026,
  0x185b01327aa93f1be84fdfbba342c4b3c4c6149e7000e57020404e6800f08012180346f027837fe2c636f3fedbef7785ed336b3188e6768f914020a200006041848011300288e801c914d26410ff4a01409032798021876064070060b8832701207838020602e021de18a0030118100197004d1423f8207c607558326788912690030402104,
  0x4406300008996000000000000801000e000700009804e140000001442800105825cc6147381000020c300112065614a200008488f402e0000000010001978000000000000400e0e00000000000000000000000000040040000c53414094e1fc44631736e0dc0000140c34601c42984080820010c05300678000000000800000000010080,
  0x9fc0008c0043668001004008000000d669dae0d00c0600d040000040202000000629221af4cc091150cc0304100002050880208209069d5b3fa100000002481000e08006004000080c081400980afc0800800000010005d0000020020004ae4186410010800300004004300008408000ce0611a00044c821814020c0100001020004000141,
  0x1000000002004011000000021442c00401000882a4402ba2010d460000477891130405002f003a8108b0204082101000101d003560060000308004c0248010000000030008621824081807087c01080840020178306206000c60042090039853380fcb0e202233110a4008c802004412dc00d80a234ea4040000003003491000000000002,
  0x64f320c9cd9e4d27f00035c07af29372d8d46d2001a2233b7aff7dfca08430186c1cc812b54682f03e9f3eefdf8fa861c1170b44968b0000087003fadffedee815becf7fe03d7f1f7fb6d7f3000000a5ebf1e76f57a0f64219f0106a511b0f952ebcf69d8bffe3fff2dfb671b5f3221d00a748b3b05dd1cb796b3483f5ac9fef3fefe9a,
  0x28000040400406000000240400411080000012000001a11db8421000001000bcfcc210312e80008199b20000000001a10000404141109408a3e0050200012a25fffc6ea7102100000e92f89ad4ab5be3e63cda69e9ce994100004900001005082b9849ca8100d182080040004432d2040121822840a3831080bc3fe102242ffeadee2e9bdf,
  0x1f6fbf9dfbfd7fefe2dd7eb29ceb8d37d9f07fff505ba6d45d40909903219287ee7dbbbbfb9deac16eff41c7b7f0ab00bfdfbfbec7fbfdf7fddf7fbb0ad067edfbfcfffdeff7bc45db33e779ffafdee4651f557e55fbbd79b521032a4a64ac26a4cc9074f44157cdeefda08018018008a52bf3667c5dbd5bbbbfc846cbfcbecf83fb01aeffd,
  0x280000081680b60000000f000100407b3ffbfc0000000000000003000f000042a5034efdf7800420411c0d2e6000fff80482420230bbff848e0001900109180115ea45a02101c33700001a72158041fc0000922bc71afc080000009ba00008010241605b0a00c68167210203aeffe0096634cc050484ceff80840000953f0105351015461])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check010100 : PLift (compress [0,0,full,0,full,0] = word010100) := ⟨by decide +kernel⟩
def block010100 : Pack := enlarge [0,0,full,0,full,0] word010100
lemma ok010100 : Valid full 0 [0,0,full,0,full,0] block010100 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) check010100

def word010101 : Pack := (530,[0x3fffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fff000000000000000000000000001fffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3000fffffff00000000000000000001fe000000000000000000000ffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000,
  0xc00f000000ffffffff80000000000101ffffffffffffffffe0000ffffff800000000000001ffffffffffffffffffffffffffffffffffffffffffffffffc000000000,
  0x3008fc0000ff8000007ffc0000000081fffffe00000000001ffc0fe00007fffff000000001ffffffffffffffffffff80000000000000000000000000003fffe00000,
  0x20000007c00000003f000000000000001800000000000020010000000000c00000000000000000000000000007fffffff8000000000000000000030001f8000,
  0x8f8001f8000043800040000ffe0000018000007ff80000001001c00f0007000003fff80001ffffff80000000000000600000007fffffe00000000000000f00187f80,
  0x70007f8c0027e0030000e01fff1007e000040070000000c003800ffc0c000020007fffdf00000780000000000001c0000007c00001fffffffc0000008e007787f,
  0x4c40000000307979f0000309e1fe087141e0007c04ff80000a010708f820bfc001fc07f0010f800007ffffe00000005be0000043e0001ff800003ffe00209c100678,
  0x24e187042027870e0f82cd1f81c74e201c01a3e3e07ff805c1f09cc6143c3c0ff3e78ff2887c0067c0001ffe0000761fffc0321fe01c07ffe03fc1fe08c3dffde7,
  0x2021060c288004081286020016030001113e0030200400400000c42318200230003100c006003e0003f001f81ff80211f003009181c03c7001e00010018100061c6,
  0xa0309a18b41718216c4e13b090990880808b198099903c0313bec201000f3313f90cfc630e0402181420f81071c07c00f8c02c028713c2208001b838e1370fac823c,
  0x3130000000cf86860e707ce41e01c6080000005c044fa000c44200c707c800108000980a8c4a401007f8c4104800004980000801800a13b80018063e00808a000238,
  0x39dc94f5f7b00c00091d5dd53e856fc2188449c30581803c63b30c1300831c28cee884a74ec10000f8a04238f713c438004f817847c91201470046121f047766b1711,
  0x1000000000001000010012000420000000000020041a312008002000180000400000000001210478000260aea33a0200370b7c00001c0ace1b0190c94460000800,
  0x34ac020a0030000004380280044000e7e0000420000030108800100000000004004620000000098c3010001480013010000040000404c000009001605268210104400,
  0x24000000401541024188680000003900404a40208000001a0602000800040000000000001400000005013b6801c0ea780420e9aa00200a968afd6c04e10c005e20000,
  0x4026c2021000000850ba02000007f7ab400036af67febf43960ad70e98af00003d57bb3f5be808218040048549c77ab77deb7ffe0404483cc429dc76547b983,
  0x2080820000000000800d60000010220000810000ea008000705651157600002000000000100200280a8200940c0000000400111e000800a3809b8f0cf,
  0x1357ffd119809845bf03b7ef40bfe7fba02000000909440cf844a361052805eef2e00053ab4040e61a84c4ce28765de03a011e50000a00487126db9812731baa1007f,
  0x28002e807000080078000007600020000016e854c218400509550070028001010bdb880120000000000010100100184000000816967e0102020427e5fc000448f80])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check010101 : PLift (compress [full,0,full,0,full,0] = word010101) := ⟨by decide +kernel⟩
def block010101 : Pack := enlarge [full,0,full,0,full,0] word010101
lemma ok010101 : Valid full 0 [full,0,full,0,full,0] block010101 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) check010101

def block01010 : Pack := merge block010100 block010101
lemma ok01010 : Valid full 1 [0,full,0,full,0] block01010 := link ok010100 ok010101

def word010110 : Pack := (576,[0xffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xffffe000000000000000000000000000000000000000001fffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1fffffffff800000000000000000000000000000001ffe0000000000007ffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000,
  0x800000000000007fffffffe000000000000000000000000001ffffc00000007fc000000000000000000000000fffffffffffffffffffffffffffffffe00000000000000000000000,
  0x40001f800000007f8000001fffffffe000000000000000100100003f800000403ffffffe00000000000000000ffffffffffc000000000000000000001ffffffffffff80000000000,
  0x20000040000000007000001c0000001fff0000000000000000c000004000000000000001ffc00000000000000e0000000003fffffe000000000000001f000000000007ffc0000000,
  0x38000000000f0000000000000000ff800000000000003000203e00000000000000003fff800000000001f000000002000001fffffff800000000fff800000004003fffff00,
  0x1ff80007c000007c00f80003ffff001e00c07ffffffe000fc00f800031fffc003fc000000020007ffffff00001cfff800001c00001fc000007ffff0000ff07fffffc03fe3ffc00ff,
  0x180410663fff00000cc600030000001180b07fc00001c00e01fc7fbc7fff0330203c0001e03e007f80000f0009efe07ff0033fff81e3fff007fe00ff9efee7ff800207fdff83fef0,
  0x140300183800c00062b5fe0000000009608f603fff01bf810000000209c080403023e0011801f040700000e0080e1e7f0fc03800400380000781f0f0508007e07c01c00030030088,
  0x3800c050600306310000100f000c0041860903000c00000202a00000000402f0c02100006118c204f8000d801001140083287e02010600e0041880000400000630002020800c044,
  0xe27beb02e1f8af13fbbbc1de8fc0bf165e0ccf2fc03dfc59dc81f0538f38bec8d391cff8ddef7f98487f8ea7f6980dbe87ace6187f1e1f0dfc4076cf41311c181af9bde3c07e39ab,
  0x400001c0001e00044200000000000004001fc000b04040000300010000a00002100c00000c4040000000000400018040281000400000000601f0004000101003f0300000400088,
  0x6524d2f00104e888810830980c3ea0e0913a889c00423224b1040c0864a41126c049220611003e0404007977021000008014491e1c89f803e1300e3ead0d80041087041904028518,
  0x8010a00000c2448000043da0022070e00203000030080a600a10ebc0000208050000018000020112026064048021800104480000004504c3000801bde000c00b000c000023710007,
  0x200081c21920000018245719d7cc862410000280befc0364002205000008a8800800022d00280000008e8700462212040008100221480008800438a0003844440490410010200,
  0x4001001001011440210a2441510a82841404c326f40520104001000000201202000c4400800001241c422b44404a90335408451200822091054900a00002440c62689080002022,
  0x889ced8607bf21ce19002832aa6a82379db0b248856400200000dddc805f7fbdc56c3bf60000002f9ffb731ff23100081011e576af7c4bfff8260f20256bec03810e12dbcfbcff77,
  0x1000000100001860647e000000700000c00021201559a4ea010379e134f810196113bef6ba989f916969eb00020444a81000080002118580a01801292796aa81bfb66e2afff07,
  0x7faf56f1aa4e58a00040d40914875169210260345f02b397eb0f040fe1edd7807cef722fbf4092d2b3c3b5502802940048001000080000500210a45b1f0420b1f7b5c02c0008137c,
  0x2008400007002018004000000d006b410101c99e08e0041022c0020000500000c4d84094452400ad8901d0000002b5ae02abf680002428f61204600018000000bc015dd44cd1])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check010110 : PLift (compress [0,full,full,0,full,0] = word010110) := ⟨by decide +kernel⟩
def block010110 : Pack := enlarge [0,full,full,0,full,0] word010110
lemma ok010110 : Valid full 0 [0,full,full,0,full,0] block010110 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) check010110

def word010111 : Pack := (612,[0xffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xc000000000000000000000000000000000007fffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fffff0000000000000000000000000000007e000000000000003ffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000fffffffffffc00000000000000000001fffffffc0000003ffffffff0000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000,
  0x100000fe0000000003ffff0000000000000001f8000003ff0000200000000ff00000000007ffffffffffffffffc00000000000000000000000000000000000000fffffffffff0000000000000,
  0xc000000000000000040000000000000000000000000000000007e0000000000000003ffffffffe00000000000000000000000000000e0000000000ffc0000000000,
  0x8e000001ffc000000380003ffffff00000000003f0000200ffc01c000000000fff000000001e000000000000003000000001fffffffffffff80000000000000001fff8000000f83fffffffe00,
  0x1c00001003c00000078003000000ffff80000000e000000003fc3e00000000000fffc000001ffc000000000000f00000001e0000000000007ffffffff000000000007fffc00003fffe0001fe,
  0xc1f033ff00000700aff0000f8007c0010209800000f0303b1fff000f0e00c003fe0401c03fffe00000002cfc0000019fff8000000007ff000000ffc0000dc007f00300c63fc01f801e0,
  0x3c00008e2300fe0000002f0f8008600438400384400180080c121800e00089c0b00201801d303f001fffe0000a03f800001c007ffe00000400ffc000c03fc001bf060c00fea130301070011,
  0x8038030090800810200c0100078041c020420806030000004000084001e0000300f010162100c00e01c001fe0000207f00043c07801fc000200c03e0030303e00208103c08010002f884f11c,
  0xb500702c0480e040e040fc400c67c20301221060100f02780f838403c099cce5af08f0c0190a0a209c03e01f9f1181c78fe022300781c3fc01003839800f0e21ca1870823f797ec800647cec8,
  0x40000000014c0001dc000050005fb01ff00300000000004080020000000000000000800000000100138000101c004000000010084400020004f0a60000088c000000600122000026001200080,
  0xb7f04f984280903011ff3b88fb0461e2e9f988000180f03762694c423065225708744cb81984021048601c00531020304e180924007831c3c000010560a401d1e654186c106408c1084bbfc02,
  0x104c08280000000000000008000010004f8c00010000000002f000000000001000000000000200000010000197000200440822010e0082fc42013f3000000000000000000400002,
  0x4a2fbe42000203a7070403048090100016dffe8541306186504000000e00010a54022377e040008800121100208000000004000102030501200100001090f0889103880080860100860000801,
  0x4088080200441a0c9c2006404602315198930c4c0228400400400121294090000220b824c06021c0264103c80ac7002c090e008420208090ba8845e0db196acc3002404029160100100100003,
  0x24500200000000092a48021204008400001180a54bc0b000060f495377a70001f5c983ea294440128882440407f1270fae45b9012063ff84400072f218177e6c49c39d54104c54debabe26,
  0x1200410002100200000020001000000007620b0020b68bf968008428805a0ff000347e8004002008040820020888924400000890c68081021105002421202182121924e9bff9af334563fd,
  0x540300000104100009510100000ea4276c820004801091003dc0000000001000c1040a00000000000424010000000000000000000000404012020800040000400002040020020000000057d,
  0x900000000042400008001088800000048000000104000080000000000000010000000000000100000060a5c00440922000000080100408000800050044000008000000090040008081200])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check010111 : PLift (compress [full,full,full,0,full,0] = word010111) := ⟨by decide +kernel⟩
def block010111 : Pack := enlarge [full,full,full,0,full,0] word010111
lemma ok010111 : Valid full 0 [full,full,full,0,full,0] block010111 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) check010111

def block01011 : Pack := merge block010110 block010111
lemma ok01011 : Valid full 1 [full,full,0,full,0] block01011 := link ok010110 ok010111

def block0101 : Pack := merge block01010 block01011
lemma ok0101 : Valid full 2 [full,0,full,0] block0101 := link ok01010 ok01011

def block010 : Pack := merge block0100 block0101
lemma ok010 : Valid full 3 [0,full,0] block010 := link ok0100 ok0101

def word011000 : Pack := (1255,[0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffffffe0000000000000003fffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff8000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000,
  0x70000001fffe000000000003fffe0000000000000000000000000000000000000000000fffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000fe0000007ffffffff0000007ffffffffffff000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000,
  0xe0000010001e00000000003f801ffffffc000000000000000000000000000000000000fffff80000000000000000000ffffffffffe000000000000000000000000000000000000000000000018000007e0000000f000007fffe00000000ffffffffffffffffffe00000000000000000000000000000000000fffffffffffffffffe000000000000000000000000007ffffffffffff800000000000000,
  0x1000000c0001c000000000000000000003fff000000000000000000000000000000000800007ff80000000000000000c0000000001ffffffffffffc000000000000000000000000000000000000000001f0000000c00000000180000000c000000000000000001fffc0000000000000000000000000000000f00000000000000001fffffffc0000000000000000007c000000000007ffffff00000000,
  0xe00000000003fc0000000007c1e000002000ffffffffffe0000000000000000000000700007e07fffff000000000003c000000001f800000000003fffffffffff80000000000000000000000400000000e0000003f000400007fc000003fe00000000000000000003ffffffffe00000000000000000000000ff000000000000001f0000003fffff000000000000003ffe000000007fc0000ffffc000,
  0x1ff0003fe1d3fbfffe0000003c1ff0001800ffffff80001fffffff8000000000000000ff000007fff80ffffc00000003fffe0000107f0000000003fffffe000007ffffffffffffffffc000c03000007f0dffc00cb8fff3c00060300000001fffc0000000000018003ff8000001ffffffffffffffff0000000f8fffe000000000000c000003fe000fffffffffff0003e01ffffffc0403ffc0fffc3fff,
  0x40100e00b0011a078001e00006201000000000f8000060001f8000007fff00000000000e800071e7f8000fe003fe0000238001f0001800ffff000003ffc001fc0007ffffff00000000003800207fc00079e9f83fe8ffff0f3f015c2ff000ffdfe03fffff0000001ffc3f87ffe001fffffffc00000000ffff00cf6f801fffffe00001effffc03ffff8ffffffe0000fc7b9f1fff0003f7fbfc3ffff3fff8,
  0x8080100281800007e011e030110080ffc078087e0001f801c7fe0007800fffff800000080c009140407ce1fc301ff002278010c000e78fc00ffe003c03fe1f3fc07ff0000fffffe000037e0300c3e000001843e0204c08830f8132f8fc038181c3f8000ffc0001fe33c47f81fc1fffc0003fff80000ff00f82058701fc0001ffc0183f003c301c06ff00001ff80e3421c9e00ff030b83c220f80b3e06,
  0x400c004000002010000000000040c000040001f00107000001e000000c00007f00000000000000204001000800080000600030000000200001c00203000030200008000f00001fc000000000000000000420000002040000022000820040402007000003c00000000200618018003c0020007f000000084008040002000100300000c00200000000e0001c070000040410000e08000010007808180,
  0x248301304386050060f091e0e089e3820338384000c0404e02401d0067e03f80078ff801400000830183290c0061c060d941c080fe0184c1f8e013801c081108c1c6007f000fc00183e0071ecd0231e004962101810018828e8601806618802391f04ff8f833fe041cc01801873e78003f01f8040ff8f0fe478c102c101fc00c00f05203c312c1384c01f800304c92b532b0e0c01a7c6430de04667865,
  0xc2e8094fc427f959c9c918956002000380000418f828081f3c00801618b07f044c07017c3f6e18047cd40b2251bc1ed885fc03f986773bc09fdbe20027de833ff1c070e0ee3fe063fe06f9cf7339dfe7ff7ffdfffbbff0e0f0eed04c3f000019080800c62be10010e37c0778bc47033cc387f7efff08f9ffbbf8738f183813c28f7f0fbe3cf0bf7f8dc7c12e7f9fa7ebd890b8dd6e7e3fffe7fdf5ff,
  0x12004a41020880404260494401f8061c2fc060304278071c0e0187c08160e40806206f002a00140c1800282d8000351043032788571000407780c7d23cc086ca12830089e01b810101de885000105000000000000000024180c100f0184438000042706310318e3020003c14480000020310400080607012000040860862600304801f220c80860020026200800080001040e24040010000110000210,
  0x200000000000041140000000000400000000006052003036380000120401380800038802800608040110878ae0000024004600000040002180000080411880840100006006e13085f00000000000000007000001000000010d05200000000000000000000000000000000000000000200000000000000020300503f8208060801100400941048001000004f800000000010000000000008000b,
  0x7f7d9ff3807ff8e69005f7fb3a077d7f3ac36538f3174402b112825b7dd7bc1e3e50797e3356d428ba182000bfef2601beb72de6c6cdeaf7b7c7ba17db9337ce0095a4a41d88310f4811fd723ecff7bfda0010bb4ee420096541082c0d01f656422e7cc1a6f607ffdbb2e7041063a6e2902e050f1001cee69fc029906ec51560253584c83281be04c145001f81832078162e4d1b23d3638038fb500440,
  0x1000020000009080000a1006004231820000801400000088c0160187001830087460204c0458040000e1201804188002082022004801230621448242a40000200420ed04018c03c800000000001e020005c0100000004070805004360000000008000602d1c000c0400000180000000840c2878700801212001249010941022e00002a2c000210808188252a008000020910000000000080000404,
  0x561f5e7c85144f950f5a2eec0ac08a18a556b7e24eaafb2be8cad2e78c6d42b1f325efc49ffba3d2235217ff1fdcd7ff476a97fd77fb892c5e3464fc7478aa7ddc797bdffb7bed5dffffffcfbbaccef995524e669416d6fc032fedda33ef6be02fc920b7258dbff2a74bbab26ef7109842fd72b8fe77a5172175a7cff1fffffffffefba0ddfe2f41baeaff7fffffff8ee97f7f7fffb99d4fc5107ebfff,
  0x102000a000000001240000040000801481000000084000024084100008408815012000410040001600020260004300001060a00008020010000010001904a02020200000062010490200088a23500000010030745080000002000009d796293d26d48fded24dc9d9428a34e3dfc8bbcb9295d69f84c48004000142080288530000000010402813014440212207c1fe10542a3f9cde8b24a03e110,
  0x3b20e09f383bf04ae63ffff5683015b5dc0dff0921018190c7352da9a27a694feffe9bb8098380a110001934cca60be3049d7e9fd9e0375ad9dbddb80c055600265edf9f47d15efbbca6fbbf16935fe7a82080026fc96b7b1f0f0005b3c9000fe47797ff19d40ea96b0400588100cb57ffd2addf32dc5b7fff400304a22ac2e47dc0005cc5d05009241378bed1cd75580401f2afecf002ff7f20b55bfb,
  0xc0224c40c024392bfe282c85ca208044209b0400483fff6005619492a9d7e3d9bfaff144010a0048aff0004413f9ff4948c01939a697000828e7ec00804033fff801012236c2b6946b47ff4174c84a80ffbbcdb17b9ff0809297c3faff00a09dc0811adb487240254009fffffe002d45445a70e1ba37bbff3014ad8000409fdada34374d7c03fff0360be25eb5df85e0e0b2c55c0ebc17cf0d8fcaaf])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check011000 : PLift (compress [0,0,0,full,full,0] = word011000) := ⟨by decide +kernel⟩
def block011000 : Pack := enlarge [0,0,0,full,full,0] word011000
lemma ok011000 : Valid full 0 [0,0,0,full,full,0] block011000 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) check011000

def word011001 : Pack := (667,[0x7fffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fffffff0000000000000000000000000000000000003ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x70000000fffffffff8000000000000000000000000003fff8000000000000000000fffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000,
  0xffc00008000000007fffffff800000000000000000030007fffffffffffff00000ffffe000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000,
  0x803c0007c00000007fc000007ffffffe0000000000000007ffe0000000000ffc00e0001fffffffc0000000000001fffffffffffffffff000000000000000000000000000000000001ffffffffffffe00000000,
  0x38000000003c000060000001ff000000000000000000000000000000001000000000003ff00000000001c0000000000000000ffffffff0000000000000000000000000001f800000000001ff000000,
  0x6002000c07c000007003c0001ff8000000ffffe00000c007001fc00000000e03800c001fc00000000ffff80000003ff80000000000000f0000000fffffffffff0000000000000000007ffffc00000180fff800,
  0x210000043fe0000022300000000001c0f0001ff802300080003000000001807803e000000000000fc007fff800300600000000000000c000000f0000000000ffffffff00000000007c0003f0000070fc07fc,
  0x41800c0020038180000300c0000000001308e001c06000800e01c2fffe0000162640b181c3e0000200030070007012f85ffff0000000008bfff8008ffffc00000fff00000ffff80001f63fe03cff0016ee3c783,
  0x84023e01022407804e032b805f07f0008849f01b858187c018120f801fe000034284e7c301f0003f8e0f84fc06f08071fc00fffe0000067f807c04fc003ff800f80ffe00ff807fe018d3c1f22f0f81cefb2473,
  0x200200700108b24020c60e0044000e0200000020040010000010000000008400a10f0000010060c3800000000000f001fc00000000620003003807f0000e01e0004060180000200800006010008000,
  0x21021809981800f0084413c000001f80a2181854060040043890070000f001800600330100cfc0040285b20718c080183800e0103f00120401df0c0f007870c80018010c02018060428100100001001807000,
  0x200189008d34467cca010080000b80df4a08c601c834278071f01907e1e0ffe94bf1b18201080001049f61303790cf07a4040c9f0c30c01802053e3028e3006ef040d41cfa070761fe09c01f8380fd83904fb7c,
  0x51c24d650c1250030f8fd0fa1821810a1b1349613f1c0210206460098000e00906e460824803838e34812430840204003b30010e32e3845c5801143860007890430078301c0c05d10202090484ec0e8402688e,
  0x1010500100080000200400121000000020170248030100000000000001100100010000020000040000000000000080206000c0080888a600024008b00010400422680050c02080820c000000000000000140000,
  0x7aeedfef66009bf78d8400ed2f7fffa85750e464067adcffc00c2c84d79f8cde1870014cdefea3b6db200808a4773494820a820490c005a10176000208928600000c0200033e3e5883f03becd069827ce428403,
  0xc8012604001042180c400038410624c1202836088cc0110004000064ec6b06009420a000cc0a2c12000000c4002042004330460424df0031a9b400404820022112102ca2112120da000040082920e00001a4c,
  0x4200008c0044000001400040d8005566a01101036f8fe339a4037c622e4b52a4f981dc00bd01154dbffd5ba75a8ee138f16df93bfbdffff622d803a0053c95d19b7faffbf5fbfcff7e19411a5fbfffeb11c0bff,
  0x10000008100000000002001000040010800001c4e8000001000000002041000154263c2940000ac80002f000008006000000000000820440810000000008100003000100001461661a41512102e91531,
  0x3133de7b3283afadc8338765ce942adb76c84084b5f382868b2802d81a1790194f7a0340003631f24900004dbbe5500804840320425371088812030100a40900548569634088581626b00ca065d64f47f2105eb,
  0x4042010893c401a7200181a7000800108261bfa000f410010d2812900202561e28100be00014c492407f790419bec01001014c125010a005408e854f34d7abff00200841c45ebaffc08c00703023da011ffa94])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check011001 : PLift (compress [full,0,0,full,full,0] = word011001) := ⟨by decide +kernel⟩
def block011001 : Pack := enlarge [full,0,0,full,full,0] word011001
lemma ok011001 : Valid full 0 [full,0,0,full,full,0] block011001 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) check011001

def block01100 : Pack := merge block011000 block011001
lemma ok01100 : Valid full 1 [0,0,full,full,0] block01100 := link ok011000 ok011001

def word011010 : Pack := (513,[0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000,
  0x1ffffff800000000000000000000000000000000000000000000000000001ffffffff800000000000000000000000000000000000000000000000000000000000,
  0x1e000007ffffffffffffffffc000000000000000000000000000000000001fffc00007ffffffffffffffffffffffffffffe000000000000000000000000000000,
  0x100000700000000000000003ffffff8000000000000000000000000000010003f8007ffc00000000000000000000000001fffffffffffffff800000000000000,
  0xc00000f00000000000000038000007fffff800000000000000000000000000004004003fffff800000000000000000001ffffe00000000007fffff800000000,
  0x300000080000000000000007000006000007ffffe000000000000000000000200000000000007f000000000000000000100001ffc00000006000007ff800000,
  0xc000007fffc000000000000ff000100000780001fffffe000000000000800183c03c020000000ffffffe000000000000c0001003ff800001f80007f07ffc00,
  0x100bf004060003f80000000024c0c000fff0007f001ffc001fffffff000004000423f0001f800000c000001ffffff800000bf000003e07fffc007ff800fff83f8,
  0x2b0e0001800307f000000024b8be04e0080678801003801f800000ffe01be03fbbc33fbf780078bff0001fff0007fff01f8f81ff39e7fe03fe7f067eff87bf7,
  0x8902006000c40fffc0000284a10000000004600f0278107e0000001000100000342040470000380e001800e007e008060c00c0818701c0106000000476408,
  0x8000001001c00000c003f000022000118040000000000040041fc000000000800000080000080040001c004001800000600604020245080000000c0000001204,
  0x48464f4c80300a303e020f811515cc0870201005f0880620c21e3e0f80e070700570a5c10b67c4304083e13c0d7061e0fc01038104228703201802101826450a,
  0x11670e80993e323f0002086010040b8000007c31ff0fc03ea019f9f800de414174a202048a8ffa2620f398000a0e1900d115266c081a741f20f9cb7f1445a488,
  0x2410200e06c9040801e1ef90808002206c780003804011711181340661b00800000c003801040111900a6420004006f012001800e0000080d800028080200840,
  0x1000181800010144c80413200001f00080804189e00000181503c00080800000000000000080000020009000808000040000000001800000000108021,
  0x1ff8dffb35404c1eef99fde4d6032cdf79fd7cfff4533bdac0540014fffb3bfbea64bdbb6727238cb4c4946010001fff7f60a81198dd34010f7c7bd8e47496037,
  0x200008a000000140000803d820002500020488200222000018408f203e4a04040000406c0001300000401218c225801716001020d80002d88001018800010080,
  0x1c220250161afc01525492133810bbeed5bffa2102a04405af8f7eefdbdfe6efe9ae4bd0ac88c8bfc3f3ffe02f1ff840c0bbf7ff275618beffcb4fffdf2909bff,
  0x8001010000000001204000402b001100000810000002600000000000a02008c05518000245064c003142bd5b5f4d08f6c40c080000d8020034824782b9a7e37,
  0x151bd10a000064838074902c00004082a50a00ca144109014fa40012c7040120401f8081151004004600044624822b522400200100002502460250400d800347,
  0x4002c4aa521a004ea060b01444100000a11004fe98c2c6222a52f0004d92513980045000abdb34b1a498a95a1a00298a000fe636a4986508380033f02e9dd8])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check011010 : PLift (compress [0,full,0,full,full,0] = word011010) := ⟨by decide +kernel⟩
def block011010 : Pack := enlarge [0,full,0,full,full,0] word011010
lemma ok011010 : Valid full 0 [0,full,0,full,full,0] block011010 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) check011010

def word011011 : Pack := (483,[0x7ffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff80000000000000000000000000000007fffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000,
  0x40007fffff00000000000000000000000007ff800000000003fffffffffffffffffffff00000000000000000000000000000000000000000000000000,
  0x3000400000fffffffc000000000000000004007ffff0000003ffff00000000000000000ffffffffffffffffffffffffffffffe0000000000000000000,
  0xc00000000e0000003fffe000000000000020078000fc000000000ff000000000000000fffffffff0000000000000000000001fffffffff8000000000,
  0x180000000001fc00000000000000040000380000000000f00000000000000800000000ffff8000000000000000018000000007fe0000000,
  0x220000000007f00003f00003ffffffe000010003000007ff830000000ffffff0000000070000000000007ffffffff0000000007ff0000007c1fffffe0,
  0x10020000000000000080003e000001fc0000000c000040070c000000c00000fff800000f00000008000600000000ffc000000400fff800031ff00018,
  0x803f8000070e00020401021f80001838000066bc083380483f00c08bf8000fe07f000e8ffe0000ff807ffff0000f83ffc0017f0f807c07bff8ff006,
  0x24050400014c9c0000000c180780000240080000000006004008020020600001040f8040c01000040401e000fc0084300380030000040000906c0f94,
  0x20003c008000300102000000078000020040000000001000a0401040018000000007004300e000300041800030042080000000c0600200000120040,
  0x180803800a200f0081c03818447e06018030000004020c201c3088018070080e20000200e01f000c3e2070000e021060078000281831e404c018c20,
  0x5196002378010628c00001266700719d1140000143e38c4f3000000e00414f0401188080201090c0003010400e0c007040376008b45621d2200480b19,
  0x50010c4601000b8c9b01810034e6282e00800000041029a400e00240428c008806470100800be0201800e0001e10c1c005c80100d13205003100e0,
  0x42400080000800040c0100400300000000002000000000000000400400000002001000001000110800200b20000000800000004000,
  0x7ffffffe7fd0adf35f777fc544ba81f07fffffdc2fdff9f0cd31fd77f07696f3947ffff90a874c1828cd0901c9f0d00b93ee1fa74221ce19ce38ef3e7,
  0x44826001002542060800020a12009700210020200000001ab2510000022109082a000040a1500e98000b108a014018d6a0400028488002002209,
  0x800020011200301a8189e000a010009da1eedabd9316c0bbbca560afd297d9d6f865771f55bf7ef9706808804a777ecff7bffcabfffbbfb70131d0fb,
  0x104030000000000040000100800000113000004923004000191029a8270006b1990002000000000042420500002008000114100440c8f8862507,
  0x469808080000090000600100000040224a80000049800004400004000000000c00128000000000000000000400008010840040000800000020001006,
  0x280010808404c0000026ca14c128504080080006000850004000000000100230000000000214340120212120200002410800000000070004400c18])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check011011 : PLift (compress [full,full,0,full,full,0] = word011011) := ⟨by decide +kernel⟩
def block011011 : Pack := enlarge [full,full,0,full,full,0] word011011
lemma ok011011 : Valid full 0 [full,full,0,full,full,0] block011011 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) check011011

def block01101 : Pack := merge block011010 block011011
lemma ok01101 : Valid full 1 [full,0,full,full,0] block01101 := link ok011010 ok011011

def block0110 : Pack := merge block01100 block01101
lemma ok0110 : Valid full 2 [0,full,full,0] block0110 := link ok01100 ok01101

def word011100 : Pack := (195,[0x7fffffffffffffffffffffffff00000000000000000000000,
  0x7f800000000000000000000000ffe00000000000000000000,
  0x7c0000000000000000000000001fff00000000000000000,
  0x3c000000000000000000000801e00ffff8000000000000,
  0x40033ffffc00000000000000007819c0ff007fffff8000000,
  0x200003fe0000000000000000000000c04000007800000,
  0x409c000201ffff800000000046002080203fc00047ff800,
  0x7c38dbf00001ffc07fffffff00a5e63f803fb83fe037f87ff,
  0x3030000001c180007fc00000007b9518fe9f673e1f6fc77f0,
  0xa0b270f80206038603fc000e00342b661fe0081c0ff36f0c,
  0x4000001158041c0038000000000010000630100080000,
  0x206090cc7bc0062203bc07f81c942a6f0d2198ce2e90298eb,
  0x4800a001200000522380000084240801009881c0800808b,
  0xb164818649e91f1a1582607d300198468d9e10009046049c,
  0x10000425c082509004211801a00000000000000200000000,
  0x4680273116040a8e00001804a562000000000461144204400,
  0x210200400c00025cf7a000000000606800c040000003,
  0x11349806a0fff353e89165634719ffd7c2747348213df9a54,
  0x8104058800040404000090285ac073170007d4bff9d7b32,
  0x7f8f61ebdd7a00009fce7adfff29c1c938cb4033db881a7ff,
  0x4c400000202083f8000802dff84200000000802420207965])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check011100 : PLift (compress [0,0,full,full,full,0] = word011100) := ⟨by decide +kernel⟩
def block011100 : Pack := enlarge [0,0,full,full,full,0] word011100
lemma ok011100 : Valid full 0 [0,0,full,full,full,0] block011100 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) check011100

def word011101 : Pack := (221,[0x1ffffffffffffffffffc000000000000000000000000000000000000,
  0x1f000000000000000003ffe000000000000000000000000000000000,
  0xc00000000000000000001000000000000000000000000000000000,
  0x3fe000000000000003800fffffffffffffffc00000000000000000,
  0x201fffc00000000000780fffffff000000003fffffffffe0000000,
  0x3000000000000000000000fe00000000000000001c000000,
  0x100010000ffff8000000070800000001ff00003fff00000003fffe00,
  0x1800000c0007fffe0000d00000008000fffe3000ffe00013ff01fe,
  0x1408002a00078001024427f0000061f0fe010c00e01e0003c0f1c1,
  0x8b17fc05e0047e018002900ff0009c0c81fca3e09e11f01e3fed3d,
  0x8000000001c00418000000408080000000100001801000800200020,
  0x460c603801300007c79210b070ff81b0b4082481450c987c1101202,
  0x42a2003050ac039e0e1a10204c40040c27801400408804600880192,
  0x120181c0dac1ba0412141840c03386262004609603212f2128440248,
  0x200000000000000000210000000000000000000,
  0x1bc4793c7224710009ced6202000440004000001ca000408a4028c05,
  0x205000200040000000308037000000084000002000a0000000,
  0x48200800aa00200985c982a0bf2b72353bf27052b7478e64ae8,
  0x1000000002040006a00200200008000400b8d6509bc7193417,
  0xf15ca48a00005d73dbe68f04155480c0094ae80002ad6df5c0101ff,
  0x1c22005017fd808807d01010000910151080140410000200000fe00])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check011101 : PLift (compress [full,0,full,full,full,0] = word011101) := ⟨by decide +kernel⟩
def block011101 : Pack := enlarge [full,0,full,full,full,0] word011101
lemma ok011101 : Valid full 0 [full,0,full,full,full,0] block011101 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) check011101

def block01110 : Pack := merge block011100 block011101
lemma ok01110 : Valid full 1 [0,full,full,full,0] block01110 := link ok011100 ok011101

def word011110 : Pack := (243,[0x7ffffffffffffffffffffffffffff80000000000000000000000000000000,
  0x780000000000000000000000000007ffc0000000000000000000000000000,
  0x70000000000000000000000000004003ff80000000000000000000000000,
  0xfe00000000000000000000000000003c07fffe000000000000000000000,
  0x1fffe00000000000000000000030002070001fffffe000000000000000,
  0x1fff0000000000000000000000000c000000001ff0000000000000,
  0x800000000fffffffc00000000000e000003e01c0000100fffffffc00000,
  0x6061f801c00fe000003fffffffc0001fa1f681fe3fff00fcffffc003ffff8,
  0x400000030081f80003fc000000002983985fff1bfc0f1fbffe03fc3ffc04,
  0x105000000806107800003f00003c0004400830012000c800801c3832003c2,
  0x40000000006002000c00000000000000100000000006003040180020,
  0x42adc3c12fe40845f01820ffc023c563867e488e503e06e4181ee03e7831f,
  0x200000070904010017803c300200430000000c483800040410000044210,
  0xb0233a010900300ee0040230e01b00003410060860624021200800022080,
  0x200380000800009c010008111600000000000000000000100020001008,
  0x1d1c0654805240b215c40c0069be1fb45c08040001c0991000c005a900803,
  0x100000400100000040008000f00180014000000002010000080010000810,
  0x2603293b74a1ea019b020092344120002bf3c7528d15268f4361d24cb74ed,
  0x8884460000152c408102008008cfeac0a820014089ff41202b3ffc0956f,
  0x7854588aca0000080028f74902fcd81dc00000aa3243483b000000438afe7,
  0x16020d22240010450c6200000101a14000002008c04489454010])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check011110 : PLift (compress [0,full,full,full,full,0] = word011110) := ⟨by decide +kernel⟩
def block011110 : Pack := enlarge [0,full,full,full,full,0] word011110
lemma ok011110 : Valid full 0 [0,full,full,full,full,0] block011110 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) check011110

def word011111 : Pack := (0,[0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check011111 : PLift (compress [full,full,full,full,full,0] = word011111) := ⟨by decide +kernel⟩
def block011111 : Pack := enlarge [full,full,full,full,full,0] word011111
lemma ok011111 : Valid full 0 [full,full,full,full,full,0] block011111 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) check011111

def block01111 : Pack := merge block011110 block011111
lemma ok01111 : Valid full 1 [full,full,full,full,0] block01111 := link ok011110 ok011111

def block0111 : Pack := merge block01110 block01111
lemma ok0111 : Valid full 2 [full,full,full,0] block0111 := link ok01110 ok01111

def block011 : Pack := merge block0110 block0111
lemma ok011 : Valid full 3 [full,full,0] block011 := link ok0110 ok0111

def block01 : Pack := merge block010 block011
lemma ok01 : Valid full 4 [full,0] block01 := link ok010 ok011

def block0 : Pack := merge block00 block01
lemma ok0 : Valid full 5 [0] block0 := link ok00 ok01

def word100000 : Pack := (212,[0xfffffffffffffffffffffffffffffffffffffffffffffc0000000,
  0xfffe0000000000000000000000000000000000000000000000000,
  0xc001ffffffffffffffe000000000000000000000000003fff0000,
  0xb801fffffffffc00001ffffffffffffffffffc00000003ff8ffff,
  0x1c00000000200001ffe000000000000000300000003004f800,
  0x10000000000000000e00000000000000,
  0x3fe000000100001000ffff0000000000001fc000008028700,
  0x400001f000000c0000c00c000ffff00000000003fffc040040fc,
  0x66003018e000013e000200bc00e000fff00000103c0022bc0e7fb,
  0xf7f03f1c9fe001fffe03c1b380ff80f80ff002f83ff83fff7f7ff,
  0x90188c4501f8021811d30627c1040070c0f00862307100000000,
  0xcc44223e00701960e0cc0b628c20c003c8f95dc2e6ac20f0880,
  0x9be02e2e01c4000011fe94bff127e06830ef2efc3f7dcd3fdeff,
  0x200361010e002f841ee0061402891921f835cf03d819c00000000,
  0x200000011800001000000011000410000024000000000200000,
  0xfffe9091fef3bffffffb92ad581083ffffffdffd3c997dffffd77,
  0x981ed6fbe9c67e426c9fffcdcf67ff16e3a6bb6084c8dfcbfdaee,
  0x1c000008f6e0488c43c54af027529543b95028104800000208,
  0x464800000060903b67200000004000800040001074222a3d82943,
  0xf7f7290d05218bf6df60173000ed8bfd7ef36fbf7f7f770413515,
  0x1bfe0f6613ffd4c9b3e06b02b53ffe4abddd7cefcbfffd7ff3fbf])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check100000 : PLift (compress [0,0,0,0,0,full] = word100000) := ⟨by decide +kernel⟩
def block100000 : Pack := enlarge [0,0,0,0,0,full] word100000
lemma ok100000 : Valid full 0 [0,0,0,0,0,full] block100000 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) check100000

def word100001 : Pack := (727,[0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7c000000000003ffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000007e000000003fffffffffffffffffffffff80000000000000000000000000000000000000000000000000000,
  0x73fffffe000003fffffffffffffc0000007ffffffffffffffffffffffffffffffffffffffffffffc00000000000000079fffff0003ffffffffffffffffff800007fffffffffffffffffffffffffffffffffffffffffffffc000000,
  0x3e00001000003ffc000000000020000007ffffffffc000000000000000000000000000000000003ffc0000000000000000000f003fffffffe00000000007ffe07ffffffffffffffffffffffff8000000000000000000003fffff0,
  0x800000000000000000000000004000000003ff8000000000000000000000000000000000003fc0000000000010000000000000000000000000000000060000000000000000000000007e00000000000000000000000000,
  0x1ffc007e0000003fff00000001e000003f00000002007fffff000000000000000000000000000000303ffffe0000000f00000ff800000001ff800000000001c1ffc00000000000000000000001fffffffff80000000003fffe0f,
  0x2000100000000000000000000000000fff00000007fe000fffffff800000000000000000003c000380001fff0000000000000000000000000000000000000003fc000000000000000000001c000000007ffffc0000000010f,
  0x10040c000000000fe0000001c000000800c000100701e00ff000007fffffc00000000000000000007f001c00c0008e0000e03c0000001007ffc0000600107e03e3ffffffff80000000000713ffffc0007fe003ffc03f800c8,
  0x4f1f81f0fdbfc3003f80c1fe0001dbff802078038003fc6f91c0f0fff007fe0003ffffffe0000002383fbfeff1fffbf77f9ff8effe3fff0001fc7f83ff807ff9ff183dbffffe0007fffff000007fbfff83fe07e1f83f83e3ffe0ff,
  0xc040c0203020f0207021c1f80023c0701847027e00030c49308cc00f0401e003fe00001ff800013408660f00300308041c0411003e00ff80834043c07c1c06208720700001f007c0000ffe000c60004301871007a06312041da6,
  0x202020000c000c100c0120000302304c4400826180e00014280030088200180381ff001807c00083e611088c0c00c80203c0008021c0807060a002200203808000000ff00108063f800801f0401c0020806080005000cc039200,
  0x187ba800aa300000000099f7e0012f7e320440004002126c046f0e0efbe1d7824100e01f873e00380940d00b2a060cf75fffddfd1120f84cdfbc63bc638040f81781c80001cc05207f8ff9ef7ed38003f9ff9dffd87bfc037f3f,
  0x32a4041782541ecfcc4f9c65079efc1cafc5b3fc513ad180132b000985e0100f7831f89c0464b9fbcbf541bc6d85ecb20000028040c8de463b30033c731973bf146042278c000fe020406c001f8102601840006bc4041401e24b08,
  0xc000210000000000000000000000000099df400000206000000011804f008847f13e7b584000000024a000000000030000000000000000000000000000000000000000700003012010800011002a1400000000088000000,
  0x7d4397d7fffffd330332fadfee7cbfffff8b00058e6c1981009700846214cdebf57c72f8ef7aee7f7c1fee7752711ffff0ff2fff7d001121860a5bfdd3dcfe7f7b44d1504e00a2999048550604aa20fc55061841222fff77fc64f1,
  0x29520a031b41ac02caab46328df3049a8be32cf068dfacd9addc5373585826124c474f17ca175ff4c7d29845b6dedfe9f0328320038021196e1f90b00ce78040da18dfd871f800f80f27f0e6d782980b2c5e7817bbd35ebc00e451,
  0x90000088080001002190c0040818002200000020000d90a00002801240800000280000148030000203400a0000000110000440c569800068c0bbfc9360062480401c41750081402ddbb94404a9835b41e55c00409000b04,
  0x540140000000000000000000000000000200000000000000000080800400000060180a20048004018000003009e84c7ab40000000000000000000000008900022b37782ad68b613266000e25e44a8800002fab769d90c0,
  0x5ea5040081d5df694000260840caf4831304d9191131040002209560b1043e682cae2b45a0d855ffeec1c39001d7fff2402000f06eca8a0521004009465034ac3da026a100aad1384582a08e1000248141000262092684005001fa,
  0x408f87e2e2ae41435d5090432354b6574980006a68c7fa6e043209ff7fb4211939295ab75a9e29c116eb80afe2b715dafc5ff079c3777aad6e5ad56bdaf8fdbe81f8000965e20c7fbfd9f79e9ffc116bebff9acfed9f9fc2fbe37])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check100001 : PLift (compress [full,0,0,0,0,full] = word100001) := ⟨by decide +kernel⟩
def block100001 : Pack := enlarge [full,0,0,0,0,full] word100001
lemma ok100001 : Valid full 0 [full,0,0,0,0,full] block100001 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) check100001

def block10000 : Pack := merge block100000 block100001
lemma ok10000 : Valid full 1 [0,0,0,0,full] block10000 := link ok100000 ok100001

def word100010 : Pack := (502,[0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000,
  0x3fffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000,
  0x3f0000fffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffe00000000,
  0xc000ffffffffff0000000000000000000001fffffffffffffffffffffffffffc000000000000000000000000000000013ffffffffc0000000001fffffc00,
  0xc000000000f000000000000000000001ff00000000000000000000000003fff800000000000000000000000000003e00000003fff0000001fe000380,
  0x80000000000000000000000fc0000000000000000000000000007fe000000000000000000000000000000000000000000000000000000,
  0x3c003ff800000007ffff8000000000000001e083fffff8000000000000000003c00401ffffffffffffc000000000000001fe000000000ffffc0101fc037e,
  0x7c000000000007c000000000000000003fc0007fff000000000000000000001ff80000000003ffffffe0000000001000000000000030000038078,
  0x203bc0380720000007c00043fffc000000000118fff3f807ff8fffffff800000023807e1fe7fffc000003ffff001fff801bff9ffff83ffcffe02f9fffffbff,
  0x200000180000000000020003c0000000001002000400000e00000040000000240001004000380000380008010004008100ff8003000f0102c080000040,
  0x18a018270087e000843fc031e0003fffc0000084018be3f60069e000003fff800193c010e1be0027e00027800780e003803884c06040f000c0c10440006224,
  0x6561680e0171f806b303f231f033f803fe0004f60441781c0411ffe007f807fc01b23889001e01f9ff0107c04789fc37e64423c58788f38203cbe79801481,
  0xc2000000000040000820809c800000201e00020000000000540000003c60603002f000004000345c0e066004441006f0403600047400301dfd278563fd7f,
  0x150184d496489c3c58a61e7c42e338401f81fe6bd007906120229fc1c00050580f693f4608391e07130dc813c2330c300c040900020a4ee412320020120012,
  0x1000004507200000000006004701e11c000080000001c105c39b82208470000080000049f803aca000000024308420000020424000000000002400000,
  0x3fffff0249a8ab2fb849d18fffffff7fd97fffb40c285b5c133fe3a5e7dbdf9cffffffff67fe9fe323bbe7ce3f8fffffffc201fbf7cffdf7ffefffe7df7fff,
  0xcd6fcdfdd206cb1a00208c111aa00e205e3dffff7e2ebbded6627e5f55273bfc4cbeff5d636058856fc57dbdfe38efbb423f210fbc00301ffd1bbe7fcdff,
  0x80000000461500000058624002298401b20114014810080090001600263208000044081010400105880161210400a81000010180208000000010288000,
  0x2b3e7b2800212180e7d58d03a91cd18761ec08002090000ca381011329808985a09641bab784e9c8ecf052aadadce3d957ffe094f911bb5be888fe5a8dbf89,
  0x3f01ff5002400000f4c75a7400b440ddd2eb6e000000000265a808c60c80548057e5d83e0280450240113997fbffeebd0c880000000357c68003500c000280,
  0x3383ff9ff013ae780040dcfb2efb6d6000000a5e800002408f3efbbeffc000000000b22bdfef6c00000001176f601de4ebafc00096754ee01b47c07])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check100010 : PLift (compress [0,full,0,0,0,full] = word100010) := ⟨by decide +kernel⟩
def block100010 : Pack := enlarge [0,full,0,0,0,full] word100010
lemma ok100010 : Valid full 0 [0,full,0,0,0,full] block100010 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) check100010

def word100011 : Pack := (147,[0x7fffffffffffffffffffe0000000000000000,
  0x7fe000000000000000001ff00000000000000,
  0x601ffff0000000000000100ffff8000000000,
  0x1e1fe00ffffffffc00001e0ffc07fffff8000,
  0x18000f800000038000000e03c7fff807ff8,
  0x70000000400000000000000000000,
  0x11c61e0c0f8000033fe009f1803c0007c7fe7,
  0xf780000301c00000000000000006,
  0x10191000c4700000c130dc84207ffe7ffe18,
  0x800000200008000000085017023800424000,
  0x48008c842a47802220842202910780202194,
  0x440120924780090400048002071201009,
  0xa000400000000012b00018000010147,
  0x6214771b793ab771d496200fcfc9c69c00c62,
  0x2000000800526c886c200000000000110000,
  0x7febbbf4d00df97ff6ebfff07ffd60c9beffc,
  0x5c7f0227b7db44adf97df05794f81579593ef,
  0x100000000004000000a1b80802400822,
  0x1e000000000080209214ff000063bfaef699,
  0x2020005000200014001fe0000040080008010,
  0xecf000009bfc03e0a00024200000e0001])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check100011 : PLift (compress [full,full,0,0,0,full] = word100011) := ⟨by decide +kernel⟩
def block100011 : Pack := enlarge [full,full,0,0,0,full] word100011
lemma ok100011 : Valid full 0 [full,full,0,0,0,full] block100011 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) check100011

def block10001 : Pack := merge block100010 block100011
lemma ok10001 : Valid full 1 [full,0,0,0,full] block10001 := link ok100010 ok100011

def block1000 : Pack := merge block10000 block10001
lemma ok1000 : Valid full 2 [0,0,0,full] block1000 := link ok10000 ok10001

def word100100 : Pack := (916,[0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000,
  0xfffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff800000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffff80000000000000000000000000000000000000000000000000000000000000,
  0xffff80000007fff800000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000001fc7fffc000007fffffffffffffffffffffffffffffffffffffffffffffffffe00000000000,
  0xf0007f800007c007f0000000000000ffffffffffffffffc000000000000000000000000000000000000000000000000000000007fffffffffffffe0000000000000000000000000000000000001827fc03fff807ffffffffffffffffffffffffff000000000000000000000001fffff800000,
  0x80000000000000003fffe0000000000000000000000000000000000000000000000000000400000000000001ffc0000000000000000000000000000000000000000000000700000000000000000000000000fffc0000000000000000000000000000000,
  0x7fff80000000000000001ffffffffffffffffe000000000000000000000000000000000003ff800000000000003ffffffffffffffffffc0000000000000000000000000000ffffc0000000000000000000000003fffffffffe0000000001ff0007ffffc,
  0x800007f00003c000ff0000000000000007fffe000000000001ffff8000000000001fffffffffe00000000000000000000000000007fe000000001003ffffe00000000000003ffffffffffe000041802000007c000003f8000000000000000000080038000000001ffffffffc000ff87fff83,
  0x4000040c00003c00c0ff000000000600000001c00000020001e0007fffe00000001ffc0000001fffffffff800000000000000000000100000000080380001ff800000000003fe000000001f00171401c3c00427fe003f7ffffff80000000000007fc37ffffc0001ffff80003dc0e007fc062,
  0x8b807078bf043fbe0fee0fffff00001e00780003e000003ffc19ff07fe01ffff0001c03ffc0001ffff000007fffffffe00000003e0700fffe00001ff3fff01fc7ffffffc0003f1ffff00001cff8efff3fffff7ffe1fc38ffff0007fffffe000000ffff7fffc3fffdfff07ff83bfeff77fffff,
  0x42700c244003200182010f0000f00011f807f8131ffe0000038180e60181f800fc00383003f0010000e00007ffc00001ffc000021c0e08001fe000000780f9837f000003fc000de000fe0002e0400300003c08000183047000c007c00001ff00000020e000238003000870060121908803810,
  0x10c6a0230f0800571d0ccffc0cff888044607039fc1f03f80607019007187e0f3f1063e020f80fc001ffe07803fc001e03ffc05036dd7f81f1ff9fce6788672f0fffe0383ff8b9c00e1ff931c6888fd3323fbbc1872c248003fc63ff001c0fffcf8181c001b7f8080067e05e69f0eff027cf,
  0x4300020080000000000080200e04010621000040000000434408d0c14e00000f093520000840c3801e01c4003030011c30030000000f84001000408004640848e001e37bc2011300ddf0400020480e88000340054f8000002004380f013eff82e738d3e007fe7b78047de7e0190dfee3fbd,
  0x202885010c4ed0606838b070180dc7e4c38084dc9c318f9820a20008202c4610c28600c901067c206081e1f8702e0e01820e02f4db893407d8cfe72080001265809e019af7300680f8030fec1b00008000938482060001240010313700c000007300800398006100040102011004484098408,
  0x38000000000380000000c140100000000000000004804300000001000000e00e8c000e085b81a501119a24c0109f85109f1c80000004224ae14000000000000410004028040528401880082a040000000000000000003002c0008083120e00000000044009000620009800000000000000,
  0xfefc5ffdff790b52950ffe7b27ba3f023118622202006440100004241c902111284c800000003705386c9c51ae1ca006fccd0c3fbcd69a463cee1e3f59c30997be39e104c00d40408702003fe7d3b001a6fe7c791229401300080a04082e01900d1006281a000844130081181fe0f10014040,
  0x14d613910a684e4001842042aaaab7cba7f443a8312d37531e374620aafa1dc9344e298098636201a44ad67009bbffe02925cabd12e1f3319241ca3b517202000636dc590038220c7390466975d3200e8c000351862de19cf09330828ebc109e6f8445963194487600c3c17be412032000000,
  0x94d8aafbbac0000000000000000000005784d6d184005ba1213812403d941effb3e8000920014949ac000000000000000000000004004a482d84090000000000000000003704ce12f841e448ed595b0000000000000000b90040c800000000000,
  0x1006a8ee3b80187d003532343f27a001802090000001022880800000001100c0010000200080290021002010501006a00806c002436c068273518966cabc95a2504bab02dedb82921245133c6fdbe697769683c58105ec2adefe800f126df259c5a5408077e04ae992ea4148feb369d45377,
  0xffbdb5fffffff4bffefffb95ff75ef3448893864608ecbc06dc02189440422b78bb20a453f701f2e0fe46e8873c0c75ee7d25d7aed926d9fe3b2f7c3c0057cad898877fcfd5efeefff3fb7ffffefffd27ddfdefa689008a15bc49be553da8b02f303ee210ee807fc47fb82ba1e64fff8fdeff,
  0x38000159000082270058cdd55d900000000054556058dc7e09b520302c8625536005b6dbec8408502000e80c652bf0372b7d0430000b8c010624d821cb60053430e6f1ef411371cfefac0382041345804b188a1c68008374145da37d7766fa42db9c4e1fdb39bac541eef721f007b2a9bf])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check100100 : PLift (compress [0,0,full,0,0,full] = word100100) := ⟨by decide +kernel⟩
def block100100 : Pack := enlarge [0,0,full,0,0,full] word100100
lemma ok100100 : Valid full 0 [0,0,full,0,0,full] block100100 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) check100100

def word100101 : Pack := (391,[0x7fffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000,
  0x7ff000000000000000000000000000000000000000007fffffe00000000000000000000000000000000000000000000000,
  0xffffffe00000000000000000000000000000000000000001ffe00000000000000000000000000000000000000000000,
  0x7c0ffe0001fffffffffffffffffffffffe00000000007fffe01fc1fffffffffffffffffffffffffffffffffff000000000,
  0x7200010001ffc000000000000000000001f8000000007fc01fd83fffffffffffffffe00000000000000000000fffffff80,
  0x3ffff0000000000000000007000000000000000000000000000000001fe000000000000000000000000000,
  0x1c000000ffffff8000000000180ffffff800000000001ff800000000000001fffffffffffe000000fffff007f,
  0x1800000003e00000f800007fe0000000000f800007c0030000000007fc000000000001fc0000000001ffc00000000f87c,
  0x60000000003800007c000701fffc00000007e00003e00010060100603c0000000000183fffe000001c03f00e00000000,
  0x9dfe0ffe031b7ff0f63f806e1fc03f80047ffdff07f5c3fdf3ffff85e33fffe00001fdfffc01fffff1be3efcffffcf7ff,
  0x818c0110844000800070119820207010080100c4002000080200711820001fc001004003c1c000080180021f0028860,
  0x40400380c000380c0000080044103c4e034400e0330010e0c1118008001800183fe0e20000313f00060020c000f030713,
  0x400000000018040b00387e0de00013ffe4000198fec013d8001c08681004000030119b33e32e20f001b1b80000800007c,
  0x432307371e860a30649800702002f18098ff36214e82908000481c0028cb00014080e40020008b80800484081800f16888,
  0x800000000004000000070180030ecfafc280000600000010000000000307e002360c0000000000c400001400000000000,
  0x32faffceff40200c1004480801298c23038a0da02003aac07be6a66104203100100020409100004078c000dbfdc48cd000,
  0x22009504ca64014ab2d2004c820c18444200092c009980e0a264c240064408f08a5f23e2c001e40ae6667437b0004d1606,
  0x100040011610000000000000000000007bc804cc6439c0000000000000114c021000002880,
  0x100000000000000020040000000000011000c611006f4a7fa0013d000481ba1c96000009ef5573bfe002b5e7372a0703,
  0x51f14aa1b69b582101052a3300d7361008eb2051da17941265ea361000142a2e0c048500048800a11584e47f72a2b0fdc9,
  0xc04205b60008497400891806e0000082405d202b5ec00058011488a800bd757f1eb7aed425428140b2bb900c0595703b7])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check100101 : PLift (compress [full,0,full,0,0,full] = word100101) := ⟨by decide +kernel⟩
def block100101 : Pack := enlarge [full,0,full,0,0,full] word100101
lemma ok100101 : Valid full 0 [full,0,full,0,0,full] block100101 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) check100101

def block10010 : Pack := merge block100100 block100101
lemma ok10010 : Valid full 1 [0,full,0,0,full] block10010 := link ok100100 ok100101

def word100110 : Pack := (435,[0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000,
  0x7ffffe0000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000,
  0x1ffffffffffff0000000000000000000000000000000000000000000000000000000007fffffff00000000000000000000000000,
  0x780001800000000000ffffffffffffffffffffe000000000000000000000000000000000001f8000000fffffffffffffffff800000000,
  0x7c0000000000ff0000000000000000001fffffe00000000000000000000000000000077fff000fffffe000000000007fffc0000,
  0xff80000000000000000000001ffff8000000000000000000000000000000000000001ff000000000000020000,
  0x80007ffffff8000000001ff000000007fffffffffffffff000000000000000000fc000000fffffff007ffc1fff8,
  0x3ff00000000000078000007fff80000000000000007fffc00000000000fffffff80000000fc000000000fc00000ff80001ffc7,
  0x780010000fff0000000e047e00007800700000000001fc007e003ff000000000fe00000701c7c00830e3ffc1fcffffc00ff7f83ffe24,
  0x60000000800000004000001e00004000c000000c00002000100000e0000000001c000000000200e2c020001808380380c060003e022,
  0x4010006380400fe00038182711f0003e0430001e0380101e040f03801ffe00000003e0004800c1e050219003040406007820986201180,
  0x40fe098703c0e1ff02687100dcfc071028ff001ce780c19e208f060d801ffe00f031f803787a11e0a914e02c3322183f680865d90f59,
  0x400000000000000000000000000040100100800000000000000000000000020044049008010009d9,
  0x324c10166e23c81e0cde560cc22f2001873fcc112a67030199008e7c9300e01f80101c7e246218990c885f81808111000410010b40010,
  0x29030c800000011d0a0100000000130de068238001dec0000000001300f99e0f6088937103d0000000000070200000380108000000000,
  0x5ffaff6d9dfbbdf1ef0128800108d28a54061a6cf7d4faf778d64f1a12e4d988f0c8c269e838fff7f7f6894136d08026247e54ef2c086,
  0x20da015b12208297b545faa8b4b8607b819de8b421e2845194694844042054f6262bc7ff2b166f3d7cc589e1f1d9d70f1d00bd884df,
  0xa000000000104a14151400023000000000000000000000010181400400000000022aec00000000000000040000,
  0xd97af4800cd7660f100a98000000892180022a65118bdffee29b083289a17625d65648a939de5440373207e7f7e4228b2e7fff4f3f6f,
  0x72fd7636a704d1485b4012000002040008144453088f656ab8631405215245ab03ffe5bfdee00abbfdf010140800000000032b02e7227,
  0x80000002a7240000017651680000faafa000000000000000a4ef2f2af5b00000000de000000000000000002edddb00000000038])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check100110 : PLift (compress [0,full,full,0,0,full] = word100110) := ⟨by decide +kernel⟩
def block100110 : Pack := enlarge [0,full,full,0,0,full] word100110
lemma ok100110 : Valid full 0 [0,full,full,0,0,full] block100110 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) check100110

def word100111 : Pack := (164,[0xfffffffffffffffffff0000000000000000000000,
  0xc0000000000000000008000000000000000000000,
  0x7000000000000000000000,
  0xbfffffffffe00000000ffffffffffffffffc00000,
  0x3c000000001f80000000fffffffe00000003ffc00,
  0x0,
  0x3fffc0000007fffc00080000001ffffff02003fe,
  0x300000000003f8000000000000000f000000,
  0x238000f80000700000607ff80001ff800009f03c0,
  0x4000040010080020044007e001c07f00c508231,
  0x1038000200080700180220041f002040e02487128,
  0x8060001f00604f804001c0200e010201c1244806,
  0x100010c000086000800000000080082b000004,
  0x5a64c2c0c3056065b7c1938110990610100220480,
  0xa0a6bbe000000000000000000000000800000,
  0xe500113804dbdb13cb7f0074de56014c494dffffb,
  0x84817f502cb1908f42df8a4ba9be0cbb3ffa3acdf,
  0x200000000000120040c0000000000400,
  0x100808000e8e58c03064986362b386e705dfb7f,
  0x40000000000020003db0000000000000000001001,
  0xa0407516001200000000000004001000000000])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check100111 : PLift (compress [full,full,full,0,0,full] = word100111) := ⟨by decide +kernel⟩
def block100111 : Pack := enlarge [full,full,full,0,0,full] word100111
lemma ok100111 : Valid full 0 [full,full,full,0,0,full] block100111 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) check100111

def block10011 : Pack := merge block100110 block100111
lemma ok10011 : Valid full 1 [full,full,0,0,full] block10011 := link ok100110 ok100111

def block1001 : Pack := merge block10010 block10011
lemma ok1001 : Valid full 2 [full,0,0,full] block1001 := link ok10010 ok10011

def block100 : Pack := merge block1000 block1001
lemma ok100 : Valid full 3 [0,0,full] block100 := link ok1000 ok1001

def word101000 : Pack := (698,[0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000,
  0x3ffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000,
  0x3f0000000001ffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3fffffffc000000000000000000000000,
  0x20fffe000001fffff00000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000033f0000003fffffffffffffffffffe0000,
  0xe001000001e0000c0000000000000000000000007fffffffffffc0000000000000000000000000000000000000007ffffffffffe0000000000000000000000000000000000003cff80003ffffffffffe000000001ff80,
  0x10000000000000030000000000000000000000000000000000003f00000000000000000000000000000000000000000000000001fff00000000000000000000000000000000000000000200000000001c000000000040,
  0x800f000001fc000fff8000000000000000000007ff00000000000ffffffffffc0000000000000000000000000007f8000000001000fffffffffffff8000000000000000000082007c001ff0000000013ffe00001e03e,
  0x600080000003e000007fffe0000000000000000000ffff8000030fe000000003ffffff800000000000000000000007fe0000000800fe000000000007fffffffffffc0000000010003fc000c000000000001fff80183d,
  0x1c007c000000000c0060001ffff800000000000000e0007c00020c1ffe000003fe00007ffffff0000000000000000601e000001c0081ff8000000007ffe000000003f80000260c063823f0ffff00001bf01ffe719679,
  0x208701843f011c3003bc05e001fc007fff000000006001e0003f0020b1c01f8000381f0007ff8000fffff800000000601811fc0001fe0f1c07ff8000007f81ffc00000387f800dd3307fff988b000ffc01fcf1fc10f5dff,
  0x3840000002080023001e0000006000f80000001c001e0020c00000200060002000c000004000f00007fc00000010060103800000001200007800004000003c000004007800080c10400040e00803802000000000000,
  0x1000000038c0d1058200f001f183c0500087ffe000030001801ce018281c185fc01c18b807c03f000f800703fff8000f4180f27f00610001c78007ff803c418003ff803278078017eb8c3840a21807c240c2fde304ca303,
  0xe5d3dfa34fe0bce4002cb1dec623c0e00c7f81fe05ef118603f1c1f0e13107f3c1314f7e4203ffcee6006f3f007f85895f1ff78f810e4c3047c77fe7e20607e3fffff8fe47fffffafdffff6fef7ce33fffffffffffefff,
  0x12002010201e021090020001a113221000400181fa08081860222000108861ce300822c101820c0007c000b8f060706004c0800c6001028b24007017d80180102007e41070460000200000000000000201000008000000,
  0x400000000000000800030404100000000100118c000240001083400380061020001384c00081c080000000000000000000224080020000408000010000c310000000000000040000100000000000000,
  0x3ffbff7ffffe0081bf7fbee207fffff9ffbe07f7ff914e7659f0f3c454a679508ac245404b3dcee3fffe7bcfee7e3fffbe7fee873fdffabfef23eef0c3d05621e30061fffffeffc0fdfb67f938e43d8e4e4ec2185fffffe,
  0x810a42a05b800c2a410088180088b11f020c3038c41794078880b170404ad020c4028866821091f084160b47877b6c0912080e62608e2412091006c3100661850fc588bf238d100100000643593a0217e038a027f26880,
  0x52098064a00bf80004db58156285ce59b2ce5b08a405140084c28bf1e3ab7fc420013010f41a9100502255c16d8400080155d404986c7919bd49eb832d1418e317400821002c07001103400f7019b8092f00a800000,
  0x14000000e112000004fbc800014ec5923d1c29b12680000000400000000000000000001002860080400aa800002c10016a8200a8896b431048c60002840a82ab659aa42245946a20c0a40281010891440400049512b9220,
  0x27e6c397db2f64303dcd3334aea01da6abf05d7bf7a002aaab034de1504902a4212deb0a98cbc235149dd95d2bb9eba36ff75fbbfabf75a69e4cbb375cffbfcfdc55aefdbfdbfcc05022cfc8054ae2fcca0410400141fd7,
  0x1b080cf44ede1f545204516e7600004e576bfeece986100006c53e4b22000481d7c0977dfd40014f23a7bf3c97dadf38800e355f7e37b5c011bfd89fbf8599f6af2fdbd49befb7df3fddbdc6d2315fffb7f17e2fefe65cf])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check101000 : PLift (compress [0,0,0,full,0,full] = word101000) := ⟨by decide +kernel⟩
def block101000 : Pack := enlarge [0,0,0,full,0,full] word101000
lemma ok101000 : Valid full 0 [0,0,0,full,0,full] block101000 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) check101000

def word101001 : Pack := (285,[0x1fffffffffffffffffffffffffffffffffff800000000000000000000000000000000000,
  0x1fe0000000000000000000000000000000007fffc0000000000000000000000000000000,
  0x101ffffe000000000000000000000000000060003ffff000000000000000000000000000,
  0xf9e0001fffffffffffffffffff8000000001ffc3c000ffffffffffffffffffff0000000,
  0xe018001ffc00000000000000007e00000001c03a3fe0ffffffffff0000000000ffffe00,
  0x3f80000000000000001e0000000000000000000000000fc000000000000000,
  0x1d0780000007ff000000000000401fc000003005001ce00000000003ff000000fffc1f8,
  0x1e000780fffc000000003c183ff800080000001e000000000000fff80000031f6,
  0xc07000000440f003ff00000000073807000020e00299ffe0000083f0c00780c00290d,
  0x191074c110383308fc300ffe00021142704c73e03be1f11e01ff0006308ff0678fe009ef,
  0x100000800000082080801c004088008080010001000000100e0010083001400180010,
  0x80201e2603c0610407c13c010008678608002009005900f8d804e060c84200070600,
  0xa200fe80014c2710eff401a3800cff8ff36ffddd01f6e0e080f7efc0f3ffdff31fdfff,
  0x640cb186516a0c00b8000385c41c22150248400000e000000060800084804218000b000,
  0x20000003c0003000130226b3e0000c0002000800000000900006000010000040000000,
  0x1d6f3ffe00c88010047cc995cb7eff14867ff057cff6fc201d05011007002237baf0488d,
  0xa0020908002340000b54e0258240015018001448090e4484234d094208b8b70844400,
  0x21440010080000220000430920000000428005e0a0092000efb4e701588614ab652,
  0x8200000191a0680000017273181203380000014a10201,
  0x225ed8b2504054acb0048880dbf6cf3f8fdc08382a41102222a0890090e01242c00392f,
  0x10d010460a7b980134c112727080130c2b82a17c717b66094cdd736fc0157ed8d37fc6f2])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check101001 : PLift (compress [full,0,0,full,0,full] = word101001) := ⟨by decide +kernel⟩
def block101001 : Pack := enlarge [full,0,0,full,0,full] word101001
lemma ok101001 : Valid full 0 [full,0,0,full,0,full] block101001 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) check101001

def block10100 : Pack := merge block101000 block101001
lemma ok10100 : Valid full 1 [0,0,full,0,full] block10100 := link ok101000 ok101001

def word101010 : Pack := (215,[0x7fffffffffffffffffffffffffffffffffffffffff800000000000,
  0x7ff000000000000000000000000000000000000000600000000000,
  0x700ffffffffff000000000000000000000000000005fffffe00000,
  0x80e000000000fffffffffffffff800000000000003800001ffe00,
  0x1c00000000f800000000000007e0000000000001700001e01f0,
  0x6000000000000001e00000000000000000000000,
  0x6003ff00000081fff0000000000401fffff80000000ffe00101ef,
  0x8000fc000001e00ffe0000000001f00007ffc0000001c00f00c,
  0x418030082000007dc0fe1ff8000001d8f0007f83e07ffc131fffff,
  0x1000040020001806000020000800000000000000800800,
  0x40800020110810401c00010040400400018000200410002,
  0x5450f8207800140886003f03fe001008bc0306397108180dcc600,
  0x8408840004003802001100730101e0208380012162063ece1ff8f,
  0x22b307038e0000304710c008001e6800c780286906800000020000,
  0x4000020780000000c23800c0900003037041080000000000000,
  0x7ffae07d7d7ffe8a1e1afe77f3fffeff2667871fffef7f7ff22ffa,
  0x68800040278d828100a0488b008423010c8a5669a410fe3a9510,
  0x10000dd2166020140008200284009042da848040020009200045,
  0x550074b00185d04400420100444183ed100551acac5bcc430c60fd,
  0x3ab15222a0a9700000a5401c21227f6030007bed69c50817041030,
  0x609d01fdab0016b000483dcff8000cdfb80001388b7a0e10a03])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check101010 : PLift (compress [0,full,0,full,0,full] = word101010) := ⟨by decide +kernel⟩
def block101010 : Pack := enlarge [0,full,0,full,0,full] word101010
lemma ok101010 : Valid full 0 [0,full,0,full,0,full] block101010 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) check101010

def word101011 : Pack := (121,[0x1ffffffffffffffffffffff00000000,
  0x1f000000000000000000000c0000000,
  0xffff8000000000000000030000000,
  0x18e0007fffffffe00000000bffffffc,
  0x7c0000001ffc000000fff0002,
  0x300000000038000000008000,
  0x180000fc000018007f80048007e01,
  0x30000000000600000001c0,
  0x84000200f0000400601c02fe07d33,
  0x20000800c0000000003014106020,
  0x4180404083c003000000c00080008,
  0x700030003c00e05f00200000204,
  0x140008000208300012005a0c00083cc,
  0x23446380c400390819e20b03061000,
  0x200360000000000000000,
  0x1fffffe701bfceffffa0ffff6df88bf,
  0x8082995231228c85f10500f09586dd,
  0x408080001000000000012a1942,
  0x50000000001000628698c408614433,
  0x301010000408001048425f00000000,
  0x29280d4045420000383100002000])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check101011 : PLift (compress [full,full,0,full,0,full] = word101011) := ⟨by decide +kernel⟩
def block101011 : Pack := enlarge [full,full,0,full,0,full] word101011
lemma ok101011 : Valid full 0 [full,full,0,full,0,full] block101011 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) check101011

def block10101 : Pack := merge block101010 block101011
lemma ok10101 : Valid full 1 [full,0,full,0,full] block10101 := link ok101010 ok101011

def block1010 : Pack := merge block10100 block10101
lemma ok1010 : Valid full 2 [0,full,0,full] block1010 := link ok10100 ok10101

def word101100 : Pack := (195,[0x7fffffffffffffffffffffffffffffffffffffff800000000,
  0x7ffc000000000000000000000000000000000000400000000,
  0x3fe0000000000000000000000000000000000200000000,
  0x400201ffffff00000000000000000000000000001e0000000,
  0x200001e00000ffffffc00000000000000000000079fffe000,
  0x1000000000003ff0000000000000000000040000000,
  0x10ff800fe0000000fffffffffc00000000003f001ffc,
  0x18000080000001ff80000ffc0000003ffffc0000000ff9fe3,
  0x401e00c0400000000000803c00000000003e000410f01c18,
  0x7e11c13e38081c0603e0703bffe003f00031e0027e8c1fdf,
  0x4200404030000000c02001c000c00000001a0000000,
  0x31082319a70300c1f21f0381f003c20bfc291f014963e020,
  0xa120c042c01004011c08240812380603041081e90bf3f7,
  0x7090406059922c03188820251c600340100cc88f800100000,
  0x26400000001810002c001444000000000,
  0x7fffff812769defba4461f559054b840000bf233e168c0a00,
  0x46098801850802108400048344845802252323004020122,
  0x40043f002519800000000000265994089e880514001,
  0xa05ae000000129ca3679c586a0eded503403651607e5e88c,
  0x7dfc7400b2dbc740c6db620240b36b9fa7ffefffe123ea6df,
  0x280036480620004938f1a825ab45abdcf80dec9e900757f])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check101100 : PLift (compress [0,0,full,full,0,full] = word101100) := ⟨by decide +kernel⟩
def block101100 : Pack := enlarge [0,0,full,full,0,full] word101100
lemma ok101100 : Valid full 0 [0,0,full,full,0,full] block101100 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) check101100

def word101101 : Pack := (101,[0x1fffffffffffffffff80000000,
  0x1c000000000000000070000000,
  0x0,
  0x3ffffe000000000004ffffc00,
  0x1e00000000002ff803f0,
  0x2000001800000000000000000,
  0x1e000187fffff00000007e38e,
  0x180000400000ff0000001c00,
  0x6000020000000800e061009,
  0x39580117ff800f0e071f7ffff,
  0x4000000700081c00000000,
  0x13c061800f8840209c90364,
  0x11786380060084421100008c00,
  0x880100c810063070884280000,
  0x8a60000000004000000000,
  0x1e020579a4e71728fff200609b,
  0x4821c0000006000182000090,
  0x10004380800,
  0x4000002109c1800261904c27f,
  0x1c079423c85240fffff0803043,
  0x204a840329a9100000530524])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check101101 : PLift (compress [full,0,full,full,0,full] = word101101) := ⟨by decide +kernel⟩
def block101101 : Pack := enlarge [full,0,full,full,0,full] word101101
lemma ok101101 : Valid full 0 [full,0,full,full,0,full] block101101 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) check101101

def block10110 : Pack := merge block101100 block101101
lemma ok10110 : Valid full 1 [0,full,full,0,full] block10110 := link ok101100 ok101101

def word101110 : Pack := (144,[0xfffffffffffffffffffffffffffffffc0000,
  0xc00000000000000000000000000000000000,
  0x3fe000000000000000000000000000000000,
  0x201ffff8000000000000000000000003fe00,
  0x1c0007ffe000000000000000000003e1f0,
  0x20000001fc00000000000000000000000,
  0x1800400003ffffffe0000000000001d0e,
  0x20000001ffffffc000000209,
  0x1000600000101f800001fc00003800039df5,
  0x300080070000003c0000000001000,
  0x81110000004000e00000038002780000000,
  0x70c8f84f8030049ff818207c0047e026b8a,
  0x800840010010000000400000100020a,
  0x480606073c0ae20e06041023c1260c00040,
  0x800006500000000018100000000018200000,
  0xfffb51ab4fbfc996877e38b133ffe5fd6475,
  0x20c210280602410400582000ab0945b1462c,
  0x500140000000000000048000088010,
  0x4a648406a82014ca548f146d42401a3eb9b7,
  0xd020210110fde2202224cfdaddffb2dc00c1,
  0x1000a98000000110982000000008f440002])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check101110 : PLift (compress [0,full,full,full,0,full] = word101110) := ⟨by decide +kernel⟩
def block101110 : Pack := enlarge [0,full,full,full,0,full] word101110
lemma ok101110 : Valid full 0 [0,full,full,full,0,full] block101110 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) check101110

def word101111 : Pack := (0,[0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check101111 : PLift (compress [full,full,full,full,0,full] = word101111) := ⟨by decide +kernel⟩
def block101111 : Pack := enlarge [full,full,full,full,0,full] word101111
lemma ok101111 : Valid full 0 [full,full,full,full,0,full] block101111 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) check101111

def block10111 : Pack := merge block101110 block101111
lemma ok10111 : Valid full 1 [full,full,full,0,full] block10111 := link ok101110 ok101111

def block1011 : Pack := merge block10110 block10111
lemma ok1011 : Valid full 2 [full,full,0,full] block1011 := link ok10110 ok10111

def block101 : Pack := merge block1010 block1011
lemma ok101 : Valid full 3 [full,0,full] block101 := link ok1010 ok1011

def block10 : Pack := merge block100 block101
lemma ok10 : Valid full 4 [0,full] block10 := link ok100 ok101

def word110000 : Pack := (754,[0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fc000000000003fffffffffffffffffffffffc00000000000000000000000000000000000000000000000000001fffff00000000001ffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000,
  0x383ff8000000003fffffff80000000000000003fffffffffffffffffff0000000000000000000000000000000001ff000ffffffffc01ffffffffffffffffffffffffffff000000000000007ffffffffffffffffffffffffffffffffc00000,
  0x4000000002000000060000000000000003f000000000000000000ffffe0000000000000000000000000000000000c0000000381fff0000000000000000000000000fffff0000000007ffffffffffff800000000000000000003c0000,
  0x20000000000000000100000000000000000c0000000000000000000001fffe00000000000000000000000000000020000000000000e0000000000000000000000000000000000000000000000000007ffe0000000000000000000000,
  0x100000000180000000e00000000000000003fe000000000000000000000001fffffffc000000000000000000000018000000040000180000000000000000000000000000f800000007f000000000000001fffffe000000000003ff00,
  0x3c00ffc0000007f8000001fffc000000000020301fe0000000000000c00010001fc000003ffffffffffffe0000000000780000003e00007ffff00000000000000000000000007ffff80000e00000000004001c00001ffffffffc033ffff,
  0x243303f83f0000170780000d8003ffc000000038efd81ffffff8000000bf001f801c3ffc003ffffc00000001fc01c0f00ff7ffff83ffe00f7ffe0ffffffffffe00000000fffc0f7ff807e07cfffffffc0007ff9bffff1fffffc003ffbfeff,
  0x220808420fc0000004000404003803ff800001800001fc00007ff000020c00040123803803f0003fff80001c3f0388c0007c00060301c0e70000ffff0000001ffe00000e0000c7c060610009fe00003e003c003e0001f80003c0200380e0,
  0x704210820028f43f00023f00783807fc00069026103e000700ff80103c003e0986037020fe038007fc01330c060301403800100902008e01cf800f000001801ffc001f0300c005c40f62401800021e0038441000c0600033010006118,
  0x1fc8c9218c7ff0048b70fc1960f26707c7c3ff810fa10e21fe00fcf87ccebbdc71f67de28f98f1e07f07c3fcaeee3548f02c06006a40d1f801c038400cffc0007f9f03f890faffa3e3b9de9b3e07fc0199f404330ff0b05e0028faf2f5fdf,
  0x10c680720e3ee0804800000188016e620238046100589018004f3c6420033a27d03a113ec54890278f7338283f1affffffb3fff7f6f1f818821f02008e03e00707efbe60002ebb3d7f9bff7d9df03c3f7e73e7c9feef87dff37fdfb6ffbf,
  0x10000610da191dd2006803ffa47d8dc13e187e602c58648071c28ab03bffcf7f8bec43fc5bc244990088087c5c1a4020c000818000842044011c0410001001f14c1002174ce5d20b387a618c0120c3300018018048090411f0c8040fc1800,
  0x200000000cb0000000380000000001000400000010018010000040200000000000000080000000000026000000000000000700400000000000028008821002048810000000000000000000000028005800000940442290802c08000000,
  0x2cd717cd73d29ae16214c27e970ffba7af947195cb56c3dde93a6a65873cceab2dc01cddd22e0d9f40ce0c136c9e00f7ba007870cbffc8238c1a03880476008f1c064409fffda44c0806400006bff12d500b3d0243828d80e695206c80020,
  0x28cc00010000208549ceb310404902058d162d11420081c10da45307664846e900800088050001042424210a48d30000069a250c6c000d33c09222570005184c4b4020cd0000b00000000001b4a43819616c0260024228409715b57800004,
  0x33c12c30155c206baa9a1a66c89504aff3fc1e4e06016d2b005db75d72c4592ed432c37c10ec49211b74c152e0000047953cb9c80a2f066e39114eb57fffe02b5ffff0a975002b9716dcc2002aefc2ed8a3fd287f602b49c25f57c3596,
  0x480012805040000010554000002400881008000010810620059000088000000000014000000203001004081200000522000000a83520000000000c3d3029428810010a0b358018000079a000000000400004000011001040400000010243,
  0x133196fefffc3ff030014ce61b9434fa70e99aee001a762e3e7b2c39b921d132cf60807470fff27fcff8dcb7ff7edbbff804c02591be6044100d4402b62843b794a34e17652d005d5eeef7804350556e8a3ad1806009078220c80aa5c8069,
  0x340e8000c2fe74898033c0049b00018506fc7ca10a7a80006cd950add0331c4f633ea03afc11268bf7bfffe93e5ff0d51878e97340017983364f82d7189ee52a3e9bd7a00027fb4e799bfb308490cd2fff1ceefb4b5f2961b6fff9c7efff])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check110000 : PLift (compress [0,0,0,0,full,full] = word110000) := ⟨by decide +kernel⟩
def block110000 : Pack := enlarge [0,0,0,0,full,full] word110000
lemma ok110000 : Valid full 0 [0,0,0,0,full,full] block110000 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) check110000

def word110001 : Pack := (491,[0x7ffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fffff800000000000000000000003fffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7800007fffffc00000000000000003fff80000000000000003ffffffffffffffffffffffffffff000000000000000000000000000000000000000000000,
  0x6780007c00003fffffe00000000003ff87ffffffff00000003fffffffffffffffffffff0000000fffffffffffffffffffffffffffffffffffff00000000,
  0x470000200000000001f80000000000007f0000000fff00003ffff00000000000000000ffff000fffffffffffc0000000000000000000000000fffe0000,
  0x200000007f00000000000000000000000000000000000000000000000000000000000000000003ffffffe00000000000000000000018000,
  0xf0041e0001c00000000fffe000000000e000000000ffc000000fe0000000000000000000f80fc00000000000000001fffffffc0000000000ff007fe0,
  0x200f000000013e0001800ff81ff00000001f80000000003f0000000000000000000000000000003fffc0000000000001ffc00003fffffc000000f07fdc,
  0x381fc0101fe00040804100fb00060d07fc00f80f83038000c1ffffffc00000000f00084083ff03f00003fff8001fc3ff803ffe003fff0c0ef7c33,
  0x14c8804102002181806207030f8e6f06002870200840e62804000f9fe00003ff0000000c00e780380020ff003e00780183200403c01c03f00e20817b33,
  0x24061881828040611104f218490081100400180030018623f000401c000300ff000003e05207040e1080c001e0070062d803c038120208091c1c02c8,
  0x11080e004637010311080c288846480600820603606001440800c003803c000e0c0fc00821e3870c001084030001840e0000400300001c1efc5bb42c186,
  0xc04002c821a0001800440f83d8dd84178c3df02c0bcfc30a02679bff800030838000003846830da0fe08210427dc19c3073b260bfd0c071200a7cc,
  0x5a31339b77c7d5e095feff93fe034c4208a8a0202010f00115001e110023873f8c8737efdff0fb840e2460007900350320400c08485f538822c47fb9c71,
  0x80010000000000efe00000140000000000009c1c000000000000000000000000000000000000000000100a6000000000006a620000000542100000000,
  0x2cf7e103bd88acd0eac7fb006b22b5217f74109818dfbcbac0ce39884102648140448716d91c70000003eb941fdc29e0e003959ce3180a03238000f0031,
  0x240000002002008a59a422000010040180501800020020000000211884105049a0a0ecd080101602299c0255d4010988e0000100c0008f5011600000004,
  0x20179001534c00000057820e01000005b16975f710700135a9570026c93fc4fbfffff537d05fd5556c100aecaafa57b54b1f9dc03420c09b04570946c,
  0x500000000000000000204000000ed0bd40800000000000000000000000000000000004015000000000000000000000020042a8040003,
  0x4a50f0aa0accc065263b8100032ff85278008408212fd003fe440c00104082a0565212ab4ca02900820181200004000000008000058b402a2d800bf001b,
  0x118f0ec4c031632000400c7d94dd02bca00a0366cf00076c0c13c2660a04095231394970226f8f38000034ebbc63d6bf4ab462e71ce6f5c55c3ff00eb8e])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check110001 : PLift (compress [full,0,0,0,full,full] = word110001) := ⟨by decide +kernel⟩
def block110001 : Pack := enlarge [full,0,0,0,full,full] word110001
lemma ok110001 : Valid full 0 [full,0,0,0,full,full] block110001 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) check110001

def block11000 : Pack := merge block110000 block110001
lemma ok11000 : Valid full 1 [0,0,0,full,full] block11000 := link ok110000 ok110001

def word110010 : Pack := (216,[0xfffffffffffffffffffffffff00000000000000000000000000000,
  0xff80000000000000000000000fffe0000000000000000000000000,
  0xc07fffe000000000000000000ffe1fffffffffffffffff80000000,
  0x1ffe000000000000000e001ffffffc00000000007fffff00,
  0x70001f01fffc0000000000000010000003ff000000007c000080,
  0x3f800000000000000000000000000000003000000,
  0x2008000000000007fe0000000001c800000000fff8000000ff8078,
  0x7f0008000000601ffffe0000007f80000000007ff0000007847,
  0x3f06001041f803f7c1fff01c0de1f7e7ff03feffc7fcfc63ffffff,
  0x100000000000000001000000000000040000000004000040000000,
  0x9880831060001b0e00e1380100e1200c300e032020010c04426,
  0xc8e04f062c81e38c089c019ff38f090980f8e11f3981c38c3807d9,
  0x4800000be0000097e130deff00080000004001028430338046675,
  0x8a5030e508759e624400c0404808018b00209c0881383004a21b80,
  0x4c04000000000008000000000007000000000000000050000,
  0x75bff4dbc1fffff9eb6b7f7f677ff4506803dbcec6f70cff52f9b7,
  0x44b5629f86415908021e29ea32441078071c030048e78bff00b001,
  0x30008200220144294402080800022a456b4140001083e026b8008,
  0x20000300408a60940000120015f7e0008d4a63a55000ed8100004a,
  0x9b429160111eac3001a5d63008ba600000012c00861c7400000986,
  0x80f203e0000003e000005f0000807bbfc00733800d3809d0638])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check110010 : PLift (compress [0,full,0,0,full,full] = word110010) := ⟨by decide +kernel⟩
def block110010 : Pack := enlarge [0,full,0,0,full,full] word110010
lemma ok110010 : Valid full 0 [0,full,0,0,full,full] block110010 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) check110010

def word110011 : Pack := (158,[0x3ffffffffffffe00000000000000000000000000,
  0x38000000000001ffc00000000000000000000000,
  0x7fe0000000000003ffffffe0000000000000000,
  0x701fffc000001fe3ffffff1ffffffffffffc000,
  0x100030000000000000001ffffe00000003c00,
  0x100000000000,
  0xfff000002000000100000ff8000003fc,
  0xe00000000000000000007ff000002,
  0x6e0f800c00901e1bfff8009ffc01fc7f0ff3bff,
  0x100000000000000000000200,
  0x1006003c04c0100c007804c03800340c008101,
  0x210885c303023808038006003807802802fc80c0,
  0x100063303281b41d40400000040400030f00c000,
  0x2dcf008b817e2b82223045cf23235818e0e03c3a,
  0x104c00000000000000000000000000030000,
  0x1ab65824ecf1c777c00e79be8298e70000023fb5,
  0x1025a03e00c1140e4149a7721456f4029b986404,
  0x2000000200040082510ee01a928955503542a,
  0x80048000021c000000048400240001403d5,
  0x28400001000e4a80800000000000000020400803,
  0x1807d01710fe0014928a10000001e8002dc048])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check110011 : PLift (compress [full,full,0,0,full,full] = word110011) := ⟨by decide +kernel⟩
def block110011 : Pack := enlarge [full,full,0,0,full,full] word110011
lemma ok110011 : Valid full 0 [full,full,0,0,full,full] block110011 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) check110011

def block11001 : Pack := merge block110010 block110011
lemma ok11001 : Valid full 1 [full,0,0,full,full] block11001 := link ok110010 ok110011

def block1100 : Pack := merge block11000 block11001
lemma ok1100 : Valid full 2 [0,0,full,full] block1100 := link ok11000 ok11001

def word110100 : Pack := (265,[0x1ffffffffffffffffffffffffe00000000000000000000000000000000000000000,
  0x1ffff000000000000000000001fffffff8000000000000000000000000000000000,
  0xfff80000000000000000000000007ffffff000000000000000000000000000,
  0x180000007fffffffc000000001ffffe007e00000ffffffffffffffffffffe000000,
  0x4000000600000003fc0000001c0001e001ff800ffffffffffe0000000001fff800,
  0x10000000000000000000000000000000000000000000000000000000000,
  0xc000000203ff0000000000000000000f0000000001ffc00000000007f8,
  0x3f00e0063e000001f3e0ffe00380001f00007e00ffff800001c03fff0001ffe7f7,
  0x20809f0121ff0000021000181b7f019c6180410eff807fc001fe3fe0fe01f0078e,
  0x1187810000100f8018908c00600f0f01a5e6079f8c040002001bd201081e188174d,
  0x8400408490c0078000c438118000080018182480203c601c000000084010070030,
  0x112f73efb4c38e67f6bff278564cef767a7ff9f7118239803f863dc06b1ef6efefb,
  0x4000e001a4000000000000020dce41e0001601005a00220000d21f091c0490f0,
  0xe1a4a85002428442f433847af522040014070246060106110631018007c251e800,
  0x103e001120040086420000000000000000000011828600bf5f0000000000,
  0x4d0a4d00c0000010081f5002080021b00114e1a000000848600e40000088000008,
  0x24106c8380800000042088600060080250542c410741040110d18004000,
  0x3aff26dc54002d7de000000000000000b3b5efddde002b6dfe7e516806,
  0x2010709001159a002800080000001efabda81f008000100094200202001aa05af,
  0x1fffff3fc80093bc7b402dbfffdf338ffd8ef7eda408c10ed0a0904e0f6e6bfb907,
  0x1f00280400000c016d7bada0155a008021081000002226b08480825a36001a51])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check110100 : PLift (compress [0,0,full,0,full,full] = word110100) := ⟨by decide +kernel⟩
def block110100 : Pack := enlarge [0,0,full,0,full,full] word110100
lemma ok110100 : Valid full 0 [0,0,full,0,full,full] block110100 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) check110100

def word110101 : Pack := (289,[0x1fffffffffffffffffe000000000000000000000000000000000000000000000000000000,
  0x1e00000000000000001fffffe000000000000000000000000000000000000000000000000,
  0x1ffc000000000000000000000000000000000000000000000,
  0x1ffffffff000000001ffffe1ff3fffffffffffffffffffffffffffffffffffffffff8000,
  0xc00000001800010003fffffffe0000000000000000000000000000000007c00,
  0x18000000030000000000000000000000001ff80000000000000000000000000000000000,
  0x780000008fff0000000000000380000000007fffffc0000000000000000000000000300,
  0x70000000000fff0000000000000000000000000003fffffffffc0000000000000000f0,
  0x64fc00000c00c00c07000000037f000001807ffe003ffe0000003ffffffc00000004288,
  0x104083e0006200b00390ff80dfce40fe00017c7801fc3c01fff8003f000003ffff000234f,
  0x1a401c0001800e0040800010000081f8004007010303818007c000fc00038000f001024,
  0x19002203e0987c098b60607dae38a04007c03380c0f2c06040043c2003f0027e00cf07f1b,
  0xc1303d31000600443c450722000503000000a44b801a25838033b3ce3ef80410028c0000,
  0x7a01c001ebfdf61fcaa084b013d8801843c858026884004070086c0120c7d78f08638cf2,
  0x8cd000000002004000000000000000000000000000000000200004000880d20000,
  0x2080000014313122000020040c40608602200200104000000c0001000000000063090004,
  0x11102890002000000000208a0000d00122b00140c001024a02180010b30254408c8000,
  0x810160000011400000000001d02dfbe0000000011071232d7c88886ec126b37f8cf0,
  0x242000080000010124e000238432400012404380000000000504500085144007b0f,
  0x1e84e4ac627401fefeffaf8df55c00200109d480002048aa815c40435c301b8ab3d23d0ff,
  0x410000a400010010900200005208c400090a1004004809080020018400090142501])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check110101 : PLift (compress [full,0,full,0,full,full] = word110101) := ⟨by decide +kernel⟩
def block110101 : Pack := enlarge [full,0,full,0,full,full] word110101
lemma ok110101 : Valid full 0 [full,0,full,0,full,full] block110101 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) check110101

def block11010 : Pack := merge block110100 block110101
lemma ok11010 : Valid full 1 [0,full,0,full,full] block11010 := link ok110100 ok110101

def word110110 : Pack := (182,[0x3ffffffffffffffffff800000000000000000000000000,
  0x3f000000000000000007c0000000000000000000000000,
  0xfe00000000000000003fffe000000000000000000000,
  0x1fff80000000000063fc01fffffffffffffff800000,
  0x10007e0000000000000001fffff00000000007e0000,
  0x1800000000000000000000e000000000000000,
  0xc00007ffc000000000000000001ff800000001c000,
  0x3ffffe0000000000000007fffe00003ff8,
  0x20e0b00416003e000007bc381fffc0dfe7ff81ff7dffc7,
  0x80000002180010000001000001000000000003000,
  0x1000070301c00078008000070c00300814007100810c20,
  0xc9f46fae93f1107f1797bf6e3c02fa71b806ee0e2c33e,
  0x218000200046004000000020082000405810800210,
  0x2584875dc18c8818d002700821806448a3007c81800c9,
  0x100800000000000000000000000000000006000000,
  0x3b24000006d6c4206ab4c02d69071108600c000057a880,
  0x1200080248004426006c040349da0c82a0cb8020010,
  0x4000000011040000000488c0000513004f28004d,
  0x506940822831208100bd0bfe04260023080800567d737,
  0x3ff2092778406ffabf9fc11bb00102400045b3011c3def,
  0x802900109000000f808400000001100000032804002])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check110110 : PLift (compress [0,full,full,0,full,full] = word110110) := ⟨by decide +kernel⟩
def block110110 : Pack := enlarge [0,full,full,0,full,full] word110110
lemma ok110110 : Valid full 0 [0,full,full,0,full,full] block110110 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) check110110

def word110111 : Pack := (0,[0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check110111 : PLift (compress [full,full,full,0,full,full] = word110111) := ⟨by decide +kernel⟩
def block110111 : Pack := enlarge [full,full,full,0,full,full] word110111
lemma ok110111 : Valid full 0 [full,full,full,0,full,full] block110111 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) check110111

def block11011 : Pack := merge block110110 block110111
lemma ok11011 : Valid full 1 [full,full,0,full,full] block11011 := link ok110110 ok110111

def block1101 : Pack := merge block11010 block11011
lemma ok1101 : Valid full 2 [full,0,full,full] block1101 := link ok11010 ok11011

def block110 : Pack := merge block1100 block1101
lemma ok110 : Valid full 3 [0,full,full] block110 := link ok1100 ok1101

def word111000 : Pack := (306,[0x3ffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000,
  0x3fff000000000000000000000000000000000003fffffc0000000000000000000000000000000,
  0xfffffffff000000000000000000000000003e00003ffffffffffffff80000000000000000,
  0x2000000000000fffffffc00000000000000000021fffc3800000000000007fffffffffffff000,
  0x800000000f0000003fff00000000000000001000307ffc00000000007ffff000000000e00,
  0x8000000000fe000000000000000000000000000000000000000e00000000000,
  0x180078000000007f0000000001ffffff800000000c00000003e000000000700001ffff00001f0,
  0x78007ff80000040c000200001f000007fff800002000e00001fffff80000e00018000f800def,
  0x604600780000f0bf801000810ff00040007f0019fc3a7e031ff8007fc06fe00d7fe0c7f8d9e,
  0x810007000c00207f0e00608e0c007f0040f101800040029007007030011e0060000604018,
  0x8000e000081040c100000103000080008800000000000000f0000800000000100002044,
  0x241c2470741e00242c30a0f0916080f00070784286638031f1ee000e4e271891c0900c01c4a23,
  0x3f12000868010302407e31ff68d80ccc7e4c20b6ef7fed818069e7ff891ff71e3b9f1ff9bf7f7,
  0x6818060490e8050308488c060463238003076c001000000c001001008080410040880721000,
  0x89000808000000000000a006a04000000010000000000000000002008023000000,
  0x1bc5fbef8660579b48a49fefdc0ffef1f981f7e170023e6f7d519ec0e84001e98436f1cca401e,
  0x1105025446000386000a040048012400230400090000480004008000004c020001283f000,
  0x26f706d3daf7f07f06022001973333bf802e9e0c125edf8cbc1578bda5dec421ffadff3053fe1,
  0x6000012200801001040000000000019000114000105a63a00000766500000000408000919,
  0x11af8808b9092900bd09df576a0094449397d9f9e08064b6040acb6b1bfb8aa254030006c860e,
  0x81b0030018fb000405142303af0011e0e7d881eada5c18192e6211617bfb016fa40265b5b2e1])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check111000 : PLift (compress [0,0,0,full,full,full] = word111000) := ⟨by decide +kernel⟩
def block111000 : Pack := enlarge [0,0,0,full,full,full] word111000
lemma ok111000 : Valid full 0 [0,0,0,full,full,full] block111000 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)) check111000

def word111001 : Pack := (330,[0x3fffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000,
  0x3e00000000000000000000000000001ffffffc000000000000000000000000000000000000000000000,
  0x21fffffe000000000000000000000010000003fffffffe0000000000000000000000000000000000000,
  0x1000001ffffffff800000000000000fffff83fffffc01fffffffffffffffffffffffffffffffc00000,
  0x10000001800000007ff800000000000e00000000000201fffffffff80000000000000000000003f0000,
  0x700000000007c00000000000000000000000000000000007fff000000000000000000000000,
  0xc8000000800000000003fff80000001800040000001010000000000000fffe0000000000000020f800,
  0x7800000000000007fff8000000000000000000000000000000c001fffffe000000000007f0,
  0x1400000467f000040003c0060007008600023fe0000c1fff8000007f00ff81ffe001fffe00003ef708,
  0x3c00010800fe00300403c05e000f9058001201e001b08007f80007080b071801801e001fe00108888,
  0x30000010001c00800003c018008400400000018000040000600000400840000700180101f8000060,
  0x280fe0020408138078380000070000003e0490107030c3c0401f800038040c4000c10700c187004817,
  0x800818084f860000442220011ee4407bfff4cc016f0080203810780eff420a7e1ffe1fe1b1f7c006ff,
  0x678607c08041c262039c1332811a26000100020008a66200064c040104202001000000002c40293100,
  0x2158000000000000000000800000000000000000000000000000000000900004000000,
  0x3d6719f3d02310c9dbfc7fef840dfffd0004b49cc84cf251f21a37748020190208030f44c1a289f2008,
  0x41140101040820260008200080520020200108424000101102c4802301101010ac80601232c10004,
  0x2442e000000050010100980030002151d8c2a7bfe5f00804410b8555020e08e41a009a25596737f7,
  0x20000000008000000108000803000000000884800000000014800000004204000084c802,
  0x32112a18030d886a790d44047f54fbf04040b2040000a202282282220000001054200200e4e091a0549,
  0x888686208027108482805082a20000a8234d4321111c041489499928808668229470933c08640dab7])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check111001 : PLift (compress [full,0,0,full,full,full] = word111001) := ⟨by decide +kernel⟩
def block111001 : Pack := enlarge [full,0,0,full,full,full] word111001
lemma ok111001 : Valid full 0 [full,0,0,full,full,full] block111001 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) (Or.inr rfl)) check111001

def block11100 : Pack := merge block111000 block111001
lemma ok11100 : Valid full 1 [0,0,full,full,full] block11100 := link ok111000 ok111001

def word111010 : Pack := (150,[0x3fffffffffffffffffffffff00000000000000,
  0x3e0000000000000000000000f0000000000000,
  0x21fffc0000000000000000008fffc000000000,
  0x10003ffffe00000000000007f803ffffff800,
  0x3f80000700,
  0x200001800000000000000000040000000,
  0xc001000007ffff000000000060003f0000e0,
  0x8000000000fffe000000000000ff001e,
  0xa002fc0017f000fc01e000ef7f3ffefce7ff,
  0x20000000,
  0x10000200000f000200180000000000000000,
  0x114fc171f00000f881f187e00cf8e01182dc01,
  0xc28300f8f870cc461c157df50809001e3f8dd,
  0x2060000004880330028883002000808000000,
  0x402000000000200000000000000000,
  0x3eb13e833e7c7baf1a1f7c1ff00747c45d87bf,
  0x8000800896000061104021c10044440133010,
  0x48400008240014882010203039a0a080a6a,
  0x1048400000220004000088085e6100000720,
  0x3600202824180000a67ea861a0100080240106,
  0x14bd51453819558000057e705a980370078c1])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check111010 : PLift (compress [0,full,0,full,full,full] = word111010) := ⟨by decide +kernel⟩
def block111010 : Pack := enlarge [0,full,0,full,full,full] word111010
lemma ok111010 : Valid full 0 [0,full,0,full,full,full] block111010 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inl rfl)) check111010

def word111011 : Pack := (0,[0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check111011 : PLift (compress [full,full,0,full,full,full] = word111011) := ⟨by decide +kernel⟩
def block111011 : Pack := enlarge [full,full,0,full,full,full] word111011
lemma ok111011 : Valid full 0 [full,full,0,full,full,full] block111011 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) (Or.inr rfl)) check111011

def block11101 : Pack := merge block111010 block111011
lemma ok11101 : Valid full 1 [full,0,full,full,full] block11101 := link ok111010 ok111011

def block1110 : Pack := merge block11100 block11101
lemma ok1110 : Valid full 2 [0,full,full,full] block1110 := link ok11100 ok11101

def word111100 : Pack := (77,[0x1ffffffffffffffc0000,
  0x18000000000000020000,
  0x6000000000000000000,
  0x1ff000000000001ff00,
  0xfe0000000001e0c0,
  0x1e0000000000000,
  0x1fff0000001c80,
  0x801800ff0002003f,
  0x1180000600c0e001dff8,
  0x606101c0301c001824,
  0x803000000,
  0x6189cd93e84d0e22097,
  0x1001890200080020603,
  0x8d4422c9d4a7e9d2148,
  0x40000000000100000,
  0x1e0227625321034cc000,
  0x88000,
  0x19f160000c728f1634b,
  0x42000030a10000010b6,
  0x186be9e4e13bff7e017c,
  0x2010000040405a40e01])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check111100 : PLift (compress [0,0,full,full,full,full] = word111100) := ⟨by decide +kernel⟩
def block111100 : Pack := enlarge [0,0,full,full,full,full] word111100
lemma ok111100 : Valid full 0 [0,0,full,full,full,full] block111100 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inl rfl)) check111100

def word111101 : Pack := (0,[0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check111101 : PLift (compress [full,0,full,full,full,full] = word111101) := ⟨by decide +kernel⟩
def block111101 : Pack := enlarge [full,0,full,full,full,full] word111101
lemma ok111101 : Valid full 0 [full,0,full,full,full,full] block111101 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) (Or.inr rfl)) check111101

def block11110 : Pack := merge block111100 block111101
lemma ok11110 : Valid full 1 [0,full,full,full,full] block11110 := link ok111100 ok111101

def word111110 : Pack := (0,[0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check111110 : PLift (compress [0,full,full,full,full,full] = word111110) := ⟨by decide +kernel⟩
def block111110 : Pack := enlarge [0,full,full,full,full,full] word111110
lemma ok111110 : Valid full 0 [0,full,full,full,full,full] block111110 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inl rfl)) check111110

def word111111 : Pack := (0,[0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0])
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def check111111 : PLift (compress [full,full,full,full,full,full] = word111111) := ⟨by decide +kernel⟩
def block111111 : Pack := enlarge [full,full,full,full,full,full] word111111
lemma ok111111 : Valid full 0 [full,full,full,full,full,full] block111111 :=
  seed (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons (stable_cons stable_empty (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) (Or.inr rfl)) check111111

def block11111 : Pack := merge block111110 block111111
lemma ok11111 : Valid full 1 [full,full,full,full,full] block11111 := link ok111110 ok111111

def block1111 : Pack := merge block11110 block11111
lemma ok1111 : Valid full 2 [full,full,full,full] block1111 := link ok11110 ok11111

def block111 : Pack := merge block1110 block1111
lemma ok111 : Valid full 3 [full,full,full] block111 := link ok1110 ok1111

def block11 : Pack := merge block110 block111
lemma ok11 : Valid full 4 [full,full] block11 := link ok110 ok111

def block1 : Pack := merge block10 block11
lemma ok1 : Valid full 5 [full] block1 := link ok10 ok11

def blockAll : Pack := merge block0 block1
lemma okAll : Valid full 6 [] blockAll := link ok0 ok1

/-- The same table, one hexadecimal word for each free row. The equality
to the recursively merged packets is checked by the kernel in glue. -/
def frames : List Nat := [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffc0000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000,
0xfffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1fffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1ffffffffffffffc0000fffffffffffffffffffffffc00000000000003fffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000003ffffffffffffffffff800000000000000000000000000ffffffffffffffffff0000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffff800000000000000000000000000000000000000003ffffffffffffe00000000000000000000000000fffffffffffffffffffffffff00000000000000000000000000000fffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffe00007ffffffffffffffffe00000003fffffffffffffffffffffffffffffffffffffffc000000007fffffffffffffffffffffc00000003fffffffffffffffffffffffffffffffffffffffffc000000000007ffffffffffffffffffffffffffffffffffe000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000fffffffffffffffffff0000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffff00000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffff00000003ffffffffffffffffffffffffffffc00000000000000000000000000000007ffffffffffffffffff0000000000000000000000000000000000003fffffffffffffffffffffffff800000000000000000000007ffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffc00000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000001fffffffffffffffffffffffffffe000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000fffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000007fffffffff80,
0x18000000000000020000f80000000000000000000003c0000000000003e00000000000000000000000000001ffffffc000000000000000000000000000000000000000000000fffc00000000000000000000000000000000000ffffff00000000000000000000000000000003f000000000000000007c0000000000000000000000000f00000000000000000ffffff0000000000000000000000000000000000000000000000007fffc000000000000000000007ffffffe00000000000000000000000000000000038000000000001ffc00000000000000000000000ff80000000000000000000000fffe0000000000000000000000000ffffff000000000000000000000007fffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000700000000000000001c0000003ffe0000000000000000000000000000000000002000000007c00000000000000000000300000003ff8000000000000000000000000000000000000003000000000007f8000000000000000000000000000000001ffff00000000000000000000000000000003ffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000c0000000000000000008000000000000000000000fffffc0000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000001ffc00000000000000000000000000000000000000001ffffff800000000000000000000000000000000000000000000003ffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe000000000000000000000000000000000000000000000000000000000000000000000003ff000000000000000000ff800000000000007ffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000000000000001fffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000003fff80000000000000000000000000000000000000000000000003c0000000000000000000000000003ffe00000000000000000000000000007c00000000000000000fff8000000000000000000000000000000003fc000000000000000000000007ff000000000000000000007fff80000000000000000000000000000007fffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000ffffffc00000000000000000000000000000000000000000000000000000ffffffffc000000000000000000000000000000000000000000000000000000000007fffffff0000000000000000000000000000000000003ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000ffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffc000000000000000000000000000000000000000003fffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000001fff800000000000000000000000000fffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffe00000000000000000000003fffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff80000000000000000000000000000000000000007ffffffff000000000000000000000000000000000000000000000000000000000e00000000000000000000003fff80000000000000000000000001fffffffe000000000000000000000000000000000000000000000000000000000000000000007fffffe0000000000000000000000000000000000001fff0000000000000000000000001ffe000000000000000000000fffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000003ffffe00000000000000000000000000000007ffffff000000000000000000000000000000000000000003ffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffc000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000ffffc0000000000000000000000000000000000fffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000001fffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000fffffff000000000000000000000000000000000000000000ffffffffe00000000000000000000000000000000000000000000000000000400000000000,
0x600000000000000000087fff00000000000000000023fff00000000021fffffe000000000000000000000010000003fffffffe00000000000000000000000000000000000000003ffffffffc00000000000000000000000000f80000ffffffffffffffe000000000000000000fe00000000000000003fffe000000000000000000000000000000000000000000000ffe00000000000000000000000000000000000000000000000003ffe0000000000000000000000001ffffffc0000000000000000000000000007fe0000000000003ffffffe0000000000000000c07fffe000000000000000000ffe1fffffffffffffffff80000000f00000ffffff800000000000000007fff00000000000000007fffffffffffffffffffffffffffe000000000000000000000000000000000000000000001fe000000000001fffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000fffff80000000000ffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000001ff00000000000000000000000000000000000000000000000000000000000001ff000000000000000000000000000000000010000000003fffe00000000000000000c0000003807fffffffff800000000000000000000000000002ffffff00000407ffff800000000000000000000000000018000ffffc000000000000000000000000003f0000000001ffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3fffffffc00000000000000000000000000000000000000000007000000000000000000000000003fffffffffffe000000000000000000000000000000000000000000000000000000000fffffffe00000000000000000000000000003ffffff800000000000000000000000000000000000000007ff80000000000000000000000000000000000000000000000000000001ffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffe0000000000000000000000000000000000000000000000000000000000000300ffff80000000000000807fffc0000000007e0001fffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffc00000001f000000000000ffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000001f800000000fffffffffffffffffffffffe000000000000000000000000000000000000000000000000000030007ffffffffffffff800000000000000000000000000fffc000038000000000000000000000000002001ffc00000000000000000000000000300000000000000000000400000000000000000000000000000000003e0000000000000000000000000fff8000000000000000040007fffff00000000000000000000000007ff800000000003fffffffffffffffffffff00000000000000000000000000000000000000000000000000f000003ffffffffffffffffe000000000000000000000000000000000000fffe00003fffffffffffffffffffffffffffff00000000000000000000000000000070000000fffffffff8000000000000000000000000003fff8000000000000000000fffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000fffffffc0000000000000007ffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffff000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000007ffffe000000000000000000000000000000fc000000000000007ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffff000000000000000000000000000000003ffc000000000000ffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000018007ffffff80000000000000000000ff0000000000000000000007ffffffffffffffffffff00000000000000000000000000000000000000000000000000000000007fe0000000000007fffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000001fff8000000000000000000007ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200001fffffffe000000000000003fffffff0000000000000000001fffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000001fffffff00000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffff0000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000001fffff8000000000000000000007fffffffffffffffffffffffffffffffc000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff80007ffffffffffffffffffffe0000000000000000007fffc0000ffffffffffffffffffffffffffffffffffffffc0000000000000000001fe0000000000000000000000007000000000000000000000000100000001ffff80000000000000000000000000000000000000000000000000000000000000006000001fff8000000000000000000000000000000000000f8000000000000000000000000018000000000000000000008000000003ffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fff8000000000000000000000000000000000000000300001fffffff8000000000000000000000007f00000fffffffffff0000000000000000000000000000003ffffc0000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffc000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000007f80000000000000007fffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff00000000000000000ffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe000003ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000007fffe0000000000080003fffffff800000000000000000000000000ff00000000000007ffffffffffffc00000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffc00000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000fffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f8000000000000000000000fffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fe0000000fffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000041fffffc0000000000000000000000000000000001ff800000000000000fffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000003fffffffc00000000000001ffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000007ffe00000fffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000004ffffffffffffffffffffffff80000000000e000000fffffffffffffffff0000000000000000000000000ff0000001fffffffffffffffffffff800000000000000000000000000000003ffffe00007e,
0x1ff000000000001ff0004000fffff80000000000001fe00ffffffe0001000001ffffffff800000000000000fffff83fffffc01fffffffffffffffffffffffffffffffc000008000000000003fffffff000000000000000000087fff0e00000000000001fffffffffffffc000001fff80000000000063fc01fffffffffffffff8000000ffffffff800000000fffff0ff9fffffffffffffffffffffffffffffffffffffffffc00060000001ffffffff0000000007ffff801f800003ffffffffffffffffffff8000000701fffc000001fe3ffffff1ffffffffffffc0000000001ffe000000000000000e001ffffffc00000000007fffff00cf0000f800007fffffc00000000007ff0ffffffffe00000007ffffffffffffffffffffe0000001ffffffffffffffffffffffffffffffffffffe00000001c1ffc000000001fffffffc0000000000000001fffffffffffffffffff8000000000000000000000000000000000ff8007fffffffe00ffffffffffffffffffffffffffff800000000000003ffffffffffffffffffffffffffffffffe00000100ffffc000000000000000000000001ff000fffff8000000000013ffff00200100ffffff80000000000000000000000000000f0000000638001ffffffff800000002fffffff04070000000007ffffffffffffffc00000000000001c00000fff003e780007ffffffffffffffffffe0000000007ff0f0003fffffffffffffffffffc00000020fffe000001fffff00000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000033f0000003fffffffffffffffffffe0000bfffffffffe00000000ffffffffffffffffc00000f00003000000000001ffffffffffffffffffffc000000000000000000000000000000000003f0000001fffffffffffffffff000000001f03ff80007fffffffffffffffffffffff80000000001ffff807f07ffffffffffffffffffffffffffffffffffc000000003fffe0000001fffe000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000007f1ffff000001ffffffffffffffffffffffffffffffffffffffffffffffffff800000000000f0ff007fffffffe00000f07fe03fffffc000018001fffffffffe0000000000000000000003fffffffffffffffffffffffffff8000000000000000000000000000000027ffffffff80000000003fffff801cffffff800000ffffffffffffff0000001fffffffffffffffffffffffffffffffffffffffffffff0000000000000001e7ffffc000ffffffffffffffffffe00001ffffffffffffffffffffffffffffffffffffffffffffff0000002e007fffffffff000007ffffffffffffffffff00000000ffe3fffc07f00000000000000000000000000001e03ffff00000000000000000000000ff800000000000000e003fffffffffffffff000000000000000000001e000000000000000000000400f007fffc0000000000003000400000fffffffc000000000000000004007ffff0000003ffff00000000000000000ffffffffffffffffffffffffffffffe0000000000000000000080000380000000000000001ffffffc000000000000000000000000000008001fc003ffe00000000000000000000000000fffffffffffffffc000000000000000ffc00008000000007fffffff800000000000000000030007fffffffffffff00000ffffe000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000e0000003fffc000000000007fffc0000000000000000000000000000000000000000001ffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000001fc000000ffffffffe000000ffffffffffffe000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000400001fffffffffff800000000000000000003fffffff80000007fffffffe000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000100000000000000ffffffffc000000000000000000000000003ffff80000000ff8000000000000000000000001fffffffffffffffffffffffffffffffc0000000000000000000000060078000007fffffffc0000000000080fffffffffffffffff00007fffffc00000000000000ffffffffffffffffffffffffffffffffffffffffffffffffe000000000001ffffc00000007fc000000000000000000000ffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000018007ffffffffffe0000000007ffffffffc00000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000001c0001fc000001fffc00000000003ff80000ffffffffffff0000001fffffffffffffffffe00000000000000000001fffffffffffffffffffffffffffe000000000000000001f800000ffc00000000000001ffffffffffff80000000000000000000000000000000000001ffffffffffffffff800000000000000000000000000000000000000000000000000000000000000fffffe000000000000fffc000000000007fffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffff800000000000000000000000001ff0007fffffffff000000000007ffffffffffffff000000000000000003fffffffffffffffff8000000000000000000000003ffffffffffffffffffff80000000000000fffffffffffffffffffffffffffffffffffffffff8000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000e00078007ffffffc00000000000001fffffffc00000000007ffc3fe00fffffffffffffffffffffffffffffe000000003fffffffffffffffc00101ffff000000000000000020004fffffffff800000000000000080000001c0007ffffffff000000000000000000000000000000000000000000000000000000018000018007ffffe0000000000000000000000000001800c7ffff0000000000000000001c007fffffe000000000000006000000003f000003fffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffff8000000000000000000000000000000fc00180000007ffffffffffffe000000000000ffc00fc000000000fffffffffffffffffffff800000000300003fff0000000000003ffffffffff0000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000004003e00fffff80000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffc00000000000000000000007fffffffffc000007fffff00000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000780ffffffffff8000000ffffff0000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000001fc0003fffe00000000000000000000fffffffffffffffffffffffffffffffff8000000000000000000070001fffffffe0007fe03f0000007ffffffffffffff80000000000080fffffffc000007ff00000000003ffffffffffffffffffffffffffffffffffffffffc000000000000000000003ffe0000000000000000000003fffff800000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffc000000003ffffffffff00000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000008ffffffffff000000ffffffe000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000607ffffffffffffff8000000fffffffe000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000001ffc0000fc0000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000039e00003fffffffffffffffffffffffffff0000001f07ffffffc0000000fffffffffffffe00000000000007ffffffffffffffffffffffffffffffffffe000000000000000000000000003fffc0003ffffffffc00001fffffffffffffffffffffffffff8000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000400180000ffffffffffffffffffc00000000000000000000000000003fffffffffffffffffffc00000000000000000000000000002fffffffffffffe00000000007fffffc00009fffff8fffffffffffffc000fffffffffffffffffffff8000fefffff81fffffffffffffffff80007fffffffffffffffffffffffffffff003fff81fff07f,
0xfe0000000001e0c00000000000000000000000000000fe00001c010000001800000007ff800000000000e00000000000201fffffffff80000000000000000000003f00000002000000003c000000fffc00000000000000004000c1fff00000000001ffffc0000000038000010007e0000000000000001fffff00000000007e0000000000000600000000c00008001ffffffff0000000000000000000000000000000003e001000000180000000ff00000007000078007fe003ffffffffff80000000007ffe00000100030000000000000001ffffe00000003c000070001f01fffc0000000000000010000003ff000000007c00008008e0000400000000003f0000000000000fe0000001ffe00007fffe00000000000000001fffe001fffffffffff80000000000000000000000001fffc000000002000000001000000030000000000000001f8000000000000000007ffff0000000000000000000000000000000000600000001c0fff80000000000000000000000007ffff8000000003ffffffffffffc00000000000000000001e0000000e0003fff000000000000000000001f0f8000000780000000000bfe00fc100000f000007fffffe0000000000000000000003cffff000000001f00000007ff0000003ffc0008000e000000007c00000000000003f0000000000000b80000f00f838060007ff00000000000000001f80000000700e8ff83fffffffffc0000000003ffff8000e001000001e0000c0000000000000000000000007fffffffffffc0000000000000000000000000000000000000007ffffffffffe0000000000000000000000000000000000003cff80003ffffffffffe000000001ff803c000000001f80000000fffffffe00000003ffc00000000f80000000001fe0000000000000000003fffffc000000000000000000000000000000efffe001fffffc00000000000ffff80001c800040007ff0000000000000000000007e000000001ff007f60ffffffffffffffff800000000000000000003ffffffe03c001fe00001f001fc0000000000003ffffffffffffffff000000000000000000000000000000000000000000000000000000001ffffffffffffff8000000000000000000000000000000000000609ff00fffe01ffffffffffffffffffffffffffc000000000000000000000007ffffe00000000c0007c0000001c000000701e3fffc03ffc0000018000000001e000000000000000000003fe00000000000000000000000007fff000000000000000000000000000007c00000007ffe0000003fc0007000f80000400000fff000000000008000001fffffffff000000000000000000000000000000000000fff00000000000000000003c00ffffffff80000000001fff81ffffffffffffffffffffffffe000000000000000000000fffffc00007000000000800007ff8000000000000000c0000000c013e000000ffff00000000000000000000018001038000ffffff00000000000000000807fff000000000001e03ffffffc00000000ffffffffff800000020019ffffe00000000000000003c0ce07f803fffffc0000000c00000000e0000003fffe000000000000020078000fc000000000ff000000000000000fffffffff0000000000000000000001fffffffff8000000000060000078000000000000001c000003fffffc00000000000000000000000000002002001fffffc00000000000000000000fffff00000000003fffffc000000000803c0007c00000007fc000007ffffffe0000000000000007ffe0000000000ffc00e0001fffffffc0000000000001fffffffffffffffff000000000000000000000000000000000001ffffffffffffe000000001c0000020003c00000000007f003ffffff8000000000000000000000000000000000001fffff00000000000000000001ffffffffffc00000000000000000000000000000000000000000000003000000fc0000001e00000ffffc00000001ffffffffffffffffffc00000000000000000000000000000000001fffffffffffffffffc00000000000000000000000000fffffffffffff000000000000000200001fc0000000007fffe0000000000000003f0000007fe0000400000001fe0000000000fffffffffffffffff800000000000000000000000000000000000001ffffffffffe000000000000080003f00000000ff0000003fffffffc000000000000000200200007f000000807ffffffc00000000000000001ffffffffff8000000000000000000003ffffffffffff0000000000018047e00007fc000003ffe0000000040ffffff00000000000ffe07f00003fffff800000000ffffffffffffffffffffc0000000000000000000000000001ffff00000601000038000000703ffc000000000000000000ffffffffffc00000000000000000000000001ffffffffc0000000000000000000000000004007ffc00000001ffff000007fff800003fffffffffe0000000000000000000ffffffffffffffffffffffffff80000000000000000000000000000000000000001fffffffffffffe000000000013f00100000001f003ff8000000020060000fffc00000000ffc0001ffe000000000000001ffffe000000000000001fffffffff8000000000000000001ffffffffffe0000000000000000380000000000001f800000000007fff8000000000000000000000000000000001f0000000000000007fffffffc000000000000000000000000000000000000000000000000000000f00001ff00000000008003ff8000000007fffffffffc00000000000000000000000000000000000003fffffffffffffffffff000000000000000000000000000000000000000000001ffffffffff000000000000000000000000000007fffffffffff00000000000000000c007ff0000000ff000000000780000000000000ff0000000000000003ffffe0000000000007fffffc000000000000000003ffffff000000000000007c000000000000fffffffffffffffff8000000000000000000000007ffffffffff00000000001ffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000fffffffffffffffff0000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffc00000000000100000007f800003fc000000000001c0000003c000000000700230180ffffffffe000000000000000000001fffc00003ffffe00000000003800010000fffe0000000000003fc02ffffc00007fffffff800000007e00000000007e0000000ffffffffffffe00000000000000000000000000000000000000000057ff0007c07ffc01ffffffffffffc000000000000001400e7f800fffffe00000000000013e1fffffe1ffffffffffc000dffe000003efc0003ffffffff8000000000000007fffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000003fbff07fffff00007ffffffffffffffffffff0000000000f3c0140000007ff80000000001ffe000000078c03f083fffe00000fffffffffc000000000007ffff00000c0003000ff00000000003fc00000000fffffffffff00000000000000000000000000000000000000000000000fffffffff8000000000000000000000000000000000000000000fffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000007c031c0ff0007fffffffffffffffffff000000000000000000000000000000003ffffffffff800000000000000003ffffffffffc000000000407ff00000003f00007f0000fffe0000000000007ffffffffffffffffffe0000000000000000000000000000000000000003fffffffffe0000000000000000000007f8fffffe00007ffff00ffffc0ffffffffffe00000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000003ffffffffffffffffc0000000100038003f801ffff0000000000000000ffffff0000000000000000000000000007ffc00000000000000007fc01fffc0001f00601000c000007fff000000000007fc0000000007cffff0003ff800400ffffc000003fffffffffffffffff800000000000000000000003ffffffffffff800002003c01fffe000000000000000002000007fffffff0000000000000000000000000000000000000000000000000fffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fc003f0003fffe00003ffffe00000fffffffffffffffffffffffffff80000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffe000000000000000000000000000000fe00000000ff0000ffe0001ffc000001ffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000007fffffffffe0000000000000007e7ffffffe00000007fff000ffffe001fffffffffffe000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000fffffffffffffffffffffc00000003c1003f800c3fff8000000000fffffffffffffffffffe000000000000000000000000000000000000ffffffffffff8000000000000000007fdffffbfffffffffffffffff0000000000ffffe00087fc00003f800000fe000000000001fc000000000007ffffffff800000000000000000000000001ffffff000000000000000000003fc03fe03ffff00003fe001fffffffffffc0000000000000007ffffffffff00000000003ffffffffffffffffffffffff0000000000000000000001fffffffffffff000000380078000ffe0000000000000003ffffe000000000000000000000003e0000000000000000003ff000000000000000000000000006ffffffe0000001fffffc00007f80003f8001f80006ffe00000000002000fffffffc00000000000007800f9fffe079ffffffffff80000007fe07ffffffffffffffe00000000000000ffbc0040000078,
0x1e0000000000000000008000060000000000000000001000000000000000700000000007c00000000000000000000000000000000007fff000000000000000000000000000000000000020000000003f800000000000000000000000000000000000000380000000000000000001800000000000000000000e0000000000000000c000000018000000000000000000000000ffc0000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000003f80000000000000000000000000000000300000000000000000040000000fe00000000000000000000000000000000000000000000000000000000000000000007ffffffc0000000000000000000003000000001000000000000000008000000000000000060000000000000000000000ffff0000000000000000000000000000001000000000000070000000000000000000000000000000000000000000000000003fff000000000000000000000000010000000fe0000000000000000000000008000006000000000000000000000000800000000001ff80000000000000000000200000000000000c000000000e000000002000000000000000003000000000000000f000000000000000000000000000000000fe0000000000000000780000000000000000000000003f0000000000000000010000000000000030000000000000000000000000000000000003f00000000000000000000000000000000000000000000000001fff00000000000000000000000000000000000000000200000000001c0000000000400000000000000000000000000000000000000000000000000000000000001ff00000000000000000000003ffff0000000000000000000000000000000000000003fe000000000000040000000000000000ffffc000000000000000001c000000000000000000000000000000007f80000000000000000000000000000000000000000000000000000000020000000000000000ffff80000000000000000000000000000000000000000000000000001000000000000007ff00000000000000000000000000000000000000000000001c00000000000000000000000003fff000000000000000000000000000000000000000380000002000000000000000000000000000000000000100000000000000000000001f8000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000200000000000000000000000001000000000ffe000000000000000000000000000000000000ff0000000000004000000000000000000000000000000018000000000000000000000001f800000000000000000000000000000000000000000000000400000000000000038000000000000000000000fff80000000000000000000000006000000000ff800000000000000000000c000000000000000000003f8000000000000000070000000000100001ff0000000000000000000000602000003c000000000000000180000000001fc00000000000000040000380000000000f00000000000000800000000ffff8000000000000000018000000007fe00000000180000040000000000000003800003000003fffff000000000000000000000100000000000003f800000000000000000080000ffe00000003000003ffc0000000000000038000000003c000060000001ff000000000000000000000000000000001000000000003ff00000000001c0000000000000000ffffffff0000000000000000000000000001f800000000001ff00000002000001800038000000000000000000007ffe00000000000000000000000000000000100000fff0000000000000000180000000003ffffffffffff8000000000000000000000000000000000000000003e00000018000000003000000018000000000000000003fff80000000000000000000000000000001e00000000000000003fffffff8000000000000000000f800000000000ffffffe000000000000000000000000000001800000000000000008000000000000000000000000000000000fc0000000000000007ffffffffc00000000000000000000000000001c0000000001ff800000000004000008000000000e00000380000003ffe00000000000000018000008000000000000003ff800000000000001c0000000007fffffc000000000000003e00000000000fff800000000000010000003e00000001f800000000000000c00000000000010008000000000600000000000000000000000000003fffffffc000000000000000000018000fc000000c00006000000080003800000000000000000f0000000003fffffc00000000000000000001800000003fffff80000000000000000000000000003e000000000000000000006000000000000001ff00000000000000000ff0000000000000000000000007ffffffffff800000000000000000000000000001ff000000000001fffc000000000000000000000c03007f000000000000000003800000000030000001ff000000000000000001fc0000000000001e000000007fffc00000000000001f8000000001ff8000000000008007c000000000000060000000000000060000000000000000000000000000000000ff8000000000000780000003fffffffffffff8000000000000000000000000000000000000000008000000c00000000040000060000000000000000003ffe000000000000000000000000000000000000000000000000000000fffff80000000000000000000000000000000000000018000000000fffffffff800000000000000000007e0000000000ffffe000000000000000000800000000c0000000007f80000000000000f000000000000003c0001fe00000000006000003ffe0000000000000000000008000000000000002000000000000e00000000000000007f000000000000000000000060000000000f800000000100000000000000000000000000ffffffffc000000000000000000000000000000000000000000000000000000000000000000fffe000000000000000000000fffff8000000000000000000000000000000000000000000000fffffffffffffffff800000000000000000000000000000000000000000000003f8000000000000003fffe0000000000000000040000003f000000000003c0000003ff0000000000000000000000001ff800000000000000000000038000380001f00000000007000000000001e0000000000000000000038000780000007800000001c00000300001c000000f000000000001ffffffc000000000000000000000000000000000000000c00030000201c000000000003fff800000000000000000400000001ff800000000000000000001c0000000003c003001e000000030003e00000007fc0000000000007e0000000000000000000000001ffffffffffffffc0000000000000000000000000000000000000000000000600000e0007f8000000000000000000f0000000000820020000007007c000000001001c0000000020000000001c00008000000003ff800000000600000000000000c0000f800000000003e000000000000000000ffff0000000000000000000000000000000000000000000f800000007fffffffff800000000000000000000000000000000fe00000000000000000ffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000060000000000000000000ffffe000000000000000000000000000000000000007ffe0000000000000380000000003ff000000000000c00000020c0000080000001fc00000000007fff0000000000000001ffffffffffffe0000000000000000000000000038000000001fffff00000000000000000008000010000000008000002080000000001e0000001fffe0000000000000000000000000000000003ffffffff0000000000000000000003fc000000000000003fe0000000100400000000000f800000000000000e00000ffffff0000000000000000000000003fff800000000000000000000200000c01008003000004000ff000000000003000000000000000e0000078000000003000003fe0000000000000007ffffc000000000000000003c000000000007fe0000000000001fe00000000000000010000000000000fffe000000000000000000000000000000000000000000000fe00000000000000000003ffffffffffe0000000000000000000000000000000000000000000000000000001fff80000000000000000000000000000000001ffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000c00000018000000000000008000000000000000000000000007ff80000000000000000000000000000001fff80000000000000000000000000000000000000000007fffffffffffff0000000000000000000000000000000000000000000003ffe000000000000000000000000000000001fffffc00000000000000000000000001e00000000000000000000002000001f80000000000000000000000003ffffffffffc00000000000000000000000000000000000000000000000001fffe00000000000004000000000000004000c0000001000000000000001000fffffffc000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff80000000000000000000000000000000fe00000000000000000003fc000000008000400200007800000000fc000000000000000001ffffffe000000000000000000000000000008000000000007fffe000000000000000000003e0000000000000000fc0000000000001000000300000060000001fc000000000003800000000007c00000007fffffc00000000000000000001800000ffffe0000000000000000000000000000e000001000000000000003c0000000000000000000000000f8000000003ff8000000000000000000000ffffc00000000000000001fc00000000000fc0000000004000001c00000000000000000001ff80000000000000000000001ffffe0000000000000200fffff0000000000000000000000000000180000000000038000006000004000040000001f0000000000000f0000003ff8000000000004000000000000000000000600000000007e00000000000001fffc000000000000020001000000,
0x1fff0000001c8003000400001ffffc00000000018000fc000380c8000000800000000003fff80000001800040000001010000000000000fffe0000000000000020f8006001e000000001fc0000000007fffffe00000000300000000f8000000001c00007fffc00007c0000c00007ffc000000000000000001ff800000001c00003c00000047ff80000000000001c0000000003fffffe0000000000000000000000000180000000003000000080ffc0000000000000000003c0000000007ff00000000001fe00000000fff000002000000100000ff8000003fc2008000000000007fe0000000001c800000000fff8000000ff8078001e0083c0003800000001fffc000000001c000000001ff8000001fc0000000000000000001f01f800000000000000003fffffff80000000001fe00ffc000000800000000c0000000700000000000000001ff000000000000000000000000fffffffe00000000000000000000000c0000000200000c00000000000000000000000000007c00000003f800000000000000ffffff000000000001ff800000c00200001fffffff0000000000000e8707800061fffffc0000001f8e380000087fc007f00000007ffffffffe00000000001f800ffe00600003f000006001fe0012001f8043001ff80000040fff8000000000200fffffc00000007ff00080f78741e0000001ffc000000000001007f000000c014007380000000000ffc000003fff07e000800f000001fc000fff8000000000000000000007ff00000000000ffffffffffc0000000000000000000000000007f8000000001000fffffffffffff8000000000000000000082007c001ff0000000013ffe00001e03e03fffc0000007fffc00080000001ffffff02003fe0000000000000000010000fffffff0000000003fe00000000fffffffffffffffe000000000000000001f8000001ffffffe00fff83fff000000000070000003fffffe0000000000603fffffe000000000007fe000000000000007fffffffffff8000003ffffc01fc000000000000000000000000000001fffe00000000000000007ffffffffffffffff800000000000000000000000000000000000ffe00000000000000fffffffffffffffffff00000000000000000000000000003ffff0000000000000000000000000ffffffffff80000000007fc001fffff08e30f0607c000019ff004f8c01e0003e3ff38078007ff00000000fffff0000000000000003c107fffff0000000000000000007800803ffffffffffff8000000000000003fc000000001ffff80203f806fc007ff001f8000000fffc00000007800000fc0000000801fffffc000000000000000000000000000000c0fffff80000003c00003fe000000007fe00000000000707ff000000000000000000000007ffffffffe0000000000ffff83c0000ff8000000400004003fffc0000000000007f00000200a1c0004000000007ffffffe000000000007000001f00e00000807ffffffe00000400040003fffe00000001c2000000007fc0000fffc0000000ffff8000204e000100ffffc00000000023001040101fe00023ffc00220000000007f00003f00003ffffffe000010003000007ff830000000ffffff0000000070000000000007ffffffff0000000007ff0000007c1fffffe0006000003fffe0000000000007f8000800003c0000ffffff0000000000004000c1e01e0100000007ffffff00000000000060000801ffc00000fc0003f83ffe0006002000c07c000007003c0001ff8000000ffffe00000c007001fc00000000e03800c001fc00000000ffff80000003ff80000000000000f0000000fffffffffff0000000000000000007ffffc00000180fff80001c00000000007f8000000000f83c000004001ffffffffffc0000000000000000000000e0000fc0fffffe0000000000078000000003f000000000007fffffffffff00000000000000000000000800000001c0000007e00080000ff8000007fc00000000000000000007ffffffffc00000000000000000000001fe000000000000003e0000007ffffe000000000000007ffc00000000ff80001ffff80011c000003ff8000000700007fffffe00000000007e0000401ff8038000000001ffe000000003c000000000000006000000003fffffffffffff00000000000000003fff0000001f07fffffffc0000000070000000001e0000000000000001ff000000000000006000407c00000000000000007fff000000000003e000000004000003fffffff000000001fff000000008007ffffe0047c000fc000021c000200007ff000000c000003ffc0000000800e0078003800001fffc0000ffffffc0000000000000300000003ffffff000000000000007800c3fc00000000018000000000007fe0000000000000000c000000003000003fffe00000000000000007f0000000000007fffffe00000000000000000000001c0000000000f000040001f0003000000000000fff0000000000000000fffffc000000000000000000400000000007fffffffff8000000000000000000000fff8000000018003fffc0000080003e00001e200e000fff8001c01e000c0007ffe0000e00ffe000000ffe0000000001e000003fffff800000001ff80000070003fffffe0000000007fffff0001c07fe00040000000003e0000000000001ff0000000000001ffffff8000000000000000000000000000007fff000000000060000003c0000000000007fffffffffffffc000000000000000000000000000400000020000000002003001fff000007f000000000001ffffffe0000000000000000000000000003f800000000000000000800007fffffffffffff800000000000000000000000007800000000fe00000007ffffffff8000000000001ffc0000000ff801ffffffe000003800007f00000c0bfc0000000007fe000000000c00fff0000000000003ff0101ff000000001ff8002001fffffffc00000000000007ffc000000000001f000000000001fff800000000000040ffffffc0000000000000001fc0000000087ffffe0000fffff800000000000000000000000000003ffffffffffff0000000000000000000000000000000000000ffe000000000000008001ffffffffffc0000000000000007fffffffffff8000000000000000000000000000000000fff000000000000007fffffffffffffffffe0000000000000000000000000000007fffffff00000003f001ffffc000000000000380000000fe00000000003000000000f800000000000040000000000007fff00000000000000000007e000400010fffc00000008ce0fc0000011ffffffe0000103f1800007ffc07fe000067fffffe403ff0010ff8003ffe0000ffe000000001fe00003fffffffffffffffff0000000000000000000e003f900fe001f03fffe00000003e007ffffffffc00ff01e0300f80001807ffff000000e1f780001e3fffff800033fe0f001fff800e0ff801fe000007c3ffffff00000001ffffffff80000000000000001ffff80000000003fffffffffffffffffffe000000000000000000002020001f0000ffe0407ffffff0000000000008fffffff83061c01fe00000f063ffffc0000fe03fffff8079c20f7300003fffc7fe0000002007ffffffc01ffe0ffffc3f800200c087ffc000000001ffe0000ffe000000008000fffffffffffffffff0000000000000000000000000007fc000007ff00000007ffffffffffffffff800000000000000001ffffff80000000000fffff00000000000007ffffffffffffffffffffffffffffffe00000000000000000000382838e0fe01fe00000000000000000c0001fffffffffffffffff80000000003fe000000007001ffffffffc000007fffffc0003f0ffffff83c0003ffc00018be00007f80e00003fffe0000000000fffffff800000001ffff000000001fffffffffffffff8000000000027fff800001c0000fffffffffffff0000077c0000ff0078000ffe00018780000000001ffffe010001ffffffffffff0000000000000000000003ff800000fffffffffffffc0000000203ffffffff8000003c1fffffec08038000781800007fffff8000000001e0000fe0000ffffffffffffc0000000070000007fffffffe0000003e1e001ff0103f0f87b80fff003000f8ff8000000702fffffc00000e0001ff38007fbe0fe000fffff801fff8000000000007e0003fffffffffff80000003fffff8000007fdff8000381c00001ffffffc000000000ffc007fe000000001fffffffffffffffffffe000000000000000000000000001ffff0000000000000003ff000000001fffffffffffffffffffffff000000000000000000000000000000000007fffffffe00000000000000000000000001ffff8000000000003ffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000203e03f0007fc03fc001ff8007fc0000000000000000000000000007fffffffffffffffffffc000000000000007ffffffffff800000000000000000000000000000007ffe0000000000ffffffffffffffffffffffffff80000000000000000000001ffffffffffffffffc0000000000000001fffc03ffffffffffffffffffff0000001fff0000f8fff0001fc00001fff80007ffffffffc0000000000000003ffc00000003fffffffffffffffff80000000000000000000007f000000001fe01fffffffe000003ff80001ffffe0038003fff8000fc1ff8000000000fe080000003fffffffffffffffffe000000000000000000000000000000000000000000000000ffff00000000007ffffffffffffffffff8000000000000c1ffffffffffe000000003f3fffffc0060383f00380007fff8000003fff000000000000001fe00001fffffffffffffc0000000000000007fc0000000007e001ffffffe000000201800001fff8000000000000e3fffe0000fe000fe07800ffc0205ff8000003fffe000001c07fff800000003fffc0007e00003fffffffffffe000000007ff000c0001fffffffffffff80003e001fffc001f00201fffffff800000003ffffff000000007ff0000000087fffffffc2007fffffe00000000000000080003fffffffffffff800103fffffffe000fbffff8780038000003ffffc000000000200000007ffffffffe000000000000100001fffffffe00000000e0000fffffffffffffff0000001c0000007f800018000007fe0601fff3e7ff603fc010000ffff800001fc00ffffc02007ffffffe00063ff04c001c07ffc00000001ffc0007c1f81fffff8000000018003ffffffffe0f801c038ff8f05,
0x801800ff0002003f0000020000000003fff8000000000003fc0078000000007800000000000007fff8000000000000000000000000000000c001fffffe000000000007f01e001ffe000001030000800007c00001fffe000008003800007ffffe00003800060003e0037bc000000000003ffffe0000000000000007fffe00003ff800380000000007ff8000000000000000000000000001fffffffffe0000000000000000780fc038018f8000007cf83ff800e00007c0001f803fffe00000700fffc0007ff9fdc0000000000e00000000000000000007ff0000020007f0008000000601ffffe0000007f80000000007ff00000078470401e000000027c0003001ff03fe00000003f00000000007e0000000000000000000000000000007fff80000000000003ff800007fffff8000001e0ffb801e007fe0000003fc000000fffe000000000010180ff0000000000000600008000fe000001fffffffffffff00000000003c0000001f00003ffff80000000000000000000000003ffffc0000700000000002000e00000ffffffffe019ffff80000000000010000000ffffffe00000010480600001000003fc0000007000c000040000000ffc00007fe0000001ffffe00000007fcff1800000000c0000000001800000007000040007e000000f007ff0000000000f80003ffe0000000e007806000000078001e03fff000000000f060ffe0002000000078000000000003ffe000000c7d800600080000003e000007fffe0000000000000000000ffff8000030fe000000003ffffff800000000000000000000007fe0000000800fe000000000007fffffffffffc0000000010003fc000c000000000001fff80183d00000300000000003f8000000000000000f00000000000007fe000000000000f000000ffff0000000000000000ffff800000000001fffffff00000001f8000000001f800001ff00003ff8e0600000000f800003e00001ff80000000003e00001f000c000000001ff0000000000007f00000000007ff000000003e1f0200001fc0000f0003fc000000000000001ffff8000000000007fffe0000000000007fffffffff80000000000000000000000000001ff800000000400fffff80000000000000fffffffffff800010600800001f000000fe00000000000000000002000e0000000007ffffffff0003fe1fffe0c000000007bc0000180e00000000000000003000000000f800000000000f8000000000000000007f8000fffe000000000000000000003ff00000000007ffffffc00000000020000000000000600000700f0000008000400000000000000000000000003ffc0000001ff8003ffffffe00000000000000000000f0000e00007ffc000000000000000000000000000000000000000ff0000000000000000000007000000001fffff00000000043c1000007c000003000030030003fffc0000000000ffff0100103f3030fc00e007f000001fffffffe0000fd0fb40ff1fff807e7fffe001ffffc0060000030001ffff80003400000020003fff8c003ff80004ffc07fbe1c6df80000ffe03fffffff8052f31fc01fdc1ff01bfc3ff810020000000000000080003e000001fc0000000c000040070c000000c00000fff800000f00000008000600000000ffc000000400fff800031ff00018805f802030001fc00000000126060007ff8003f800ffe000fffffff800002000211f8000fc000006000000ffffffc000005f800001f03fffe003ffc007ffc1fc000210000043fe0000022300000000001c0f0001ff802300080003000000001807803e000000000000fc007fff800300600000000000000c000000f0000000000ffffffff00000000007c0003f0000070fc07fc003fe0007fc3a7f7fffc000000783fe0003001ffffff00003fffffff0000000000000001fe00000ffff01ffff800000007fffc000020fe0000000007fffffc00000fffffffffffffffff800180600000fe1bff801971ffe78000c0600000003fff80000000000030007ff0000003fffffffffffffffe0000001f1fffc0000000000018000007fc001ffffffffffe0007c03ffffff80807ff81fff87ffe038000020078000000f0006000001ffff00000001c000000007f87c00000000001fff8000003ff8000000000001e00000003c000000000000ffffffffe00000000000ffff800007fffc0003fc3ff0000f800000f801f00007fffe003c0180fffffffc001f801f000063fff8007f800000004000ffffffe000039fff000003800003f800000ffffe0001fe0ffffff807fc7ff801fe00038003fc60013f0018000700fff8803f0000200380000006001c007fe06000010003fffef800003c0000000000000e0000003e00000fffffffe00000047003bc3f9803ff03dfff00007ff007c1ffffffc0000000003fff800000fc0003ff81fffffffc0000000078ff80003c00007ffc001ffffffffffffe013007fe313fff001fc000fffe200018f000e00000000100f80ffffffffffffc080fff803fff800000000000000380000000007fffe000007ffffffffffffffff00180f007fffffc017fc3fffbff800400c21c000000001c400007e002001f8000007801f000000e01de0000c01ffc00000001000003c00007f8000001e04000000f803c00001fff800000700000fe003c7c1f803f8000780039fffffc000000000fff0000060001fe00007ffffffc00000000000000000010f07fc0ffc00000001fffe0003ff80000000007fffff000000003fffffffffffffffffff800000003c000001f800000001f00001800ffffc00ffc000002001e000001ffffffe00000000000000000000007fff00000000000000600007f8000000000007fffffffffffffffffff00000067ff8000000180000007ff8000007ffffffffc001003fffffc0007fdffffff1ff80006000000ff80038383e00000000001fffffe000300e00fffe0000000000080c1f8e0000000180400000180000003ffff8000000000003ffff000000000ffc0000000000007ffe00000000020c000003ffe000000000000003e00000000780001fff8000007ffffff00000000000000000000003fffe00000000fffffffff8000000000000000000000000000001800000000000000001fc000000003ffffffc000000007ffe000000007fffc00000000000000000000000000000000ffc000000000007ffe000000000000001fffffffffffffffe0000000000000060000000ff0000020fe1ffe03ff0f8077f80007e003000c1ff0000001a2fff002380f7fffff0e003f83fffc000000006000fffc00000000001c00001ff87f8000fe03fffffbf7000800080001c000001ff80000087000060030401ff0007fff00000380e0008007e3f81f000fe1ffff8000001e0003fffff000000000000ffffffffffff80000020003c660c18018c3fc01fffffc001fe7fffff8003f80000100c007c000607f800ffffc001004000100000007fc00ff900f11f8060118f860001fff80033fffff0ffff8061fffff0007ffffc00000000001e0007fe00000003fffffffff80000000001ffffffffffffffffff8010400f90f0001c1fa07fc0000ffffffffff80ffffffff7c00000101c00000c13fe0030000800200000000020080080003c003701fe00001c07c000003e1e01cfe000007f01e00007803ffc000000001ffc0001ffe000000000fffffffff00000000ffffffffc000000000000000000003ff800000ffc00007fffffffff00000007ffffffe0000000001fff0007fff0000000f0000ff800000000007ffffffffff800000000000000000001fffffffffffffffff00007060718c1e001ffe0000000000000020001ffff00000000000007ffffffff83f1ff8000000801fff800003ffffc7f80003ffe20efffffc7800000003e000401000000781e0003e001fe0000000000000007ff8000000000ffff00001ffffff8000000007fe0000000007f0040000138000ffc0000000000fff000038000f0e004000001f001807f000000001f8001f88001ff8000000000ffe0000000000000000002007e0000ff800000000003fffff80003f00000007fff00039fffe00387f3ff80070700007ff8007fffc000001ffe001fc00ffffffffe0003fffffe000fe3f007ff000001fffe8e21f1fe380feffe0000040000800f0007e07800000080c00003e0000000000000007820001c0080000001fc07fffc000000001f803f00000000007ff80003800007ffe00003f81e00078000001fff0003fffe00000003f8001ffc000001fffff000000000000001fffffffc00000000000000000000000fffffffffc00000000fffc00001ffffffffffffc0000000000fffffffffffffe0000000000000000000007fff00001fffffffffffc0000000000000100007ffe000000003fffffffffffc000000000000000000000000007ffffffffffffffffffffffffffe0000000003f00001f00000603f003c0180600003ffffff8000000000000000000007ffffff80000000000003fffffffffe00007fff80000007fffffffffc0000000000000000000004001fff8000000fffffff00000000000000000007fffffffffffffffc000001fffff000000000003ffffffffffff8001c003fbffffffffffffffffe000fff0000000f80000c00000003e000000060000000000003ffffe00000000000003fff00003ffffffff0000000007ffffffe0000000000000040f000000000101ff800001fff000007e001f800100040038007e00030007f8000000001f00000003ff8000000000000001fffffffffe000000000000000000000000000000000000000000ff000000007ffff800000000000007fffffffffff001c0000000001ffffffe000ffffff8301e0730e187f807f807ffc000000fffffffe000000001f0001fffffffffe0003ffffffffff000007f3ffe00000001f01fffc001ffffff8127c0041e007fffffc0000001bfe01ffffe1ffffe0000000200018040000000001fe0000207c007000000000003f0001f8003fffff0000001f800000078000000001f0000000000007f0000000000000108000000000007fe000003fe0000f0000000000e000000007800000030007fe0001fff800000000000e0003ff800000000007fe003f0000001fc003fffc0070037e0000000003ffffc00001fc000007ffe000001fffe00000003cf0001ffff0001ffff81f01c000fffffe000000000ffffff03800000407c0007e0000401f981e00c1bff0000300000000007fe00102000000201007ff00001f000200003001200003fc000001803c00021001f00007ff8000006003e00000001e87c03004f06c82,
0x1180000600c0e001dff802800bf0005fc003f0078003bdfcfffbf39ffc1400000467f000040003c0060007008600023fe0000c1fff8000007f00ff81ffe001fffe00003ef70801811801e00003c2fe004002043fc0010001fc0067f0e9f80c7fe001ff01bf8035ff831fe367a0e0b00416003e000007bc381fffc0dfe7ff81ff7dffc70327e0000060060060380000001bf800000c03fff001fff0000001ffffffe00000002144082027c0487fc0000084000606dfc06718601043bfe01ff0007f8ff83f807c01e386e0f800c00901e1bfff8009ffc01fc7f0ff3bff3f06001041f803f7c1fff01c0de1f7e7ff03feffc7fcfc63ffffff000000703f80203fc00081008201f6000c1a0ff801f01f0607000183ffffff800000001e00108107fe07e00007fff0003f87ff007ffc007ffe181def86721981fc1f80000b83c00006c001ffe00000001c77ec0ffffffc0000005f800fc00e1ffe001ffffe00000000fe00e07807fbffffc1fff007bfff07ffffffffff000000007ffe07bffc03f03e7ffffffe0003ffcdffff8fffffe001ffdff7f8800300000080fc00000fe00001c0001cefa80180000800000020038184024200f0060200000000000401e00000000001f000208780e0c0210000803c000100180700bf81f4ce0c018041000003ee07f0ffc000000ec78003fc1f03ffe098fffff80301c000001103c00ffc000000001ce01c000083800a67ff8000020fc3001e03000a434001c007c000000000c0060001ffff800000000000000e0007c00020c1ffe000003fe00007ffffff0000000000000000601e000001c0081ff8000000007ffe000000003f80000260c063823f0ffff00001bf01ffe719679238000f80000700000607ff80001ff800009f03c00f00020001ffe0000001c08fc0000f000e00000000003f800fc007fe000000001fc00000e038f801061c7ff83f9ffff801feff07ffc48018000000000e00001f0001c07fff00000001f80000f80004018040180f0000000000060ffff800000700fc038000000001000010300000f00303fc0000000018000000070000000800078001ffff800000007ff00000007ffffffffe000000000000000000000400000000200e00007fe00000000000ff8000000007c005c50070f00109ff800fdffffffe0000000000001ff0dfffff00007fffe0000f703801ff0188080c88006238000060986e42103fff3fff0c407780700e4000000f800087fff8000000000231ffe7f00fff1fffffff00000004700fc3fcffff8000007fffe003fff0037ff3ffff07ff9ffc05f3fffff7fe00000401030000000003f8000000700000020030000401c07803fc00001ffffff00000000000000000001fc007003000238000380f0000000401fff0000180041f80f8ffffffffe00000000001c4fffff0001ff800fff00fe003219800c063800004f8000802f0038003ffc0000040f0008af039fec200000018040fc0001fe0000000014c1cc2fff8dfe078fdfff01fe1ffe0200502000a8001e000409109fc0000187c3f80430038078000f03c705818000000e0c0003fe00000003dca8c7f4fb39f0fb7e3bf800803f8000070e00020401021f80001838000066bc083380483f00c08bf8000fe07f000e8ffe0000ff807ffff0000f83ffc0017f0f807c07bff8ff006015870000c00183f8000000125c5f027004033c400801c00fc000007ff00df01fdde19fdfbc003c5ff8000fff8003fff80fc7c0ff9cf3ff01ff3f833f7fc3dfbc1800c0020038180000300c0000000001308e001c06000800e01c2fffe0000162640b181c3e0000200030070007012f85ffff0000000008bfff8008ffffc00000fff00000ffff80001f63fe03cff0016ee3c78380201c016002340f0003c0000c402000000001f00000c0003f000000fffe00000000001d0000e3cff0001fc007fc0000470003e0003001fffe000007ff8003f8000ffffffe0000000000700040ff8000f3d3f07fd1fffe1e7e02b85fe001ffbfc07ffffe0000003ff87f0fffc003fffffff800000001fffe019edf003fffffc00003dffff807ffff1ffffffc0001f8f73e3ffe0007eff7f87fffe7fff000000183e067fe00000e015fe0001f000f80020413000001e060763ffe001e1c018007fc0803807fffc000000059f80000033fff000000000ffe000001ff80001b800fe006018c7f803f003c0300820cc7ffe0000198c0006000000230160ff800003801c03f8ff78fffe066040780003c07c00ff00001e0013dfc0ffe0067fff03c7ffe00ffc01ff3dfdcfff00040ffbff07fde02620000000183cbcf8000184f0ff0438a0f0003e027fc000050083847c105fe000fe03f80087c00003fffff00000002df0000021f0000ffc00001fff00104e08033c070b80c01e00f004600c3421ff00003f000000002000600003f3e003c041fe000003f80000000000400003f0007802001ffffc00000000004e07e12dff80fe1f3e0eff81dc00560c021ffc000000f087cfffffc00000038fcffc7fffe07ffffffff00000077ffffe00007ff81ffff07ffffffff80000000ffdfceffffe0003f9fe3ffe07fc680380f203fc0001f00020fc061f18011840ff037fe1cff0dc3fe1f98180b81003ff000010e001c23ff00787fe001df07fe0004f7fbffffe1f807fff9fff8000f9c1bbff1e70207000f627bdff8003fc0010180e00fe0001000101e0007fe00003ffffffe000000000001cf87f3ec03fffc0067fe01e023f87fffe000007ff000fffffc003ffffffffc00000000007ffe000efbf01f8de7fffe000fefffe7ffeffffbffff3ffe003fc1dfff801ffff801fffffffffffe000000003f7ffcffffffff800000fff007c7ffffffff0007fffffffffff00000000ffffc1ffff7ffc00ffffffff87ff7fffff7fffffe003fffffbffffc3effffffffffcfff78025c00040f0780002421fe000460601f80001e0008c000f801fc00000020040b986ffff00000402001f007f800003ffc040380000070038000fc0000400c03ffc00000ff007fc1ffe0000007ebffc003f81ffffff0000007839ffc0000f7ffc01f804ffc007e00000ffffc000000000ffe000003f001fff00000fffff80007ffffffffffff000000000000000f017fffc0000000007c0103fffc00003fff0003f00ff0007fe1ffffe0007e003fffffffffffff0000000000000000ff0f83fffffff80007f01fffffffe0000001ffffffffc0000001fffffff00000381ffff000e0ffe003ef1ffe1e3fc88406c040047180082081e080000003af80f01840e7fc0006dc3ff7fefc3fffe01fc5f80ffc3ffffff000013ff3fdfe77e7fdfffffffffc67f00003806000fbf800018060082020f0021e024301e0f047f00f0001040100a7870120410c00000000040001011c003f0000ff0000000000ffc0000000007e00001de0a341005fe3f3fe3c1fff803f39f1fff0007fc3e620800c7a00420001870600fe000000887800103c0000403003050800107010004004000000000023f80008f800000180000000000003e00000000001000001fc000003ff000000078000000001fffff8000000000000602c1008188fc0831e78703ff80fff0000000706ffc0000f0001208c1bf800000301c00fc000001f8000600f99c682780003e02ff1f9fc003bf7bfffc03dfde1ef9ff00040291020f0403803e00001c01c038001801000006000f00000000fc000000f80000003fffffe000000000008403c07007e0fc3f8007fffe00000ffff8007ff80001fffe000001f000006000f800000fe000fe7fff00000007ffe00000007fffffff8000000000001fffffff8000000000f04243ff7f8f9dfc1f81fffff000000000fffe1fc00fffffe00000007ffffe0007bfffc7ffe007fffffc7fffe3fff83ff7f003ffdfffffff03f8000030001c00020004000000180001801c180006000f800000000780001e000f000e0001fe00007fc000000781ff0000000400030000004000f03ff00000000f00040007800081f030006080fc04070fe00000010700181fe01c07fff000000f81fffffe0000000000001c041ff00f07ffff0000003fc000703830fff00007000e0325f801e0006004000000000006004007c0020000110010800300ffe0000010003fc00018040000c0400e00001f000c999fdf1b7efdcf90844000000000000c0fe77fff800623ff8031fc02900080084044419f003807fc006018007c003ff000004180000ff800000007807f000780007c01e07010441c0006200181c00c003c001c0001c000600000200fe0100000fffff0000000001ffc00003ffffffc0000000000000000fe0000000200000380f803f8001fff0000000003ffc0000000fffc0000000001fffffff00000000000000400000001c00000000003f000000000000000007001ff0000003ff8000000003fffffffe0000000000000000007ffffff800000000000000000001fffc0003020c38f9efcf805e3efe2201601e0603fe00007ffff80000000000007e07f000007ffffe00000003fff00000011ffc7fc07ff00007fffffc0003ffffffffff000000000007fc1ffc7ffffc0ffffc00ffffffffffe000000007ffffffffc0000003fc3fe1fff00ffffffc00003fffffffe00007fe1ff03e7fffffffffc0000001ff8ff800000008400003800000000000000000107e00000003c0001fff00000003803000fe003fc000000fff0000007ff80001ff800000000000000fe000001c0e1f07c0001c00110004180106000e00300070001c0c0800607fe00000c187e000003807ffffe0000000001ff80000001fffffffffffffff80000000000000000000000f000f8ffc000007e0007ffff0000000007fffff000000f203fc00000001f800001e303ff000008000020810006000407002000000c00000000000001c10f001ffe0000001c003ffc0000000e0000000001800000600c1e002001f000003f943c0399f87f00003ffff00f7f9f1fffcdde00f9004028018000603c00183e001c1ff000342004ff800003000008001c6003f8000fff000187f80000000c003c001effff0000000040f02030003c3f0cc7e1fdfe1fe007e1e0003381e0008fffc0006009fc00000607fc00002fff7f1ff01ffe7ffffff80000fffc3fe7ffffff80007f1ffbefff0001fbee7ff830641677188013f0003c0003f000002001007e01fc00018001ff8000031fff01ff80ff01fc00610c9ff80fe0001fffff0000fff0007ffff001ff7fffd7dfe037fdf7ffffefdfff00300c0c0008000401c0282008000000c0700f80010c007c0002800145e0303f800007833c04188410ff007807ff0001fc3dffff8001d64002001c80871,
0x606101c0301c0018240000000000000000000000000000008000000003c00010800fe00300403c05e000f9058001201e001b08007f80007080b071801801e001fe00108888000204001c00300081fc380182383001fc0103c4060001000a401c01c0c00478018000181006000008000000218001000000100000100000000000300082041f00031005801c87fc06fe7207f0000be3c00fe1e00fffc001f800001ffff80011a7c61e040000403e0062423001803c3c0697981e7e30100008006f480420786205d340000000000000001000000000000000000002001000000000000000010000000000000400000000040000400000000299100820400430300c40e061f1cde0c0050e0401081cc5008001f3fc00007fe0000001801cf00700041fe007c00f00306400807803807e01c4102f6661104042107e0000002000202001c01ffc00000c00000fe00003ff800010600020091c01c01f8001fffc0000e1f81c460003e00030180e07380007fff8000000fff000007000063e030308004ff00001f001e001f0000fc0001e01001c0700000000180040038000001e00000000008000e560045ffe003c381c7dffffc3f08e09f1c040e0301f0381dfff001f80018f0013f460fef800800020030000000000c05041808000000000800020010000c030000100004000000000000004004006441d30440e0cc23f0c03ff800084509c131cf80ef87c47807fc0018c23fc19e3f8027be08701843f011c3003bc05e001fc007fff000000006001e0003f0020b1c01f8000381f0007ff8000fffff800000000601811fc0001fe0f1c07ff8000007f81ffc00000387f800dd3307fff988b000ffc01fcf1fc10f5dff004000040010080020044007e001c07f00c50823100c0000001000000008000003c000080018000001800004000200001c00000000038000000000401c5804000301070070180c0007c044277f83ff80c6dffc3d8fe01b87f00fe0011fff7fc1fd70ff7cffffe178cffff800007f7fff007ffffc6f8fbf3ffff3dffe2e01c1e2fc10fef83fb83ffffc00007801e0000f800000fff067fc1ff807fffc000700fff00007fffc00001ffffffff80000000f81c03fff800007fcfffc07f1fffffff0000fc7fffc000073fe3bffcfffffdfff87f0e3fffc001ffffff8000003fffdffff0ffff7ffc1ffe0effbfddfffffc40000010000400000004280b811c00212000000040000030000000000004000780000000002004000800001c00000080000000480002008000700000700010020008010201ff0006001e020581000000813c7e07c3f6ff0c00fe0307f800076ffe0081e00e000ff1be4703c3ffc01ff8000fffffff80000008e0feffbfc7ffefddfe7fe3bff8fffc0007f1fe0ffe01ffe7fc60f6fffff8001fffffc00001fefffe0ff81f87e0fe0f8fff83ffdfc0fc727f8007fff80f06ce03fe03e03fc00be0ffe0fffdfdffc82800000403083c00001f80001e00022004180090006400400e1c19001e1022c5ff0178011f806000a403fc002703207f28f827847c078ffb4f45059387c010301c301fe0007001a15b30ff0040e07f9b786024050400014c9c0000000c180780000240080000000006004008020020600001040f8040c01000040401e000fc0084300380030000040000906c0f9400044810030006207ffe00001425080000000023007813c083f00000008000800001a10202380001c07000c007003f0040306006040c380e008300000023b204084023e01022407804e032b805f07f0008849f01b858187c018120f801fe000034284e7c301f0003f8e0f84fc06f08071fc00fffe0000067f807c04fc003ff800f80ffe00ff807fe018d3c1f22f0f81cefb24731010020050300000fc023c060220101ff80f010fc0003f0038ffc000f001fffff000000101801228080f9c3f8603fe0044f00218001cf1f801ffc007807fc3e7f80ffe0001fffffc00006fc060187c000003087c0409811061f0265f1f807030387f0001ff80003fc6788ff03f83fff80007fff00001fe01f040b0e03f80003ff80307e007860380dfe00003ff01c684393c01fe0617078441f0167c0c007800011c4601fc0000005e1f0010c008708007088003001018243001c0011381600403003a607e003fffc0001407f000003800fffc00000801ff8001807f80037e0c1801fd42606020e00222806003070018000c56bfc0000000012c11ec07ffe037f0200000004138100806047c0023003e080e00001c0101c3cfe1f807000800700000f03e1e0a1000fc0f803800060060110001270c3821013c38707c1668fc0e3a7100e00d1f1f03ffc02e0f84e630a1e1e07f9f3c7f9443e0033e0000fff00003b0fffe0190ff00e03fff01fe0ff0461effef39400703005008f0203030201c0ff0038ffc000083f805ffc00821f032021c1ff000387fe000180f87fe0200fc047c1e01fc003ffffc001f18fe0102cb860f990a10ef871838075f3f89c03ffe001fff7bffc003fffc003f02c007c20187fffe0000fffc0037ffe01fff07e071ffe0c7ffff80007fffff00fe0628f07c1fe03c5fdfffdf7f3cc04700813c3c00f08001cc3f1108000002030804411280e130010007860040f0380fe00001f0000200c044781fe120e3f9fe0004043f00180007800000e780080000042f100100c00040401806003020000070800e1f8000000801000401f0003fc00001fffc0000000000060200038000000000000002007e001c00007e0c00fc0000003fe0000003c00000000078000000220010000700010000000000600f000200803fc1c000001000601f000601ffffc0000001ffc00000206000ffe0000060000000000427f8000000c007ffc00000000ff000000fe00210600000000807f000046007f80007c00001800000e03800000000601fe0000980140903600300e078261a3f81ffc3981018600001800409f08781c3fff8033c07f2546de00fff06707f01cfd787fff03f03c3fe7c0000cf027f00e3fc0023cfc3f03ff80010804039801fffc007cbe03e03041ffe000ffffc01425c03ff00ff7e3e1e706e03c061ff000e0003fff000000f01ff00038fe1c00ffc00fe0007ff07ffff80000000fffffffff800000ce07f003ffff00000fbe1f3fe03ffc03ff8ffc3ffe80fc07011e0001fe001803fffffc0000000fffffffc00000000f00c63ffff0007ff078f1fffe0001ffff001fff800003fffe001fff0000fffe0361fe00ff09cff1ff3ffdffdddbf20430070700000700f90201c7ffff0014860ec123ed7e3ffc09a1c8531c03fc01c1e21870fc03ffe000fff013f8bf1f94397e28e1c3ffc0367f891c2009f000407800040500618d40e01f1e1a0c118083c0fc8f8308008000000001000c008011f0003ff80c0820000f80080ff00000000c03ff000000061fc00210052783f00034a010218006020b409780f80603316984992018c31801664e580f1c03ff97f37fe0fb3ff807e3fbeff2009e84e4e082fe5a181f807073f07f806c7e07c007c000e007c00021ffffc00001efe07f1e3fff803c0ffff00067fffff8001ff8007ffffffe000007f0b7fefc64e38fffdffee3fc7cff0ffff8004effe3fffcfc0181902000000c348c1202c200418107c00046000244c0701a21c0c09050380120c7f00303101180e1e0c2020000010043027001020202000000c00400ff80010000f800000003fc000087e000003f80001fff800000000600004c0410c22060078001e0000e0006007007f001e001c00080000e005c0007c000001000017800fe000006001ffe00007ff800007fffc00000001f0000007fc000000088213002484f1a031041c0000ffe000000fe0100380ff0001ffc00007e0001f806209806001004701e03700003800404040e02000108c000c20307c0ee0313800def020f070996183f601b1ffc01c0087f00007c047f0011fc0cfe01ff0181fe00703ff8000479f0fffc00130e00fe001a7fe0cf3e0fffc0000efcf86724701ffde43f00fefcc33bfecfdfff801ff7ff1fff1e1207c00fff000c41ff8001ffffff0000003bc7de0fcce7f000ffffe03c3ff86fff3cff0ffc07fc0de3fff7f9fee450238387496fc0e7fc7f063e03ffc089e008f1e2e0e01ffc000ffc303fe01702c1a0b03c0dffc018c01bdffe9093f1fbbff041000ef007038f82400070007c07cb807c0dc0c30e005f0e207ffb7ec0243f83fc5c04004380380fc0007d77f3ce07ff0000077c70fa24780003811c7faf3d0202641f006038038003c003e00020200001003f0c100fe000fe000ff0000000100300003f800003ff8000000081e00081e0000003fffc0260860307001e00ffe0000003003e000000f803ffe0000001fc00000ffffe000001f802000fc001bfffc00000038ffffff8000000f0004c0180ff00003c07f80000003fe000001ffffff0000000000007f000007ffffffff800000000001f803fe00e1c380851a2841b9b1e11101fe7981c201f800700007fffe0000000071e78fff807ffc01ffffe003f00fffc001f0004030400e0007f80003c003ff80000000ffffe0000007fbdf03fff803cfc003e0fffffe00001fffe00007ffffc0003ffc0003e3f011800f0ff00003f0003ffc00001ff004019fcfbdfffffc00003fff8001f86f86ec19f80f7f8e4f7cee01fbfdc03ff87fe871f80000033e001e00fffc0003fe2ff0fde03e3ff8000ff8ff00007f87f001fe7ffffff0000078ef1ff8001fdddef7fff01bfff9ff07f7c1ffffddf76fcfffffffdffffe7f7fffffc1fffe1fff8037c7fc001fffff00001e07fffc001fffffffc00000007ffffffffffff0000000000fffcffffbffffc71fff7fff0ffffffc007ffff0fffff0fffbfffffffe01f7fffe1fffffffffe3efde67ff3c6067fffffffffc3f803fff0001fff0001fdffff1fc1ffff801ff03fe3fffe000fffc0f0bfc07fff007fffffff3ff9fffff87fbfffffddff7ffffc3ff80fcffffffffffffffdfe84000f0161c1d063cf003100021c0811021806f07f0043f8020fe602580307c00f00f8000707c001470b0083f010f800fffe00003008118c1e2238cf27db81e1d81c04101c002b781f00efe03fc0180003fe000f4703fe003d80e0900c180078000007f800ffe3bf1fffc0007f807018c30c00fc00001dffe428020420c0f0000e000380020c00003800c0410003e0004001007fe00008c081c060f0818200000842040c1f001fe000fe00c0080000700c013c63f02610003fc1e8059e0a07e0fe6faff801cffc07f9ff3fbf87ff03e3ff7fcf7f01efe77fee7bff1fffffff3c7fe07fffffffffff1cfcf87fc7c0fc1ffffffffe7ff9fffe3bfffee5ff7,
0x8030000000040000800003c0008006000000000000000000030000010001c00800003c018008400400000018000040000600000400840000700180101f800006000000200038000204103040000040c000200022000000000000003c0002000000000400008111000070301c00078008000070c00300814007100810c2000d200e0000c0070020400008000040fc002003808181c0c003e0007e0001c000780081221001021243001e000310e046000020006060920080f180700000002100401c00c001006003c04c0100c007804c03800340c0081010009880831060001b0e00e1380100e1200c300e032020010c04426000480c3103050080c22209e430920102200800300060030c47e0008038000601fe000007c0a40e081c21018003c00e00c5b007807024041012383805900003821084100147a1f80011f803c1c03fe00034813081f0003807fc0081e001f04c301b8107f01c003fe009986030180a01c00080481004700e7c007800000c00ffe000f81806002e207b1200c00010f001c2208006030001980800308c04088800000200070000001c0013c000000000010000001c00207000000000000002100202018000000601000e000600000000d000000001060101020f000c00000300020002000000020400010088408200e0000802020020000c00010020800100040000200000020820200700102200202000400040000004038004020c0050006000400003840000002080023001e0000006000f80000001c001e0020c00000200060002000c000004000f00007fc00000010060103800000001200007800004000003c000004007800080c10400040e008038020000000000001038000200080700180220041f002040e02487128802000c700801fc00070304e23e0007c0860003c0700203c081e07003ffc00000007c000900183c0a043200608080c00f04130c402300002063004421100020001c046608081c04020040310008000200801c46080007f000401000f070000200600087c00a218109c03091000c800608043c0003c00047e01fe04c7ff800000e0603980607e003f000e0c00fc004000380001fff000007ff000008703820007f8000001e03e60dfc00000ff000378003f8000b81000c0000f02000060c11c003001f000007fc0000008380008e000c0021c018048642200e040240046421523c011104211014883c01010ca3140304e010fc001087f8063c0007fff800001080317c7ec00d3c000007fff0003278021c37c004fc0004f000f01c00700710980c081e0018182088000c4480301030080c083c081c08707e0008f01c0611c09f8000c3124c233003c1007800ff800007fe00004d021983c00c00c201070104400f803fe020d010f01f07018821c81c00007c01f00003ff8003180010c061c401e818c4810769824062311407e00860474c189f041001c303c02188c1c4000000000000200000000030010006000000000000000800000000030018200c00102000000000700106000000102020000000040000600400200080008000020000008ac020e001c0000000000080003180800400000020003c008000300102000000078000020040000000001000a0401040018000000007004300e000300041800030042080000000c06002000001200404000000800e000006001f80001100008c020000000000020020fe000000000400000040000040020000e002000c0000030030201012284000000060000000902000000000200200700108b24020c60e0044000e0200000020040010000010000000008400a10f0000010060c3800000000000f001fc00000000620003003807f0000e01e000406018000020080000601000800000080180080000040200000000000818000080003e0020e000003c00000180000fe00000000000000408002001000100000c00060000000400003800406000060400010001e00003f800000000000000000084000000408000004400104008080400e000007800000000400c300300078004000fe000000108010080004000200600001800400000001c000380e0000080820001c1000002000f01030010070060121001020401802000f0083804084100c060000008000108003c0000601e0202c4201801c038003fc000040fe0008780f003f8000401807c0060607c00410207810020005f109e2380700180a0c0060c620000201e001800830c1206001800000405400000000805e180420000c2318409f0001b00200228010650fc04020c01c0083100000800000c60004041001808801010830614400204094301000b018000889f001810020020000062118c1001180018806003001f0001f800fc0ffc0108f8018048c0e01e3800f0000800c080030e300824e0200f0008018c081983080e004c03fe00410601803c04900c0bc103900f8000401e00060063800120c3824301e003e03f8003fe10800040900265e000000000000227c00c0018383e01c00004800030038003c0040038300181000001e000e003004600101800c0100d80188600007c007f0000f0000005c803dc1c2300003c1830e0200400180223180809200b38c802500042008600308800000000004401c478cf078e1fc0d108021d80b80047181c10930581c20b8000c0150704000504047c0040060008888000b80000000001e0000000c54e1e0180700fc05781f003018f00203e00018003fffe000008600d13806003c00181c110310641c003fc000183e0038003c0201fe000003fff8000000601c00001ce000100c000c0010000000000c0007060a0213000382c005800e001c180003fe00001803ff800101c02c01c00005fff00000c021007c00000be04003f8000000e0ffe00081e01841004003c04000f0000180e07c0083f00006000400047000321e01e181c0024608200100002c88400100180018030060c001f001070a0070864703300060083030c03011c0800010818c10c0007c00fa0c0370003f00008c040e003c0000120300020040000703004781e00300002183002000001000e0002003023820080004100010001c03c0180ff01c003c00ffe0000c000f800481e380c038001e007808400007f000000ff00000007f8000298e0e03c000ffc0000188e018380203800f0300e0708380e1e1e00101040703000003f800000fe000003ffffc0000c82130000c00780000cdc001f001f800fc1c00780003f001f01000fc00f001f00781e0e0ec2e0180c1001e13238b02080280602400c20085d1070000f1000180221213013e0200000400023802003001604e0002001000e00f03040030486080041c2200303104000006000c0000060000000000002000000000030008e0000048008020400000060882000008000f00200402001c020878000c0fe00000030000fe000000002000010000002101000002107001c000000000860000000000201000208700010106000200000000401800200702000008004840000410400000041078080000400000010000003e001c003f8000000038000000000080000000000fc00e0004000006000004007c000001fe000100000000020000000000120200808c00040000000200020000080000000040802301c12180001084200000000012004e010120000808060050200e00c0200000001081010000000004c00c00018180000000300300c06000000007f800000003c000041e000000000010007f80000041002000000801901c0060001f00018001000c000c0000002000000c0900030004380000080000040001e00001f0180180000006000040003ff0000000f00000403f8000004000000000000000880030000801f80000000080070c080018038000418001c400000020000c000001000c00004002000001810000003800a0400030018000002100018080040104001000000380200000e000630040c0000000010800804181c00c38078002400000038008818081800130180c800c003e0000000000100f00000200001002038040201000780008008000000184300c00f00820004001e00000ffc0000000010000f00e00f00018002004000000808c03800000180004061000000000400010000002000001000020001000081000001003000002083818000020100842000030043e0000000000000000042232000c0002484101100800038116404000002001c00080100000403100004303138738227c070c3f80320402018600ff00004008059807804070800000b081a11100e000070a78223c001c0010184700f0000208081f0001c0000ffe00000c00fe00307c0003c07f800000611fc0401ff80001800300100502800011e0c01fff8002c031ffc0008603001ffc00018380000e0001e000010601f00830003c003fe000020f800007c000000c00030040c0fc00020707ffc000201e00001e00000ffff0000000040f00007f80000007fffc0000000040381e01920142001103000001080c0014000318107f80f00070001fffc000009104f807c600001e0001f00080e0038000002300e2001f80607e0023c02007ff80000c0001fc000000400c00004000e3c0398fc0001e00018001f0004000020003003f0000000087808e00e00020f800003e000100f03800000403e0003c00020007f800640400b8004040060204001c1020038180600000107fe0000a1e01180f003f0004188088000212007e00c0480f80040440e00007000000fc00000801807c00001310c380f0200042082072001800000082000860002018118c01000302001000078003803801e0000fc0001c60003f0100000003f8000007ff8000000000fffff800000e0204002000020d000f0000fc00003c0700008f00000000603f00001fc070001c108300c001001010800021c0460204c000220703000fe01000e0002080c00001c0007c0008001bc001e00000004e30397000f0100201c098000fe00400000300000080c002000608000000000000018284422000c000301f80080600e00103060881a7000e40f0308701871d814702863c0880e7c140c4200034c2f8220c098700f801ff800804000391110420000000810403820d03fc0c4418c01c1c383807c5c301f80030c3c1e00000186c00170147f8000607801c132094003e0040780800009380c3010203000312110000000e0809e0227f0103c01e07c02020f1839e003800c0601e008020403018886001c010c001830018f0001f00e1003007000a000380000200010c1c00220040110100181108020380040382042084504700e180a0482070c002048390004000001808a2601c5000820005628b8380003038e380020100014000042110804102680,
0x6189cd93e84d0e22097453f05c7c00003e207c61f8033e380460b7004280fe0020408138078380000070000003e0490107030c3c0401f800038040c4000c10700c187004817907091c1d0780090b0c283c2458203c001c1e10a198e00c7c7b80039389c6247024030071288cc9f46fae93f1107f1797bf6e3c02fa71b806ee0e2c33ec801101f04c3e04c5b0303ed71c502003e019c06079603020021e1001f8013f006783f8dc4bdcfbed30e399fdaffc9e15933bdd9e9ffe7dc4608e600fe18f701ac7bdbbfbee10885c303023808038006003807802802fc80c0c8e04f062c81e38c089c019ff38f090980f8e11f3981c38c3807d922101c008c6e020622101851108c900c01040c06c0c00288100180070078001c181f801043c70e18002108060003081c000080060000383df8b7685830cfe46490c63ff80245b87e0cb0793383e3e1ffc087d08710ff007e7c3e675dee38fb3ef147cc78f03f83e1fe57771aa478160300352068fc00e01c20067fe0003fcf81fc487d7fd1f1dcef4d9f03fe00ccfa021987f8582f00147d797afef838647c27c018024ffc0c103e0023f0135c50004f0186003e2100827240d901884118cd3818060f90f81c0f801e105fe148f80a4b1f0100001c000c000f003817c008000008102a287c103c000a0443001f81ff0008045e01831cb8840c06e63000002008078980f0184101f04f00400219e1820008024016403e3601381832108001c1801000000038c0d1058200f001f183c0500087ffe000030001801ce018281c185fc01c18b807c03f000f800703fff8000f4180f27f00610001c78007ff803c418003ff803278078017eb8c3840a21807c240c2fde304ca30308060001f00604f804001c0200e010201c1244806081fc130e0781c3fe04d0e201b9f80e2051fe0039cf01833c411e0c1b003ffc01e063f006f0f423c15229c0586644307ed010cbb21eb2101000e030000e030000020011040f1380d100380cc0043830446002000600060ff83880000c4fc001800830003c0c1c4c0431a808c3c20015c74333ff033fe22011181c0e7f07c0fe0181c06401c61f83cfc418f8083e03f0007ff81e00ff000780fff0140db75fe07c7fe7f399e219cbc3fff80e0ffe2e700387fe4c71a223f4cc8feef061cb092000ff18ffc00703fff3e06070006dfe020019f8179a7c3bfc09f3c0002200904923c00482000240010389008048cac2d01c02e3f00d6607e463e067f007fc0009ec0882f0380823ffc00ff00ff803647112003c03f3fe020f808f13f86fcc88478b0f11e7040797cf3002902008080800030003040300480000c08c1311002098603800050a000c0220800600e07fc00601f00020f98442230300320080f000200870201c182800880080e020000003fc0042018fe002007c100700082018200014003300e480003311088f801c0658383302d8a3083000f23e5770b9ab083c2202156e1e097f20422f80c107fe011e2b1c33f2447281f03720c0f701f3c18f9183180e004c0001f1e4842c1c3fe06c2d0209205143261f0440480903048663de0031101de03fc0e4a15378690cc67174814c7580180803800a200f0081c03818447e06018030000004020c201c3088018070080e20000200e01f000c3e2070000e021060078000281831e404c018c20242327a6401805181f0107c08a8ae60438100802f8440310610f1f07c070383802b852e085b3e2182041f09e06b830f07e0081c082114381900c01080c1322850021021809981800f0084413c000001f80a2181854060040043890070000f001800600330100cfc0040285b20718c080183800e0103f00120401df0c0f007870c80018010c0201806042810010000100180700049060260870c0a00c1e123c1c113c704067070800180809c04803a00cfc07f000f1ff002800001060306521800c380c1b2838101fc030983f1c0270038102211838c00fe001f800307c00e3d9a0463c0092c4203020031051d0c0300cc31004723e09ff1f067fc08398030030e7cf0007e03f0081ff1e1fc8f182058203f801801e0a407862582709803f0006099256a6561c18034f8c861bc08ccf0cb6a00e0580901c081c081f88018cf8406024420c0201e04f01f070807813399cb5e11e180321414413807c03f3e23038f1fc044600f0387f802007073001e1c439430e1047ef2fd9000c8f9d91c4f7d605c3f15e27f77783bd1f817e2cbc199e5f807bf8b3b903e0a71e717d91a7239ff1bbdeff3090ff1d4fed301b7d0f59cc30fe3c3e1bf880ed9e8262383035f37bc780fc735650184d0c5a0b8c10b62709d8484c844040458cc04cc81e0189df610080079989fc867e318702010c0a107c0838e03e007c6016014389e1104000dc1c709b87d6411e5a44293c70cf4870d6aaed772e70df32bc3f1f82cc1c66023e3cdefc027c26f087f263e11ff01ff1e71ffde3b7122bf9d831f307f83e1ce7b99816d2913d0008ddfd876e51422b8bc778721f9bffcf7e7f82fe27fe33fe3e3042c21717ff0019fe0df02fe09c00f07f03c1e62780779f80043f870ffe0cee1f9b9276393d3deff3f23f7c8fc1c80d20401108580403100a600040c4e0100412000007c108c19d0030530242c2701183008c7c10040663204c4100040c661a187c4383e0300807f02820243c41b8022340460c467c03f8624001c0e3ff03e205d091c486f386819cf04e078fc1c21fe007e03f801ffc0b4710bf3e01fc23f1440208f1c81b13f1fe3fc404e18c07c033c18101ff8033f007ffe0045f9bf894421886a1ebe01ffe8df0e1d701838078c185c108f30373be037d09e04307c00201fc0007c3c07fe0883013813ff801f80feff0ff12e043ff80061f3c0307ff80001ce01ffc401e3e01003c033c3078cfc071409e73f0c38f0011c3c309c40f8009d1f01a603f0167ce401001f09a0036604d15040702001030000e00e0c1a20841a0d0cfe05e000c081401203c780f084043aa228743c0e503828e0420fc00430001000238078100a081803c0008c00018601f02c01000601e1031c00fe01c001e0490079f0700800f1100e502000104080c03fc0200fe1f00031c007c00000060300788018006003f80040ffe00080ffc0000607f80005189e03f00f83fec21601007a783f87040c2381d08404000011f80c0e00000ff000207ffe0081fe0003f8003f00006000ff00bf8078e000038018fc187e0e383c047e00208000f0f8083c08f018cdc411c9093018f70c0838000b46d45a619729f1a9cb9467dac28ff80eecb45609aedd9c0e1f39238028ed027e3e1ac00976dc3b9e00ff89f0ccc87e6ec7e9041bb93bdc00f29eb008201c102002001f803c0c01040081e0081010ac0604120c2000044101e008609c44180b86409ccf81e0389cf93c106660702081ffc0008e3e0c1ff80051e1f0428c0986aca70c250083f0f05398cf8c47075f100a0c0000008161840e0800095c001f80000483c14949804e01880000100480291003181a5c20f664f498030701860e037e4018003003c7819f80037ff818c1ff071bf0078038c3c09f01bf80005ff9803f003f8000101ffc4cc048106f613658900601c01c37043f003fe398c1ff8034c000000006000020000882000403000421f002000100838080000110c640401c2081001803805005a8100088008000ae420000230e06041e000360f00c0385800e000c607fc00c3003f800399fe00307f000f00407ff00020c000238004004e03e0100000f8007800c0030003801f001f00700204e020e08227800807e0f043e0f19ff8070c07c178007001f8003c00380ffff0100ffe0000387fe0003e1c881c0430404340392fc0040187ffc019c17034f0070007e37ff83c70002785d00001e003e00e008083e01c300132020070f018808600412000000000004000088000400000c2000c008402411e00009fc00080383c00020000c1e0600000204007847c000000fc036000487060600008040061038001fe00020000800000000008800040000000180c0047d00000040499c0400c03c0cfc401c030001c0000803f0000221008200401800e00160010000c048200438270030000000000000000000434880e3c1101a0e000e1f83e0418004701d8180c00f80f0384040004c5984cef2183e00fc0a1823400704408806240000000030cc426408098070063408038220200110020006308002030ac820420c04a6026016220e338700e43082c61e0e0ff003204c04244783a6c730e400a1318808091180081c701a20383800e241cf88e18c1078718f8803e0e0e01fff81300e1fc0c43c003b0707ff800508030301807f0027f02c01e60f176fe0800381c007c003c0de03fe04100f81f03ff00727ff001ff001fff80c1c20f0c0fe103e0301ffc01787fc007bfff81e3fc78f13cfe83fc21c4e7e03fe01c11ff8019ffc00fc00ffffe000388ff00707ffe0007f003ffffc0107e27d9c9402431200064125e0887d3e9db16dac60c78780fe06ff81fc03fffe44f83c7e7b9803e19fff18fe0609f827fcce038029980d87e1c41801b3e1f07007f8003fe01e3fff0203b8227f03e3b003805f0300011f8007fc1cff83ff801e000f038f839b8c0600061801ff01ee7ffc001fc00f8cc07c703f712180023ff83ff0707fc57e310000020030100000802080000606011c04008401f800011c0060c8030fe030060401180000000000006087e0200609c0004fffe0083fc0261897003fc22008022408e1f0001040009000600100800000400021007984200f802c9800d800478006007801fe00c3ff0001e0020f8ffc0000207ff0004007fff800000f80007ffe0010100801f800100c000e00c03c00023c0800000f80080b81c20ff801f300ff0130870803804c0010c1c4c3d3d39e1f2383c9d8482f80e1c1ff0dff012483010213e0003920738023c001f09fc3c81cfa78ff0efcfc1903077e7001e07905f20c4630640bfc1fe05cf3020709c0023b97f62000000001008000000010000008085000000000020080800e040904034f04100007c143800001fc003008419820404e08781007000000000000800000000404002006001130300000420020006045c210080060000000010017000130200c02607f000007803001003e001003006000020407030c081802000a108818816098205180000f0c23f01963818118c4251f02700bc5c19fc2010b8080000dc40384837237efb060e1000e09dfc0e04f8814c02703081ce280bdbea10052100d0b2040000000040000040001000082080100010840048b0001000500000000006000010030000000200004040e400000093400000e0003e040110cc43805810c,
0x100189020008002060330a0c03e3e1c331187055f7d420240078fe374800818084f860000442220011ee4407bfff4cc016f0080203810780eff420a7e1ffe1fe1b1f7c006fffc480021a0040c0901f8c7fda3603331f93082dbbdffb60601a79ffe247fdc78ee7c7fe6fdfdc00021800020004600400000002008200040581080021060981e98800300221e2283910002818000005225c00d12c1c019d9e71f7c02080146000000100038006900000000000000837390780005804016800880003487c24701243c100063303281b41d40400000040400030f00c00004800000be0000097e130deff0008000000400102843033804667500001808005904340003000881f07b1bb082f187be058179f861404cf37ff00006107000000708d061b41fc1042084fb833860e764c17fa180e24014f9808634039071f704024000000c400b731011c0230802c480c00279e3210019d13e81d089f62a44813c7b99c141f8d7fffffd9fffbfb78fc0c410f81004701f00383f7df3000175d9ebfcdffbecef81e1fbf39f3e4ff77c3eff9bfefdb7fdf80000400420008008000000200000080010545e18e001802110844000230000050906021600802008e041204091c0301820840f485f9fbd00020000820c000480168300020f304204420002001c01000880398080f01041c00090b1031f670ffc7828803fa0005309c43bfd0068e0033fe3fcdbff77407db838203dfbf03cfff7fcc7f7ffce5d3dfa34fe0bce4002cb1dec623c0e00c7f81fe05ef118603f1c1f0e13107f3c1314f7e4203ffcee6006f3f007f85895f1ff78f810e4c3047c77fe7e20607e3fffff8fe47fffffafdffff6fef7ce33fffffffffffefff000100010c000086000800000000080082b00000400000000000000000000000000000800000000000000000000000000080200201000000000000000000000000040088092010020013b21000000000060102c00e1f83780004fff90000663fb004f60007021a040100000c0466ccf8cb883c006c6e0000200001f0010c000802000000000002008038100418840001000000010d102343053800003c24d4800021030e0078071000c0c00470c00c0000003e1000400102001190212380078def08044c0377c1000081203a20000d00153e0000008010e03c04fbfe0b9ce34f801ff9ede011f79f806437fb8fef400000500020000000000958000c0000080a381840000000000800010410139000000403c00040000000000a800000078c0c06005e00000800068b81c0cc00888200de0806c0008e800603bfa4f0ac7fafe0061eea002a8c00000000267df8004bdf8c8110001000849b011bc383bef875e090403807e1cf800e02503402ca81833dd7fff77f44483e1337ef18ef18e0103e05e07200007301481fe3fe7bdfb4e000fe7fe77ff61eff00dfcfc26f80b8b80710000047fa52ffc49f81a0c3bcbbf0fdf734ff7bfc010000003848200800bc01e1801002180000006241c0002020800002210810a8800c142b00e7838684081310010309e0050010220118022006480240050009000002911c0000042120400804c40e04004045d196002378010628c00001266700719d1140000143e38c4f3000000e00414f0401188080201090c0003010400e0c007040376008b45621d2200480b1908b387404c9f191f80010430080205c000003e18ff87e01f500cfcfc006f20a0ba5101024547fd131079cc0005070c80688a9336040d3a0f907ce5bf8a22d244200189008d34467cca010080000b80df4a08c601c834278071f01907e1e0ffe94bf1b18201080001049f61303790cf07a4040c9f0c30c01802053e3028e3006ef040d41cfa070761fe09c01f8380fd83904fb7c0185d0129f884ff2b39392312ac004000700000831f050103e7801002c3160fe08980e02f87edc3008f9a81644a3783db10bf807f30cee77813fb7c4004fbd067fe380e1c1dc7fc0c7fc0df39ee673bfcffefffbfff77fe1c1e1dda0987e0000321010018c57c20021c6f80ef1788e0679870fefdffe11f3ff77f0e71e307027851efe1f7c79e17eff1b8f825cff3f4fd7b12171badcfc7fffcffbebfe8000000002980003b80000a000bf603fe006000000000081000400000000000000010000000002002700002038008000000020108800040009e14c00001118000000c0024400004c0024001000080000380003c00088400000000000008003f800160808000060002000140000420180000188080000000000800030080502000800000000c03e0008000202007e0600000800110189800000067c34307383e720f00e3040000002e0227d0006221006383e4000840004c054625200803fc620824000024c0000400c00509dc000c031f00404500011c00000000050800000800001400ecbc8020209c0200582001200200020001f5800000000000000005801c0102004001000709c387c42000c030130c1354be006080c1001e00000e0800000000000000084c78f110010be020226380241c70e001000b0f8f04900008608f2091e0010b9860023866cc010e901a00124721f0b90e000020480980038a05ec003e00f000203c064f40020000007c0010280e00c0120180002000010480000060e0013fc000d32c300001800015800040400180040000000187ff07364040e180023002098042381db099f0c00082000e024000020142883fc04c20019c1f80003c7c1f8380048040b1c502330800000001c4580fc839bf30123f6027b83b3000f1f87803cf87fc1f00185fc7004094042110000bc11dc8d000e14a6050000003e3e8828000064280004004380100038016333c401000001000ff0601e70f81e0e06bde2300780f98a38000007800d21f1fe038002690c023e2f08804ac30482051020c3340e01db22001344c7029ddc9135da0c39dac1800398e00674d0010a3c39ee20000ac01cdc01cb0321ee077a02f9c79802a017106efb3470800a00b419870f33890ff302d101883c02ed38fe98007c1833bd8f0403f80e7b8836011dcf03c0140521dce3f380ffedfe03f07c7e03ccfe08210fe17fa00000000060af383a3e00000808ac30f7b80619fdc0836479d7e000c207807ef01fe000803c000187c700008011238800030002154df1f5041e44e7823e401c0fb7098d88061ffd214c280fe0387c0180f1f1ffc307c038e088f21c8080e04466f863e26014f31761effd200779c03cfc1fecc40f3b0fce1fc566092dcc0b149efd10a002a3e0f814017efd827120004011f84e07081d58248fa7bf9f839fa963c37b7f13e18014813e6ff0234001f04fccfe80080e07af9fd37ff7dbc3effff00000000018040610404200000200000000000008000001800004000000000010000000800000000860000410000008000000000000200040310810040001000000000c00000000040042800062008206008c78880c08073052047d3dcf1e18987f003f40850048011408406941800e0500400f10201000124000880002c0f006883808000000140000602000107800400400018008800c006227000050e00070003c044030c43060000e1fc200d0c00e71b025fef8000dc0023482b0f07fda7db93e7f3ec000106380060010008000010012c41b5000001074290062005fc0300c050300040000800302031e01e18c060804cc09032a14a209010000000000000010036051008018603e03a802040820101c00c00f01c80007c080000221800700201605204080110c60804042060070a6000011ef06c0001dc03de00277f801e1c013200891f0780021e3c07800e01040073f0060f800f0e0e01807c38601ff00810ac70f040600004708c20038147e03805b8ee2ff20cfc1703ff87018fc1a7f94c94041003174d9140cb1e1f7fc7e1cd8d6ecc23edfdf8fdf83c000173c861421cf964fcf00697007fc3e383f099847858301a6644020d03c2c1fe005c70011c0f80026303858fc3037c102600195c03a41eb0d1fa403df98f83835ef84fff6fffecffdf13b07e00b622006719eee0df6095eff83b8fa0fff23e307fe11fc000f838fe27fff9cf33ff097cedfe1ff3bfc7dfc4cf40ea63fcfbff9effcfffde1bbffe7e00a008000083c097c0d2003fcff7846fdd9e1e1b03ffee83c7341786f2fdff5fdbe19e3ff63ffa23f97eefcfe6fff0000000000000003000000000587808007e080000000000000000000000040000228000000000100a0000000000001800100080800200246000010100004040000000000000000000000000000000000000000080000000000000000181e0060000000000000000080070040000000000040408000000b000000000000000040200000000000000003082c400000000000008018081000040000000000c0000000c1e0300400000003f80400300000000200200180018000000030180780180380000080001000060c0c0087801e0040002000000082004000000000000000080040000000000000000000040080008000000200000008004163000210100014e100000007c000000805000240000004010a010800000400381c002000c0006001000000000002000000008000160018e063004001e02c83ee7000000000048c0100018070230000000e42a401402c4010400338043c0e4f7c00100100450302a85040335000000000000000070003e1c70030d300003ffece0000010e0096001c07dc000018779c00018f38003f001f0f3e3e34e000e6382231a0e837cfe188000cf1000ce51821c0c00bcc000023f400000008000014448400362e39e247810000238081a018010c4003fc0038780f000007c00700000c7c007f000c9e3e2f03070014830041c0ac23e003b37fc0008c780cc1012008040188c000e10846af827c40000000000000000000080100000018600000c0800000a04000c3001004248048702000100800020002e004e080800001800000588010780000004260080a023c0000038804cf3803001ffd600100000400000430000001800400080c81ec200500400041800000000000002060280000026000080f000020010601c667d80000002080041c080810c170211a000000000001025001001180103000238700101feb2011f200084400d0000800008058006000200400001e0206408e0001e48fffc041f0017d80001008704010000000008200000003000000921000004002013010000800500464001032400a26003c41c89ce00105ee2800ef49020080000000000001f882a0802409e379f88101263300783f9840cc65e8470034148a23cc0b908173011ed70ffbe0004d980125fe3a3e001fbef02d7063c208bffc3e2df01fff7b93c04020b7f78f,
0x8d4422c9d4a7e9d214808180000012200cc00a220c008002020000000678607c08041c262039c1332811a26000100020008a66200064c040104202001000000002c4029310001a060181243a0140c21223018118c8e000c1db00040000030004004020201040102201c840002584875dc18c8818d002700821806448a3007c81800c93d00e000f5fefb0fe550425809ec400c21e42c0134420020380436009063ebc78431c67938692a140090a110bd0ce11ebd4881000501c09181804184418c406001f0947a002dcf008b817e2b82223045cf23235818e0e03c3a8a5030e508759e624400c0404808018b00209c0881383004a21b80b4626736ef8fabc12bfdff27fc069884115140404021e0022a003c2200470e7f190e6fdfbfe1f7081c48c000f2006a064080181090bea7104588ff738e280003086d0c8ee9003401ffd23ec6e09f0c3f30162c324038e145581dffe7bfc5f621fe2de1224c8044043e2e0d2010600040c000421022008e0208000800f8a608010ba672e9059c3d30c600906198000c00c024048208f8640207e0c000240303039e05710703020811e09306000202200403204018c1c2210a0000384820302cc916018c4410128e3001a008066447c0008000008d118e031000e42067882c0c1840011598381c700001823886004000f340063c014348340000001000019032c61945a83002e0000e171070885409210000038000000182000212010860002c00012002010201e021090020001a113221000400181fa08081860222000108861ce300822c101820c0007c000b8f060706004c0800c6001028b24007017d80180102007e410704600002000000000000002010000080000005a64c2c0c3056065b7c19381109906101002204806498202cdc47903c19bcac19845e40030e7f982254ce060332011cf92601c03f002038fc48c431321910bf030102220008200216800210c8c1cdc7a1828c1926001c0800bc60263fcd8853a0a420001207000a32c00050203900080022e02001210206003c5a22080a21404313b4181a0e2c1c060371f930e02137270c63e608288002080b118430a1803240419f081820787e1c0b8380608380bd36e24d01f633f9c82000049960278066bdcc01a03e00c3fb06c000200024e1208180004900040c4dc03000001cc02000e6001840010040804401121026102310a3b8dbc9d5bb8ea4b1007e7e4e34e006312a0309a92c913878b14c3cf885c670803f03fcd7a00f20c240453f838000a0b01ed27e8c10723c0e261b9027846618601808120004149dc824640040240024ca90105e09507b3f313e71941e7bf072bf16cff144eb46004cac00261780403de0c7e2701192e7ef2fd506f1b617b2c800000a0103237918ecc00cf1cc65cefc5181089e30003f808101b0007e040980610001af10105007892c20800d84043800be107b8018500a246487e0d73c0f606700000000058119d008480180770020118700d80001a08030430312010900400011040480607036b06e8104850610300ce1898801182580c84bc84a110092058b240c324f48f8d0ac1303e9800cc2346cf08004823024e00050010c4601000b8c9b01810034e6282e00800000041029a400e00240428c008806470100800be0201800e0001e10c1c005c80100d13205003100e0120810070364820400f0f7c840400110363c0001c02008b888c09a0330d804000006001c00820088c80532100020037809000c00700000406c00014040100420051c24d650c1250030f8fd0fa1821810a1b1349613f1c0210206460098000e00906e460824803838e34812430840204003b30010e32e3845c5801143860007890430078301c0c05d10202090484ec0e8402688e0240094820411008084c0928803f00c385f80c06084f00e381c030f8102c1c8100c40de00540028183000505b00006a2086064f10ae200080ef018fa479810d9425060113c037020203bd10a00020a0000000000000000483018201e0308870000084e0c620631c6040007828900000040620800100c0e0240000810c10c4c00609003e4419010c004004c401000100002081c480800200002200004216fe09f308501206023fe7711f608c3c5d3f310000301e06ec4d2988460ca44ae10e899703308042090c03800a62040609c30124800f063878000020ac14803a3cca830d820c8118210977f804ca49a5e00209d11102106130187d41c1227511380084644962081810c948224d8092440c22007c080800f2ee042000010028923c3913f007c2601c7d5a1b0008210e083208050a31cee4a7afbd80600048eaeea9f42b7e10c4224e182c0c01e31d9860980418e1467744253a76080007c50211c7b89e21c0027c0bc23e48900a38023090f823bb358b88e16c04c9eaa4fc6fa13f7eee8d0b12cf13185279c00395c0810139a003c20048600d1bc09e0dff8b18dbcffb6fbdde17b4cdacc62399da3e4500828800018106120044c00a23a0072453499043fd28050240c9e600861d81901c0182e20c9c0481e0e008180b80877862800c046040065c0134508fe081f181d560c99e22449a400c10084101ae2d8a1a09af574f6ffb4d793e9034d3108309a0c410302a81cc00092b017138820c63c24813de032f180881e0a0820381c214800073d0e86b378866183023304d1592666149c160401300444340410e9b215008403127eb7806284f8114001830439c671c03e31c427a000c0c0522e008e7a7dbfdcc8200c22d8738aa038013067fe68c70810007382866031cf306633f0100024340841802300204000000210000a14438049040483980b065d83b8007f0c1e2600008223f08ec0c00702087e210ce5e0838802043e067c2409803070007f0200080130419142030b3100a25821b8c2458008b0208281c036c1ad0a82a4e05210c042010b80032046ecc78c700a0cefe5c174190f55e0a76233e000fffe57d8cefd87bb76587ac0e88000ee6c0ff7feeef7fcfaa374d83eddac3067232110840940034306000446b20037c10600086480089830a1000d309e8270c1803df1de8401c4280f4098a0e081b01b238c3010102431910c19078013ce8c3431c4012a605304071e7e398070010c1810607c03f0006424f977175d92478870ffbdceb888468399c39669cc31b0400080610185e2009803c60c180443c07c0d8d8030c43c079f0349c860403077501618011c0208c67d08261b00013e12e3901a238086f439e4aa83e5f337250ee1f2c6471845c5078e7801006d86807fffa6e7b9e6f5e2a303505c526a7c785c001000020c18118060c0001e0491800c70230b4725d830106004000002221ca80246180248a49101ce38200a000009601c00080e469543004232630200c21844448323472477718237001c794952b3041978c81e71f81f000c00e21f83e0281bec0000000401488080f0900888097000413600944001115000098ac24228c10306038d80701042b03c42e53001906c41404020408408c0c4413b1801d3480408817401df7c79830be12f1300710c46003803e5b964041303045d162200081c3c0fe01206300ca0081f0001102183001c00000800000010101e0000002c0c303400201800802026641001018304a40441c0c38510049dc00100029a118001280980202238030840800780488001700e840004400000288108188080c30113c090c80b00608088c002061e21c206338304040c038027088007820620700981907004b8030018010078000018003c01f00e0005800f0000c1103c22038b0c104404685d2c00990005cc060c90022f06001c08300020e040e60088109c070230018180e0180000001008120002850100040271c060204010081e2f2001070408000200000020390000000000020000100082000000000a0000000041000c00c004c243ea080420002036820f0822472402c466386370f019107b802e131300018a00c78a38000719ce0304002c043a4dd6e7143f40815280080302100714100800a0080000006400c0800008101318000a49010200200000206603c0c01400c2c10033e000624c1c20004060802804201e1000048220210003012504804e26401000009000000412854860308401809200d07012008420002118180c0c6004020030440080602008010010c214060000000000000000a18e92182e6b5610ba148c0f804ad814711b03208101e0011fc22140809c32a1ac085601c10180cc0c66c00a8c9a3e01c0ef8640961304116470402c28c30e848800a1048d40040240011004242090210c44d9c20c46084e66021cd0c601c0582e0800382203f80344c0c03f01c5c28080303c78000f149c91bcce9fd01100301c073c1b2001f3f980d6003c0f3f0c0097c0700007c1fe03825b58ce40b1e6218221102e024603c0430403dd0f320ecb21c41c3a230871c381e10817077047e040e380ff000fffa1630bc04478010038e01fc003fc401d205800910000000004000900083000888a101ca643cc01c17001c201fc01a2800230008781080fc000d801c006003a3de10600b4000700231b8045e0070e07c3000003011f802180001800c3100122000400ff801c7e00038018100020011800000108402f8067c2400980f0014e10c31e3f910138400b002008300027039b80000220a00c1332c0f00709908b993c4503a7e1c7f31a8e421134f0480ac19e0600091a29d0c3430980c2003ff303400053907844bf8188fc10c081bdcf56c495bfd9bae7818b0f94468200089042100608240c10282182000044e39f007c1f01b82300094101012771e100926070118700826e0203c006470ef830063e00f8000a030040f1f0010000c0c0e00838c089300b101e00028020074807870c54db0f03ff0e88001ee6e4c740438010a01008812bba11801070af842fc61099b83e0980d042238e31e38f839e1c06095bb009cf103133d885e01861f203d6c2cc41e7718e2000098b800c0701011000130801000007008464018290f903c8b2f4e3086d5a8971bb26b067fc4b9cdbc0bbe63f1786bf8aaec30a181780bbc2683ff21efab83d181e210fe1de0604fe7c1044a280443109000b0081192518208e2a69283ac508200a0b23eb6c904fea829e18cc2ec40a80a002119c7c60174414008ce281f30800e55e6819401ce0832f560181848805004204344f29f8170c78dbe39e626078e46f8c98902fc1b8c94f2767832ae013412c0933731986038c00421909f009b0de18f049e004c08600104a322400d901000004802440769d46fb06034733abb653accdc9e340d82bc2e15ebec680080800105a34578008010001d3a00202048818b976420000000e0a10a62c9c2353400840,
0x400000000001000000000000100800000000080000000000000000000000000000021580000000000000000008000000000000000000000000000000000009000040000000000000000224002020000000000002801a81000000004000000000000000000802008c000000000100800000000000000000000000000000006000000000000466800000001002000000000000000000000000000000000100002000440690000000000040f80044801002190800000000000000000000460a1802fd7c0000000000000104c00000000000000000000000000030000000004c040000000000080000000000070000000000000000500000100020000000001dfc000002800000000000138380000000000000000000000000000000000000000002014c00000000000d4c40000000a84200000000001000000006580000001c000000000080020000000800c008000020100000000000000040000000000013000000000000000380200000000000014004410801024408000000000000000000000014002c000004a022114840160400000040000328000000000c08000000000c1000000002298000000001000000000000000000000000013200000000c080016000a220000000000000000000800d800000000000000000020000103c0000000611c006048000181b820840000000000000008000000f0000c0004c089acf8000300008002000000002400018000040000100000000000000000000000400000000000000800030404100000000100118c000240001083400380061020001384c00081c080000000000000000000224080020000408000010000c3100000000000000400001000000000000000000a0a6bbe000000000000000000000000800000520619000000023a140200000000261bc0d0470003bd80000000002601f33c1ec11126e207a00000000000e040000070021000000000020000000000100000001c06000c3b3ebf0a00001800000040000000000c1f8008d83000000000031000005000000000000000e0000000000e000000030500400000000000000012010c00000004000003803a300038216e06940446689300427e14427c7200000010892b8500000000000010400100a01014a100620020a810000000000000000000c00b0002020c483800000000110024001880026000000000000000100000040029364436100000000000088000000002000008a0e40000000000c008e03c238000100000003820b8737044108e0000100000093f007594000000048610840000040848000000000004800000000000300008400000000000000000000000002677d000000818000000046013c02211fc4f9ed61000000009280000000000c0000000000000000000000000000000000000001c0000c04804200004400a8500000000022000000000800000046000004000000044001040000090000000000800000001001c0000400004e008004088b000000000000000000000800100008040000000000000000080000000000000000084000000000000000000008000212e041284802108c00d0000000000000010000000000000000000000042400080000800040c0100400300000000002000000000000000400400000002001000001000110800200b20000000800000004000000000008000c0c000080a2640209900000f800404020c4f000000c0a81e00040400000000000000040000010004800404000020000000000c000000000840109010500100080000200400121000000020170248030100000000000001100100010000020000040000000000000080206000c0080888a600024008b00010400422680050c02080820c000000000000000140000000000040000000000008228000000000080000000000c0a400606c700000240802701000071005000c100802210f15c0000048008c0000008000430000010082310108020000c00dc2610be0000000000000000e000002000000021a0a400000000000000000000000000000000000000000400000000000000040600a07f04100c1002200801282090002000009f00000000002000000000001000160000000000209810500000000000000010000020009f1800020000000005e00000000000200000000000040000002000032e000400881044021c0105f884027e6000000000000000000800005002140000184890000087b400440e1c004060000601014c01421d7800004100a000003000004022404c0c8090043000208900000008a09860010037bc00180160018000046e2000e000800000000000800008009000210000000000010020d1890040010000c000020000000000090823c00013057519d01001b85be00000e05670d80c864a2300004000011018c000226580000000000020040038001c00026013850000000510a00041609731851ce040000830c004481958528800021223d00b800000000400065e00000000000010038380000000000000000000000000010010000314d05025387f1118c5cdb837000005030d180710a610202080043014c019e000000000200000000004020000000000008000004008200080000a800080000000217000400028006001020000f09588000020000201000000080004000010006302e0c0752ac4e6000000020000108042400001021400602002a38ece000001400001000400020060020221c082260401000129331640002000010980cc80000048c00000004000408000000992796b8080c84440004510082c83430b700001c00000000018020ac0800d0005c000000000005600000600800040040260ab8101e00221330940000000000011000001000000001801000200000008000440c0010180a0101c208000a88a300000422082001858e00001380493000000008002000000008c300400600000100110000000008005000015200000086f000011000000043064000000a60002030a60000042003000504d800010200000000000000014007a000000000002040000000001600403080001800840400c20402188000000000000000008000000000000000000020401c2148660000000000000021458820000000000406c0008041810833bce018736c0000000000400000000000000000001000000000130400000000040000266ea000204163001620040702a0733845040000010f80070259863f042048281118590028260a188425c0412602180a503400000002000000000000002e0800000100098000012000000010180c18002008f40000048048800400200000001000000000020496080050e220000000000020004210100804000000159000200800104019580000001000003000000000000001080002094000a0000140f7000400098022400000a0000000c1c090438f800081108721c0cd1cb8000000000000002000000040004000000400084008200200004100000a040401001102800000000000000000800000000000000200000008014002a700000008d202072840000088c8c170c0305e2bfc3000000800082c2000000380400000f1c1bc40c00222740f80cde192fc000000006ad02c0000000000000000200000000000000880002804085800001022119a74020200a0c580028000010180000001010001200002000202f8080016003000012bb00000200004cc08030822000000000001004800000000000018800e30050187018c6e00e6601dceff0014048060000800020000408024400234980a008115dccdf9eb0000000300010002603040000800580002001802c0100618003407f001890309de0ce084390c1000060709b7800400000000000000000000000000010000000000000100000000000c1002404040000e02d8000000601c10240000000000020400010008202002000088101016600200600000000000047010000000008080400001001000000107580000180220084295242cb1b01040000400000806000240076011c040618000000000001000000000000200000000000000080040000000000000000238220b0000a1e04010b0000000812209402000180520060109800000000000800000000000000088002400220000000004001000c4d80004110000000000000108210400022fb8000000100018c308119000000000000000001004300003f010200806aec7b60000240b27a90008311844030004050003000010000001080300b431130002a8001c12818610b99fec0289368002210008140454ce080c00000000c000d3017e35d7000000004000000000000000c0181b8140d219e301923e7047227bc3cf0023bf0100c2246170e8a0010020000080000000000a30090910b87640d827308b88f86c73cecd78fd9f1c76000000030218001401c0e0d8831c3b020e783a008200c0080002224000100004118008e80e816137c8278f0ff1ff81808e230226418f0301e1c3fe3f231981a340008c208c4000200400003ee5025d0000000002061200e402101c3000000000000006080003000048105860431e3100000438820d0100070001084498022fc841ac19c78b860000060001a00006000c0f06093619de350d778f05c3c9f0a720d4417400000000204400810090020002040205232e00000404e00188204094860001833000020c1c00000005000001c0000000a8000200808c80604a8110180bdd400000020dfd001c0038082104e6e0e23e3357104830cafb96308100c11460000404006a0e34c800000081e0011b088000002000300000000000440080000128000000010100800f00058080410e0482181823c010088c46e01c1c6c7fe0470f8788d000000000106981202000088002b11c32986380404446230000000000000000000000000022240544c00210c000000100260700206000c0464b1e178a00000780800004000fa6d64032e00267e2ff0000402047868000c00b0f9800869d80000000002008200821c00440000c600e20000000300c04331c00000a30e00146c0085bc0000030010e0f00000420002000d8085a60420201f971bede0000004001020a020018f868068001400000000003b8001080000000c09ac000c008004621a20000040184800100000080080006f08410812409c0002400c00042008c7809205e5e000004000000400012040038001d002080561008246d30c0000000000010004f00c30302e3ec00000400040c08701adc000000808001804848024529944380010002000038c000000100000800200000008005000800580000824101000008100c8338008881180000202040800000000400000001d0020000000004224002c101a018101880200000282031000,
0x1e0227625321034cc000fac4fa0cf9f1eebc687df07fc01d1f11761effd6719f3d02310c9dbfc7fef840dfffd0004b49cc84cf251f21a37748020190208030f44c1a289f20086f17efbe19815e6d22927fbf703ffbc7e607df85c008f9bdf5467b03a10007a610dbc7329007bb24000006d6c4206ab4c02d69071108600c000057a880104000000a1898910000100206203043011001000820000006000080000000003184800213429340300000040207d4008200086c00453868000002121803900000220000021ab65824ecf1c777c00e79be8298e70000023fb575bff4dbc1fffff9eb6b7f7f677ff4506803dbcec6f70cff52f9b759efc2077b1159a1d58ff600d6456a42fee8213031bf7975819c73108204c90280890e2db238e0000007d7283fb853c1c0072b39c6301406470001e006366b8be6b9e94d70b10a613f4b87fdd3d7ca38cae5ab61eef49d3532c39e675596e00e6ee91706cfa0670609b64f007bdd003c3865ffe411c60d01c4023b00478e032204fffed22604032000035ff896a8059e8121c146c0734a9036400107ffda8d5a7dfe4cb43bf1c5899fff2feb23af80815e6939c5ca3ffc801826ffffffc093b4ef7dd2230faac82a5c200005f919f0b4605007fffff9c06ff3bfffe83fffdb7e22ffffd703ebebfff450f0d7f3bf9ffff7f9333c38ffff7bfbff917fd75bcfff80322004011f326572dfbfc5219ffc15f3fdbf080741404401c0088deebc12237ffbff7ffffe0081bf7fbee207fffff9ffbe07f7ff914e7659f0f3c454a679508ac245404b3dcee3fffe7bcfee7e3fffbe7fee873fdffabfef23eef0c3d05621e30061fffffeffc0fdfb67f938e43d8e4e4ec2185fffffee500113804dbdb13cb7f0074de56014c494dffffbbff5fedb3bf77be3de0251000211a514a80c34d9efa9f5eef1ac9e3425c9b311e19184d3d071ffefefed12826da1004c48fca9de5810ccbebff3bfd0080304011202004a6308c0e283680800eab01ef9a99841080c4004000810244000101e300036ff712334003fbf17ff7fde42d4a543ff9ec9ee8fc08c4618888080191004000109072408444a13200000000dc14e1b27146b872801bf33430fef35a6918f3b878fd670c265ef8e78413003501021c0800ff9f4ec0069bf9f1e448a5004c0020281020b80640344018a0680021104c0204607f83c40050103ff5ddfa6806fcbffb75fff83ffeb064df7fe7ffffe049351565f7093a31ffffffeffb2ffff681850b6b8267fc74bcfb7bf39fffffffecffd3fc64777cf9c7f1fffffff8403f7ef9ffbefffdfffcfbefffff50e5f5ffffff4cc0ccbeb7fb9f2fffffe2c001639b06604025c0211885337afd5f1cbe3bdebb9fdf07fb9dd49c47fffc3fcbffdf400448618296ff74f73f9fded13454138028a664121541812a883f15418610488bffddff193c7fffa4247fbceffffffee4ab560420fffffff7ff4f265f7ffff5dce8e032a402920590ae2060034df0fda2e04020000e04c88006002d480401ef11e4f1c891c400273b5880800110001000000728001022900a301634013988b02054700000c0252b10000000002308a21022007ffffffe7fd0adf35f777fc544ba81f07fffffdc2fdff9f0cd31fd77f07696f3947ffff90a874c1828cd0901c9f0d00b93ee1fa74221ce19ce38ef3e7ffc6ffd9aa0260f77ccfef26b01966fbcfebe7ffa299ded602a000a7ffd9dfdf5325eddb39391c65a624a3008000fffbfb05408cc6e9a0087be3dec723a4b01bfaeedfef66009bf78d8400ed2f7fffa85750e464067adcffc00c2c84d79f8cde1870014cdefea3b6db200808a4773494820a820490c005a10176000208928600000c0200033e3e5883f03becd069827ce428403fefb3fe700fff1cd200beff6740efafe7586ca71e62e8805622504b6fbaf783c7ca0f2fc66ada851743040017fde4c037d6e5bcd8d9bd5ef6f8f742fb7266f9c012b49483b10621e9023fae47d9fef7fb40021769dc84012ca8210581a03ecac845cf9834dec0fffb765ce0820c74dc5205c0a1e20039dcd3f805320dd8a2ac04a6b099065037c09828a003f030640f02c5c9a3647a6c70071f6a00880945f7c840004074e0e080609012020002dbffd0a8260c30ca08000001c000214a80446efc080011000242200410000000008000204060a02400200002121e11122071001010c02010c000100200040010384324000003048ae33af990c48200005017df806c800440a00001151001000045a00500000011d0e008c442408001020044290001100087140007088880920820020401a56010500180000021c014002200073f000021000001808440008000000000200231000000004c61808000a400098080000200002026000004800b0293410808220027f000230010d9a000401002000000359a76b834030180341000001008080000018a4886bd330244543300c104000081422008208241a756cfe84000000092040038200180100002030205002602bf0200200000004001740000080080012b90619040042000c00010010c00021020003381846800113208605008300400004080010000507f73fa1527fffea1ebfce6e4d81fa7530eef60c4802e48cff73c08a00600088001c9e6367f33032c92884a07fffffe10a2110063030a191b44005a6ddf8fdb829e03bd70a47bf77fcf9ebedd3378bfffdbe40830267dbef98ef074e52720a8201ffff9fbdeeffff3ef0c8120090800bf5dcab5b33ddfbe3ff7fdaf75f253df185ff8df84ef6d6c6464c786580071bfebee6c78bde33fde7fdfff3f625b9fed8e6a5bac143b2294083001e118804503343b91c979eb41ff1dbafe6fd3abefedd8871f9739318f97a41d30dc443c674340c680070fe1006007fff7fd14bf980c0547e6232992962c4c8f28601b621ecfaedb3327f628a7d09bf424f017bbe9fa0701005bbdb0041fffdf8ea8000810b1510c5d0202025ff436309c5190229c1dca8691e7fb7e17f8ae9c341a488075d00001090880000279aa587e843ffebfc2f2841070211d00002280091ca040001eb1ddf99f5df22bb830f01f47408800069149a02080c01812f08a10645d04800400800012000020145000010243f9239861b0778782229f958093f7a66eb79027e6c0135e802490082403000f0007e66326a80006d278199901111c1d00b8321516c29082ca222403fbe01020e30582b0005100c3f024ae0009122008010104020200209d7c2f20be0b019feb29ea0e360c1d606940c100f27cee077580585ef640930e67db6638b8970d86c61254052173e1580bd0739f13080408300249e6ff099953efd012870c13c22c0a03c48000fff67f7ffdfe1fd60f7dffffffff05edb87dcf91048fff8200ffffff7fffff7bf40c02b7ee88c51007fd9d6261fe1c00010e292e4c7a68763a082c001d3fffffffffff7f97384da0acf4004422433e033a0208043ff77ffffa4738883f5e1f806204a0cbf7ef82a38a404c814803ff007fffff6fddffe730c84ce001da8440060600134c98430e79c9ac8146ffef79ea63ce3645081ffcabbfc00112400173b0c8381bb7b68fe141ec7eba807fabfbffd800c42000bf1803831c8030001c00ff1100400433fffffeffffffe839c049eeffef8ffffff3ffff7dff77c7fffc3fff0020be6edc3f83cf77ed1eff0301fffffffff7ffffdfdffffffff7ecf7ddfffaff6fffffff7ffc00000193fdd6ff8fec66e17fffffffffffffffffff7becb0ff987d82be7df804384e136dc5abe7d1d4feaffbfffddffeedbbbfd60ffffcfff171af0dfffffffefff823b00a445fefeffecfff4efff7f9fb6fe3a563fbf791f0f7fffffffff073fffeebc7ffbffffffe9fffffffe0c00fffebffff6e7ffbca3ffd7fc14a7fc9fca8ff683b3fdbeb8a3efdef7e9e0bffff7987c7dffffffebc7ffffffffdf931dedfffc9d1fedffffaa1d441047c8407fce7e80cb0000ed6b6024443295c6f917803ff2ffecffb37dbffffedffff103ffc5ffea7fd1cfffd47fe40ffdbffffff00bfc7fc4ffffffcfe05dffee06200212158120220011dd69ffb3f1fe7e70fd1110f3fd000aff3fbc5e0da6938f77fe8ecfc4f84001fff968401ffff7fdddfffdffffffc3c77ffef3ffffffe027f96bbff45e23a21f55f78fee9f97f43c1ffd47fffffffce7f5dff413f7f5f193feffedf7dfff8099410217da61f97f3d2d443ffff57cee7bcfff9588f523df37fbfc0000104859e08840a8004540b03895840ce467fff908905a249ecc1807fffef37fff7ffb67f7fff5dfffffdc288eb3731779ffbf063055db9bbabd51676ec3d0410fffffd7ffeebea3e3fa2024404c0b00bd1cc961c04000b95c3600802813001aee08fcc670588350280e64037978fae3e74737ffbafba3862938294990f8980819fe7ff33fe6c47c60c4b830bf3fdfc1dc000001002096e9c1c6d7e99343734768e0e807c7f68f0ee118148f8091da201f0fffffffeffffffdf7bdffffdf9fc580002fdbba5c0218386ec1bfec7fe1fd23fffff80000847f515fde2eff9dc03c45d807e01001124000008c18820a610e7327c78103e617305347581204949ec705710058003a0e7102586bdaaf888c0e3a3154f14c50bfffffff1e29a60ce08c1080cac3d83879700fefa7d29ac60e008000420980813fe5cefeee9d3054e7fbfff6da34d379f93ecae100310e02bc00207569a460a0ad040001b804400000004865cc2801191040c0ffa2639e94e132990ff8ffe4354fe007d1961e21ffc028172002cf4eff3ffc7b1010988b22007ef023f3674000e0000000988004818e08004400401001107079f017a687e79e003c253601f06ae7a402f2418006c68457e8002020341600c83c4401940ac20011f42231860200450000001f780000003febbbbc9bf3847fc14cc84e1177b58008153f4d9f476800fb0600c048324351909d9029e611e9ddf6ae041fdffffe80e25083262eef17856707f7810b128000419bffbf450130b69d9200001fffbfbcffffefffffd3ec629a47ffefff83fefffffffe4d00e1fd8074f2c00255da5f9f617fffdbf9cffff7fffe1fffffbffff97bdffffffffc3fffeffffffffe0410858ac747c0076d7fffffdfd81d1fffffbff87ffffebfc868200e0ea0d5cf3ac3f7f9b1effc8059f7fc7feffa53ffebf8dcc0f4bffdc003fffffdffffeff6ba9eff79ffffdf67fffff8033ffff37f9bffffffffdedfffa17bbfff78ec5fecfd7fff4f9737ffffffbbff77b3ff0feffffffffffff7ffffffffafe3fffed79ffffffffbffb372b6ffbefffd92badaeff0087b76f7fefdffff4efa9fe80403ffbfde61edfbcdefe00b30380457f7c24ff4127ffc5fe5687fffff8dfbff,
0x88000200020022580001844100870401111004cc0400041140101040820260008200080520020200108424000101102c4802301101010ac80601232c1000400004414095118000e1800281001200490008c10002400012000100200000130080004a0fc000001200080248004426006c040349da0c82a0cb80200100008881448001000000000104500006800915800a060008125010c000859812a20464000000000009041b20e0200000010822180018020094150b1041d04100443460010001025a03e00c1140e4149a7721456f4029b98640444b5629f86415908021e29ea32441078071c030048e78bff00b0014800000040040114b34844000020080300a0300004004000000042310820a0934141d9a100202c04533804aba8021311c000020180011ea022c00000009466000080001042a4e7598820248102c68b1688a10040e086d22983b324237480400044028000821212108524698000034d128636000699e049112b80028c2625a010668000580000000000da521c0cb0b60130012114204b8adabc000021061081403012082002c10005584a2d8a3160120870000001800060800024002304c400c284010842000241a2422c011291918020100912020a6548c48a3217c41403c2561b7403440002013c6c140805024458042118086452b34d2087f1d4a8800280082420008d00002d5380960900054060005120243912108d34250822e2dc2111000810a42a05b800c2a410088180088b11f020c3038c41794078880b170404ad020c4028866821091f084160b47877b6c0912080e62608e2412091006c3100661850fc588bf238d100100000643593a0217e038a027f2688084817f502cb1908f42df8a4ba9be0cbb3ffa3acdf0041b402b62441052f6a8bf5516970c0f7033bd16843c508a328d290880840a9ec4c578ffe562cde7af98b13c3e3b3ae1e3a017b109be880254132990052acb48013208306111080024b00266038289930900191023c2297c8f8b0007902b9999d0dec00134581853584e4429a139000610810aaaaadf2e9fd10ea0c4b4dd4c78dd1882abe87724d138a602618d8806912b59c026efff80a4972af44b87ccc6490728ed45c8080018db716400e08831ce4119a5d74c803a30000d4618b78673c24cc20a3af04279be111658c65121d8030f05ef90480c8000002e3f8113dbeda256fcbef82bca7c0abcac9f7819adf9bfba40d96340041182235401c40bc7bfffefc5d77bdacc4fcbeaa4e77f8997dfebac6c0b10adf8afb7bfc71df76847e421f7800603ffa377cff9bfea548280c6d06b00b2aad18ca37cc126a2f8cb3c1a37eb366b7714dcd61609849311d3c5f285d7fd31f4a6116db7b7fa7c0ca0c800e008465b87e42c0339e010368637f61c7e003e03c9fc39b5e0a602cb179e05eef4d7af0039146607b5befa719f909b27fff373d9ffc5b8e9aed8213237f2ff6bb80800002000800000200040007800c000a000000001008000040008000408000000814000800100000000c200dc000000210000008002800000000000108100200600012e7bd00000000030340060200000018000044826001002542060800020a12009700210020200000001ab2510000022109082a000040a1500e98000b108a014018d6a040002848800200220910000450000000a0000401ec1000128001024410011100000c2047901f25020200002036000098000020090c6112c00b8b0008106c00016c400080c40000804000c8012604001042180c400038410624c1202836088cc0110004000064ec6b06009420a000cc0a2c12000000c4002042004330460424df0031a9b400404820022112102ca2112120da000040082920e00001a4c000020000400000121000014200c008463040001002800000111802c030e00306010e8c0409808b0080001c2403008310004104044009002460c42890485480000400841da080318079000000000003c04000b802000000080e100a0086c0000000010000c05a3800180800000300000001081850f0e01002424002492021282045c000054580004210103104a54010000041220000000000100000808811010040088341938400c808c0462a3312618980450800800800242528120000441704980c043804c820790158e0058121c01084041012175108bc1b632d59860048080522c020020020000600800200200202288042144882a21505082809864de80a4020800200000040240400188801000002483884568880952066a8108a24010441220a92014000048818c4d121000040452000000200aa08120c4340000001c80202520104000000d0301000400020000000000000a00000002809db400e0753c021074d50010054b457eb6027086002f1000000400000000801004400000008510b00100400220a9100ae8804351800011de2444c101400bc00ea0422c0810208404000407400d580180000c20013009200400000000c002188609020601c21f0042021000805e0c188180031801082400e614ce03f2c388088cc44290023200801104b700360288d3a9010000000c00d244000000000009451006c3d32c4263e48c2009249c20200860294000020a9016000130c200009a60356bde02248080000037a1a7f6a428135a88a422100268615993d21011a1243a60c00212aa620039888402030bc009022800b072769fc002a004034084a19b004015338cfe0496aedc379c000c2c11397798083a3284d7821026043f10041e04084497400405232c64b3cf2eb680967fe1851402409021710294940050008022340182c90dece2c200418260813b6e25134271c798dfcf0ecdc02031240146483062d90170f8010000b1311368430007e03c28b88771b66ecad96ecc4505f035300fd780c000068040480d8bf90241015b1ae800012100210b12c9100a344004409b0200080c008a200044d09e96024100000180002208c9142961609a011157d42343186340900ab04007c85c00001c800d00060a1490808040208be10a200184a2100120ccb01000428400a1001231164e3000000003490000054049100693122c48e810081c5888eb740d2d236c05100000140c82b891ddd02409a4e3828e0446d4358472bfa04200000029655af101a2200000654640191d8828c02307010800304349040e81212fc108b88d5207e794318f72ee00102488070e08dfd8000001c0600082508a20611c2945394ace85061263ced641010000c01c0345a800a4000000780009040590393183420204045130dd58a50280880000024363c33a001941c854a93889230640ddc2631c268c8800202891ba600043d1e50005241007005400003060110240834018b6052c811a01318821190e00000041c21110028431d0080004010102020e00d210043223042214660345c0866f0b162c3f800a04390006104c0848c06307c240228012880324780c5444e4310011c0080108008a56062249a6b000261a1557e0620218040100b000000004405108468210405c808080008640009000cac0831c4030c22080006c00393888100208d30040020820030050003807c201c70012a791309047206101088005e00303c96f18d000007c124485046155637072102b730473fab4e2a4aa000114500840544506722e00344a8068d304ff802a4654c0e404000446040010923401610008411a780640c2405c803f0000001600002066900001834c00215e31d9f913df032a45a0e12070649098a0205201932204bb600ba41a2002a96974e81301a046c20989e6100090082076621b66020058029740809640f0864c0f125cc880200820086611ccd05800940b040669022460a3f037854da3500220800000488c41c493680010c183b49011805983229c4130094c01395c1096e4c49b24524e23f1012098808034800009c50289004a98009000129281532244a620028a31680828008a4ac1f28200491c2100bc89a0341602b2021020e3fc08183000c401e081160920218012860020941fc0101201420408b78366240a4e2a001a97003826a3bb01601044816d09c110aeda498a26c9488201c01348b831597d1c0c3402171f846d1f4da0bc50c03321412100181f380300218889c3295ce83ac040dac10482015c018c300d743e210491687005022924f602b710c30056400890799d340984894f070d4117d297a009a26da570c65086498ac905a010644d0143a8000c0a853e3404ddc8078041451034525f8aec3bc202020958c4a81474020000066322e002412984bb873fd8be1faaf02c2b0a254001b1015200101c147e9080188c009a1482889c535be9e70072ba42d1a7caa417f6fd0bc4e33e496a0508c412d12f6b0444f232490185407be048275f2cf4ef0df7e916842f24040d1c7522d5f3c3093a4f149b7f72a279e36e733fdbbd52a448b338cc0c41b434296a320b260cdc97e70117dcb09197876f4449a39f9bea7b5cff7e40170c42288d6ed71547dc108a9abb5c181004021890807900e210f9028c00010394093e1908c7f404a02197c6a8ddadb7826256b92077cddf9c4281347ff0319fe8a867fd0b721f90b2c8f891112701091c02156313e3aefa090309f792fd6afe2ecb7e159591801c6518f5ce98d79f2cfdf9cfa689878521c00465814f8418b1074e54ae11228e75382e24162ca21524a18047480c808f0e5105664e095b463c14452f1667489024102250069419809a2b4e0cb31ac35676df902162ca91e006041040104cb482c83804080204274a37f611386070f6168010821b971e68209fa0cc000044d0184d2d36a168069c3bc048450bc0b565bb89f9013abfe1c15797ff7fe80cf11024357fb8849c0444f082a539df800bc327677f84e80940e5f8a23cfcdcb7814041110a2820bc117182090802011800d307cd635a7648f6f6e9a562c6a78a764416021c12c43dd79f45bea014534996d5585aa24040140c06df1446bd27a2e09a40e27c572e2f88c4a73c190143143c4d2728af0ce895533a9d41cf6e595f6cc70c7b038cecd3c9ed4f037b495cd93f297566add3b13feda34765d7fd419914353d6305bcfde8040c2e2fb5c0e7e2e203efd7ec211507f493f60539357c01228766379dc351e5ffa5397d99de1daa01a7fb5eb7fa08df07870c37f6da791f53c7b33aeffafb0e3ccfdcaebdeeffdff1c0ddfc6fef8cbe7d9bfff992e2467eedf7a76bfcc9bffdfffc9ff63bf3f6fabff6cdff777efed46477e7692dafef5e3cd7ec7dda5b8e6b7d8ee6fa6e85eb6d7afd4d02afc7a8af9ce45408af0f33f7943b0550257f9d3da35dd1eff764156d18f8bac6f7163f099e61a37fb5ce619feb1d29489927f1956ed460b7f10f,
0x19f160000c728f1634b0012100002090005220804080c0e68282029a8002442e000000050010100980030002151d8c2a7bfe5f00804410b8555020e08e41a009a25596737f79bdc1b4f6bdfc1fc180880065ccccefe00ba7830497b7e32f055e2f6977b1087feb7fcc14ff84000004000000011040000000488c0000513004f28004d00004080b0000008a00000000000e816fdf00000000088389196be444437609359bfc678000000000ebfc9b715000b5f78000000000000002ced7bf777800adb7f9f945a018002000000200040082510ee01a928955503542a030008200220144294402080800022a456b4140001083e026b800800402f2002a698000000af041c0200000b62d2ebee20e0026b52ae004d927f89f7ffffea6fa0bfaaaad82015d955f4af6a963f3b806841813608ae128d80019e096180aae1035d54d0d33644a8257f9fe0f270300b695802edbaeb9622c976a1961be087624908dba60a970000023ca9e5ce4051783371c88a75abffff015affff854ba8015cb8b6e61001577e176c51fe943fb015a4e12fabe1acb0000002800a000000000000002400004400800000000000000040010e020000000020021f80128cc00000000000132cca044f44028a0008000102020000400000000004a865080080006e90b30100a00041001420048216d42402001000490002280000851000402000008800010c24800000010a00178280248003bed39c05621852ad94800052098064a00bf80004db58156285ce59b2ce5b08a405140084c28bf1e3ab7fc420013010f41a9100502255c16d8400080155d404986c7919bd49eb832d1418e317400821002c07001103400f7019b8092f00a800000000000000200000000000120040c0000000000400000000000000000000140000000002094282a28000460000000000000000000000203028008000000000455d80000000000000008000000000000000000000000000040010004584000000000000000000001ef20133190e700000000000000453008400000a2000000000000000000000000000000000000025362abeeeb00000000000000000000015e135b4610016e8484e04900f6507bfecfa0002480052526b0000000000000000000000010012920b61024000000000000000000dc13384be1079123b5656c0000000000000002e401032000000000000000008000000000200000050dc04012004110001000000008c2a000000b0c48004530803640228029020100120002c004c641000008810202080020b1002c24208015020000203004100000000205100000000002400002202000040086430010206000880000008000364280000a004902000000a000005200c000080d0028000000044000110315a60001a302eff24d80189201007105d4020500b76ee51012a60d6d07957001024002c1000070000023db8122310f152bc09d4a550ee540a0412000000821301949dba50f500cd8100491a20900015f9e3a9468a9347a1b0e9265ba768000120802002a800802617260a82fcadc8d4efc9c14add1e3992ba089a4c03507ff9a9f448b2b1a38cffebe13a39a4109efcd2a0800020011200301a8189e000a010009da1eedabd9316c0bbbca560afd297d9d6f865771f55bf7ef9706808804a777ecff7bffcabfffbbfb70131d0fbe1101280b0d7e00a92a49099c085df76adffd1081502202d7c7bf77edeff377f4d725e85644645fe1f9fff0178ffc20605dfbff93ab0c5f7fe5a7ffef9484dffc200008c0044000001400040d8005566a01101036f8fe339a4037c622e4b52a4f981dc00bd01154dbffd5ba75a8ee138f16df93bfbdffff622d803a0053c95d19b7faffbf5fbfcff7e19411a5fbfffeb11c0bffac3ebcf90a289f2a1eb45dd8158114314aad6fc49d55f657d195a5cf18da8563e64bdf893ff747a446a42ffe3fb9affe8ed52ffaeff71258bc68c9f8e8f154fbb8f2f7bff6f7dabbffffff9f77599df32aa49ccd282dadf8065fdbb467ded7c05f92416e4b1b7fe54e977564ddee213085fae571fcef4a2e42eb4f9fe3fffffffffdf741bbfc5e8375d5feffffffff1dd2fefeffff733a9f8a20fd7ffe00048a004000000001254900424080108000023014a978160000c1e92a6ef4e0003eb9307d452888025110488080fe24e1f5c8b720240c7ff088000e5e4302efcd893873aa82098a9bd757c4d1139db0c0f7e439c3200506554d5046f3b6164910ac800400001bbb900beff7b8ad877ec0000005f3ff6e63fe46200102023caed5ef897fff04c1e404ad7d807021c25b79f79feee000002013610108000004285d01000003fbd5a0001b57b3ff5fa1cb056b874c5780001eabdd9fadf40410c0200242a4e3bd5bbef5bfff0202241e6214ee3b2a3dcc1800193cc83273679349fc000d701ebca4dcb6351b48006888cedebfdf7f28210c061b073204ad51a0bc0fa7cfbbf7e3ea187045c2d125a2c000021c00feb7ffb7ba056fb3dff80f5fc7dfedb5fcc00000297afc79dbd5e83d90867c041a9446c3e54baf3da762fff8fffcb7ed9c6d7cc8874029d22cec177472de5acd20fd6b27fbcffbfa6a2188000008400001116011006f5c17c1fdf0d2996af9471b8fb6ece838efbe01c2408ca8b40a7ffc971f9b80108e03058eaeff5a08080b87bffe7f3e4900149ffffff8c1ff18181ff2043841f8e5c142f2918708902058250dd4e8ffb9441912420448e212b120d60cf7f9b9107ef5eaffffe8ef77ffe11288a720e44f8ac04b234624ddc56bbadffed3fffcffffab6ffff40ab6ef11d81fee4fff53667f97f1df7da2010002134ddf457f1fe000c89f00424c60db76981cf1b7d7804f002a653f841d2f44e7e8d823eafffe1ff902ab0717cff0adfccff87dfdaeb5bffffff7e895256b913823f73c6bfffeffffaf0aafffffff679ae0013ff7ffe2102402041200058066c62203580040020800400100940b9082a91008940114e00014345097f800ef5c04414084a20367ffbe2954ab0000a28de97fffb40f7c54d79f97942262904a0a92f5d8fdfefff81062d3a83a676f2d9e5574b3ef7fbff7eded84896588032734009403a0571ef702bbfefe68a691bbabff226ced0b791041004344fd46248b9f76b956f13e8011c40dd19dcd6f7efc24acd7b5eadf5fdf2db050d980c656132837fffffc9aafb7aeffff1b3ede79ffffefff27f5fc45668d7e913852aa92a921ecca285f96f7cfffff5fffbf7ffdfdff75ffc7b280f277ffdffffeadf5c3fafff3a9fc0b8a3f5efb42bffe8db12a7ffcf7fffffdc36bfdfdfefdfdcedf0494e7effdffbb7895f6fb5b3e777ae5b5fef05f7ffff99f7ffffffdf0020c0000000040081a020100400f214542070e46b7220152f2460000001c0004ab497200152060a240000c0164c72745cb0700429b7bdd180204250cae00000000450006c07824b0a49c228d894d01561dd127bedcc80000000000010000262082244000180580446ed07da18e404d78000000000400800512112504102948dc92120126516a41662f128890082250058f80000764007d64d7540fd5bba803a259801420c6059ab137024192810c026685119915028cd6458b126c4aae0cb9235683e3d00202001020d0490c200008921d2002800021f980e29a71901ffc81c080f6d93fdc00084ac96f80abf16052000290a002180341c4c4849380e2a5420c0920002209f820151124e940555771110148a82494180513c02a1cec91b6feb69412d85815141200980d5115b09af6b25df26beaf7e084ae001edfbf017f9f4ab77aa0d2414c12d589400418bab010210ac8400b0c461a3e5fd7edd04ad7fcfab7788448923a2a12ce53e114ce0843b65af001ec78be11057a0889fff803dfa12e08677f93ffff980e06c8029b4fdfbc89891bbf77c33035f38f801200022008004e11000002220006422b020041000001001194058125de0496a241000020100120051000027ef3a18adbfc000afc4b324416041020089c2149afb41803901b851249232233f08a19bb430671baefa7a71c84420088c2105057ffeebbbfe8ceff37ffff3c37860f0e318b40b84835fe5deffbe83450a101c2bfffb7c682b362324800320fa3e858ccde33adc140908c223fdff280667eb51b59222b09febffffd8bf3e212add2491affdd5eec4bffca2bff5e00004200000200000042800118000140181c00000009500004680040001d380000025d2b6800841000a850198ac30a26d3ebff80180014902cf001603803e8000000000080000000004048408720013380008002000000000000000000000000688fb43000452a4009d85bbfc08090a520208910800030000080438aec24d01406b08584fc20bd0ff04000006102648084109e8000ac8961405910840215e440222291860000000c4802628000022a41301715702f9a26eeb7280224483e00042b15dd5f9a5f1e804004e008404448236d211c5094003400980000020040029000020002ec0004700154257319376801249b99fec58000000000000000000000022bf3137b3c05ab92c03dd12d7a8641249478000c2a50cf01400fd69cb00003680128bc243b8c1604805a68ffc0206277788000822a4020316c0002c44150516212d8452a801ea566c08b711040000000b139065bc0f43bd65a90310000000001801000000000088080003100850804206100000004001000000000804920806132021108a701068400000042000423700448030401080180000210081000020000004286000010f0071000054b8024005f89477f0e00b0075c1d40a4440222543997cfa0500148e02925200310815a1221c02295099d22a95c00c9d00009f01a6aae082f5a92270155feb0b3c50b252012c7005c8cb5d7c60e2ee232e4c0d47dab80104c0000042b18000016b8a6800242c2aa0822528c20181cec182415c5002e4c4042c13d453a081151098009023003563f6c4901913800a84ade3094c420d9a12e896216bc446b554cea82e0005402000322488204008a129000000214138498020900041a22108800000000009214bead80bd8000cfd2048a800411002059f4fe080e320001460d200280c210012a6408a8482b2fe180440aaa3be1401dde4b80cb1e6d009002143d5b7d39d73e896f570004000086a14c259fff60c002603bbfff0033b44005801210198d067102941126fad058c060c649c3f8cdfe608801453f3266635110b2a7dfffff188217000cca0b1ae01752df7efae09b0ae87180750e16540d675f82d25d886000000900200000000040080000672fc0200420a54f6f885c4019c5e23119dc00664a15968dda351e1843ef7fbfffff30889444c2bcbfbf9809c3727ce0,
0x42000030a10000010b600412100000088001000022021798400001c80000000000020000000008000000108000803000000000884800000000014800000004204000084c8020001800004880200400410000000000006400045000041698e800001d99400000001020002464506940822831208100bd0bfe04260023080800567d73700000121000040000008092700011c2192000092021c00000000002822800428a2003d87808041c24004566800a000200000007beaf6a07c020000400250800808006a816bc000080048000021c000000048400240001403d520000300408a60940000120015f7e0008d4a63a55000ed8100004a000000000000000a00000000000000000408000001da17a8100000000000000000000000000000000000802a000000000000000000000040085500800062400094028200000082aa00000120044080400000840831002c80004400000000000a000000101800802040900000291000000541a9000000000061e9814a144080085059ac00c00003cd000000000200002000008800820200000008121a532420354100a652a478a36a1200d1f5cdb900000084270600098641309fc502d7000000094e51b3ce2c35076f6a81a01b28b03f2f4461400000000040018a1a6310218510cea803a5800c2e822002100802220c1f68802a8d6562de62186307e800000000000000000000000002080000064681a0000005c9cc60480ce000000528408054000000e112000004fbc800014ec5923d1c29b12680000000400000000000000000001002860080400aa800002c10016a8200a8896b431048c60002840a82ab659aa42245946a20c0a40281010891440400049512b922000100808000e8e58c03064986362b386e705dfb7f1b2f5e90019aecc1e2015300000011243000454ca2317bffdc53610651342ec4bacac915273bca8806e640fcfefc845165cfffe9e7ede00400000000000000080100000000000044003184401bd29fe8004f4001206e87258000027bd55ceff800ad79cdca81c0c0401aa3b8ee0061f400d4c8d0fc9e800600824000000408a20200000000440300040000800200a4008400804140401a80201b00090db01a09cd46259b2af25689412eac0b7b6e0a4849144cf1bf6f9a5dda5a0f160417b0ab7bfa003c49b7c96716950201df812ba64ba90523facda7514ddc0f00000000004010490a7f800031dfd77b4cd67cf65000424301cfab1a075239a30ec3d8100041200019470202265301130b412c83756f09d391d9e0a555b5b9c7b2afffc129f22376b7d111fcb51b7f120000000150050000000000000000000000000000080000000000000000020200100000018060288012001006000000c027a131ead0000000000000000000000002240008acdde0ab5a2d84c998003897912a200000beadda76430119200000018240ed9c8000000100020001000041d088a8f60a50c044422300000a9620408100400467f560541000a044ffa090159ffe04ab7800000400000000810001a800800800020001002e359426f1c64d05c0408202c400020202000048142d60398b8003ea5ffcebd9900000104030000000000040000100800000113000004923004000191029a8270006b1990002000000000042420500002008000114100440c8f8862507040008080000000009020002015800880000408000001300000000000501004602a8c00012283260018a15eadafa6847b62060400006c01001a4123c15cd3f1b800000010000008100000000002001000040010800001c4e8000001000000002041000154263c2940000ac80002f000008006000000000000820440810000000008100003000100001461661a41512102e9153100000204001400000000248000008000100290200000010800004810820001081102a024000820080002c000404c00086000020c14000100400200000200032094040404000000c4020920400111446a00000020060e8a100000004000013af2c527a4da91fbda49b93b2851469c7bf917797252bad3f09890008000284100510a6000000002080502602888042440f83fc20a8547f39bd1649407c220000240082000420040000004000200000000ec41600416d17f2d001085100b41fe00068fd00080040100810400411112488000011218d010204220a004842404304243249d37ff35e668ac7fa00020000002000030c0c8fc000000e00001800042402ab349d40206f3c269f02032c2277ded75313f22d2d3d600040889502000100004230b01403002524f2d55037f6cdc55ffe0e0000000000010404100000000004006b000000811000040800075004000382b288abb00001000000000080100140541004a060000000200088f00040051c04dc78678a00001010010180000009010010442000000480000068476e1084000004002f3f30840c4ba00020666c800000000068400010105044250228f8014080004a897fff1ba9c408400003a4be26b52ad6f8f98f369a7a73a65040001240000401420ae61272a040346082001000110cb4810048608a1028e0c4202f0ff840890bffab7b8ba6f7c0000010004440000000000000000801a06510020800420045162160200004000010320574970c000497e004f61f640000000000118c04040000000419e4c8840890823788000000000228308080018601000004000008380000000000000000c10510008080c100c03000000012000005400040000230008220100001000000094a11000002000300000000a80005c9800084020088a64925d44e8013ffffbf94bef80080000000080000400012a20408400c14901ee0440184ae1172881a49385caca0a1350514288d06aa90ad445c7dcdb2a3056ee2d4f3a7ee0006402500000000038003286051801242a000cd6f7580955bdab2ec8a4d0ce2c60000000000000000000000200d0000000000000100000000000000000000000000000000000000000000000000c02000000008000405000000000800049f00339487ce90000004000200000000000000021080c01040010100180381214a242501a16e260000000000048404010a0010000000000000000400400000000000402029000a1438b004401e8080906804da6ccf2762fab0000021e19386a80000001964180004400000800000000002012400014000000050400000088000003000102800a03840008000420041000411881440014036000200000020018085f040040a10000201a6d150100000280400000048000000200100000000000000000000000042805c80000442002001001da0034018000003bd227dbc0002c000880880000a018000004094a2001030835fdf5308428a8b0f0216a9cfa9985b86d6f91623908040008000006280016b7c200a00c80000611e13e21c43300c811405114d7a7175fffeb8afaa3fc7b002f6131d09fdf9c8030033ffca62081000000001220a0208012418c02b00512810a03162293309a9f0e917b9c0f3a3ac022000008000000000020010600001bd18c0246e598ffd36ef0161a524ea09a8888883a0617e6d0b7657a0e03194744fcb1a4387c6fa3518f43da0127cf8237fff05d03508347f204c15a4911100008a238680000000000004002c0020976de09608e2ce2007e49510800c0639f4218149074008c1838fbc1a801ffd254c00b33400004081004512498101962267940c8c010838808c0caaae606904064a0393495aad0440801480000000242800920400027800448000000093004001a6341c5680001ff90788400036c04bc23040910061001016d49c597ba8f3ebb217765010120b8a4384a275e87fd3bf8e9810c97594a0c3da338023d8915334525881056a4e84ad2672c65996b0a8eff67d6892228636e36e00483a76fbf516dc120231068e08000000000010432000000c0140000440080c000000000000000000006000000000000010020000000000000000001804080011828aa050e845882187804e100c24628090040808010d008056417008ced6854001870015ab4404401440a0008182012560084e00811808800210544042855208e05c81c0006a1097cda9123104038072a8809001c0880001516a321c85606f70a14810000000000000200000110c008000000700c0d4042a6b68400004982ee35c3f1140100004082b50080000020102028000342981410df7aa63b26703dda1f2fe38c4ed4d7aa94157a4c0352133ea0557500cd2a1531b463c5fde89b8fbfd357bc536177b81e5b70b6dbfdb50a26ebca84008855aa2015b3fa252918b4e70f09eabaa7125461c695f48be431312ec0b418000041010201603140410201000002000002000a400046040020100180821090925520810160b002423824a4a3119fce300a0c542b4175ac2cea9f79dd2050cdd1b0d822a3c4008000385e17b7787b8f644c971c378637e4d19408721c300720b6861654736e4bafe3d7e7be6effffffffffffeefa668b454774abe349aeb1fe780bd63f7e8fb6dd7b790cde083ef76495bb2e7e7a79facfc20e8048097599784888be20df29f0791d3fcbe1fe63bf48448de6c97deff0446cfba4458f6d8ee89cef2dcc4494f601d77896b7ffd07e80303ff77f7effb7e13429d5e29ecfbff077dfe009b4d1fd4071b7affffaff2000000000000600008000004a523004600000400000002000000000104000000000000400090000000000000100100020000000200000040823284a24c0082e006020035db7d428b18870c219d2ad57001c6c0bfb00647982e0ea07c83342905020190802e24015460b6c1715808010acad48f00d8534914a655af186a3122e11ba500dbc1945e540b5000a708601ec4c0844b891b89873a12468b93471539b89191b08bcd4fde213cff702d4c5847ba1075008d80000000300202704000010000000284101b004000e803081444824023ff7bf8df42929139ef04c25afffe6757f13f834340be5ffbf76f33ac0e67f8062002a000000490208c50000200000020290003402281b080000000000001002000000000020008001400044c2c268d46090802152680106235d7bd0916296d4fd64ee9a801374500012d410729de5ded4148263a1000561c794d372906302a6e2e68915a498a0b3505954494bf958b010e6be47951645a8af6e5eb7da7fb5a000000006804000000400841b97291040472b011e5606b24000108000082440800000e379c0323325b6ff1b58a5200107b057791e2977efb5cc8b79157fffff3f96900000000000000000001000000000000010000010000000323120320c8ea400689df00a41e224c2c104d0148000900087e5e2a16042484000000c088339,
0x186be9e4e13bff7e017cd80080a09060000299faa1868040020090041b2112a18030d886a790d44047f54fbf04040b2040000a202282282220000001054200200e4e091a054946be2022e424a402f4277d5da80251124e5f67e7820192d8102b2dac6fee2a89500c001b2183bff2092778406ffabf9fc11bb00102400045b3011c3deff427256313a00ff7f7fd7c6faae00100084ea400010245540ae2021ae180dc559e91e87ffffffcff20024ef1ed00b6ffff7cce3ff63bdfb69023043b428241383db9afee41e8400001000e4a808000000000000000204008039b429160111eac3001a5d63008ba600000012c00861c740000098694a1e154159980ca4c770200065ff0a4f0010810425fa007fc88180020810540aca42556994052010403024000080000000100000b1680545b0017e0036998cb7f7ffe1ff81800a6730dca1a7d3874cd77000d3b171f3d961cdc90e89967b0403a387ff93fe7fc6e5bffbf6ddffc026012c8df30220806a2015b1421dbca51a70bb296802eaf777bc021a82ab7451d68c0300483c110640552e4034e8101080887ef110111267ed6effd96e0060f01e508f214903ffffc200c10fefe3a00596de3a0636db1012059b5cfd3fff7fff091f536f8c04040001020004121097c00000001d58a9115054b8000052a00e10913fb018003df6b4e2840b8208180897b62c9410152b2c01222036fdb3cfe3f7020e0a90440888a8224024380490b000e4be7e6c397db2f64303dcd3334aea01da6abf05d7bf7a002aaab034de1504902a4212deb0a98cbc235149dd95d2bb9eba36ff75fbbfabf75a69e4cbb375cffbfcfdc55aefdbfdbfcc05022cfc8054ae2fcca0410400141fd740000000000020003db0000000000000000001001e5faec6d4e09a290b680240000040800102888a6111ecad570c6280a42a48b5607ffcb7fbdc01577fbe020281000000000065605ce44f47c52a86da6d60840414a8cc035cd84023ac8147685e504997a8d8400050a8b83012140012200284561391fdca8ac3f727fef6d7ffffffd2fffbffee57fdd7bcd12224e191823b2f01b700862510108ade2ec82914fdc07cb83f91ba21cf031d7b9f4975ebb649b67f8ecbdf0f0015f2b62621dff3f57bfbbffcfedfffffbfff49f77f7be9a24022856f126f954f6a2c0bcc0fb8843ba01ff11fee0ae87993ffe3f7bfd01000280010000a000ff00000200400040087e03fea004800001e98eb4e8016881bba5d6dc0000000004cb50118c1900a900afcbb07c05008a048022732ff7ffdd7a191000000006af8d0006a0180005017a94100207577da500009821032bd20c4c13646444c4100008825582c410f9a0b2b8ad16836157ffbb070e40075fffc9008003c1bb2a2814840100251940d2b0f6809a8402ab44e1160a82384000920504000988249a10014007ebdfdca43414862fdb7d805cc003b62ff5fbcdbefdfdfddc104d457c2a2c456500000400147ba4817e6c0ee00000551921a41d80000021c57f3bc5729228000175cf6f9a3c1055520300252ba0000ab5b7d700407fffc7b0f5eebd00004fe73d6fff94e0e49c65a019edc40d3ff8469808080000090000600100000040224a80000049800004400004000000000c001280000000000000000004000080108400400008000000200010060a8de88500003241c03a481600002041528500650a208480a7d2000963820090200fc0408a88020023000223124115a912001000800012812301282006c001a3b133de7b3283afadc8338765ce942adb76c84084b5f382868b2802d81a1790194f7a0340003631f24900004dbbe5500804840320425371088812030100a40900548569634088581626b00ca065d64f47f2105eb7641c13e7077e095cc7fffead0602b6bb81bfe12420303218e6a5b5344f4d29fdffd37701307014220003269994c17c6093afd3fb3c06eb5b3b7bb70180aac004cbdbf3e8fa2bdf7794df77e2d26bfcf50410004df92d6f63e1e000b6792001fc8ef2ffe33a81d52d60800b1020196afffa55bbe65b8b6fffe800609445585c8fb8000b98ba0a0124826f17da39aeab00803e55fd9e005fefe416ab7f600a80600000208200012a20200001d484ed9040009002122007b80000000002001820814000000000008480200000000000000000000008080240410000800008000040800400400000000afaff5eade3549cb1400081a812290ea2d24204c068be05672fd61e081fc3dbaf00f9dee45f7e8125a567876aa05005280090002000100000a0042148b63e084163ef6b8058001026f89abffe88cc04c22df81dbf7a05ff3fdd01000000484a2067c2251b0829402f779700029d5a020730d426267143b2ef01d008f280005002438936dcc09398dd50803ffdbefe77eff5ffbf8b75faca73ae34df67c1fffd416e9b51750242640c864a1fb9f6eeefee77ab05bbfd071edfc2ac02ff7efefb1feff7dff77dfeec2b419fb7eff3fff7bfdef1176ccf9de7febf7b91947d55f957eef5e6d4840ca92992b09a933241d3d1055f37bbf682006006002294afcd99f176f56eeeff211b2ff2fb3e0fec06bbff40a476000000120000210d0001a2000001010000000000040200016000000000000000000081108400000c000284000000000000000000420080008382000000004800811ac0589c29441589cde7476f03d40000000082412fb820014181b0664e9a2225d43688a6841ae0000000002860c002396ce0542285540d81a8080012000008800fbf06029bbc11a0554417e780092300a35b42b4a2a21402093aa004f58da802400c0010100008880080000001088108438540100c410004dd653f00a86e18f06209108000186004d0400295282ba8397525a1a4183250000101080000002100000000000038012c26042dd24bc04ad420066c0500040a120ecf1c0b0298b277d0023df5ef59fa011000121a43c5a00687a5408d73ec8420880018cc8812b1598ad98a02801107edcbd0894220200005741040907c646a48365547d4000194d226009004a004004174c0c27044280b48a01eeae4cb6000402beb2e0000045121210c5c0c0256b70925246080100000020200010024280a88904021472342111014ada10c050013b6ed8539ae45e1cc81002000a801962a37cd203b048a0202288e000000142544148c546bb24100ac948d8df35110201230c71990060000421611500006244cd488296c000a49302d1cdd010a93a80225013436caa54434a20007f07fffefffa6c864e7d9d257ffaafef6205db755f770ffff3fc9c3c85b7e00a1eeb76c0000049ab0a3490e3dd5377919f9068449004343c18fb520000a0222220100484a4eac2088000000040000000418000000112984e0a10a3000000828b132759a80ea14c00184000010c089954c399b54467a29a61aa5ebea033d0e15180000153341f1ebee600e98200064193f602f2ab1b02eeef65d9da25ffe5fe46c9164261378984f8eedb91e1f36b86ff61f5ebefea0aaaf100212b33efd7dfaa9d20b773657fbd737de9ffff655e78fbb45ff7fc23208d7768d0396de7ebd5fffbe1cfaafdff7dfff7ddff8a8fda0c07bbb20b708dbbf57ffafff7ab5797efc0082e04080ab0000000040008250d410157a8000000000924002080000000208000040000000020020410413f4108512d816f5db25040400040200093653c8f205513828480945644a90300c0a0540a19b61068aa2d65b0000010010a05002108028404200808e3028040c1008614420f6931042209b172dc81532208257a0be08281bac44c024008992320bf2801109201a537050c7bee746ca651ec3253005500100001a8a41dabc6e8817422240108000510248640000552097481e8024009b440001104000020105389e3250813dec0e1208008598961414368e72376a990211f968db802f7b90ee603903000733aa096bd224159a024b268291c52008cb25185ed004449aced8fd3fddd7bb5fbe823825662ba7fd9420020402a080656b4a004d80074145ad88a4111103a3601003c070170000841480b6c055392cc04f58048c00813010000006200c4238a019303f148c076cbfcd37f57af7fe47effdc95672ff7a481923fbf65f2730497f90602f26a7cf0a90e47acbaaf83d6ff7ffe9fe87d47ffabdd41a8989d01bff70000004942118000000020008000040040034ff0000000100112a800000087900050000000000001000000000000000040000000000028010414cb29c20a00de8c4781b4ef6dbd0a56fff7dfe940000000055ef345d68a54626c2d732660478a05612a656a087dd1fa68e4f6726044080694044ac04281080074000084001100a0210c00100028810128204cc20540681a4b1a026a34229cd7efc9524f1a62e79dcf66fec9d28df5b115b5e9458855e4c4915c7c88008404857052a2214a0290dd40d93365aabceab131fb5c0afb3d9debc1cab47fdcefafed6ffdc1041271bfa2bfc0000022000002affad9d70cdd50be56d4382bbf52e3aa9442944c60cfea19bfd69ee8ab70644000040480000124500a241c029086aa00248425f250900001040004000006001022224122000400000023614081e19c18d958b5bbaaeb605aa9b22300556d62cbb777befba952afc8046c4090d2a222830fefeef1506c9c13aae591fb6e0375ffc94c65f8a2d012101484838ab3522c73f44b30500649c308908950a60928e262ed30e39bc0d5e8114b87c3f3fe77ff69dff1a911651effaf8203e85058abce3d797dae02a4d010003283b0b5f321f3614ac140420da8662b06582048ac00a45094160e16ca0a117f12aa0ae9c2b7b28d6e87d3b361841334d1936a016b200b06481244002036db73cdf3227254b32aae54fd55efcb78c2a85eb7ffff7fffec7dbef3edfdffff6df930bf67de177ffbf65b9dbf4061293bea5da3abdcd7effbe7fbffefffff6bfffbbffebeffa7ffffdffefe3dfbdc0d31d58fc6faf7dd7d2a18c7bdf77df9c0900800403410034d0000000000000411280081607d300020000000000000000000000040000402b200323841562802600a42bcdfa40001cac000000000096004000000000000000000000010000000cc30c505200486a800c0000000000000000002002000004000002000200000000d5008100023440408002b766e7f82200200080100010409aeb47f5e650488831005ddf29aadc00040002001400a4c1275d9df02a801012bd1c0009fef9094010a00800240007bfc0520198100201482051a2acf4c7602404324038376b0dc43e825081250256a9e48a120900580023224320800004083c00107d0828979d4c20a4040122401146ef73fdf480ef2,
0x2010000040405a40e01052f54514e06556000015f9c16a600dc01e3040888686208027108482805082a20000a8234d4321111c041489499928808668229470933c08640dab7206c00c0063ec001014508c0ebc0047839f6207ab69706064b9884585efec05be900996d6cb8400802900109000000f80840000000110000003280400200000208000520000800848010000290462000485080200240484001000c2000480a12808007c00a01000003005b5eeb680556802008420400000889ac212020968d800694401807d01710fe0014928a10000001e8002dc04800080f203e0000003e000005f0000807bbfc00733800d3809d0638231e1d898062c640008018fb29ba0579401406cd9e000ed8182784cc140812a4627292e044df1e70000069d778c7ad7e9568c5ce39cdeb8ab87fe01d71c1a074000617f3a44c019e0024d8000c2837e3e50853d4000366ca856e8198e27b19f501d7e089345fbdffff49f2ff86a8c3c74b9a000bcc19b27c16b8c4f72951f4debd00013fda73ccdfd9842486697ff8e777da5af94b0db7ffce3f7ff8080054c0000000884c10000000047a2000100812a100ca6a44000014c1490014001b24031000249c78d412d5a2d5ee7c06f64f4803abf800a4a0350115080000e0c40000800000304e80fed5800b5800241ee7fc00066fdc00009c45bd0708501c340411829ee6004d30449c9c2004c30ae0a85f1c5ed98253375cdbf0055fb634dff1bc9b080cf44ede1f545204516e7600004e576bfeece986100006c53e4b22000481d7c0977dfd40014f23a7bf3c97dadf38800e355f7e37b5c011bfd89fbf8599f6af2fdbd49befb7df3fddbdc6d2315fffb7f17e2fefe65cf000a0407516001200000000000004001000000000000001000000054e48000002eca2d00001f55f400000000000000149de5e55eb600000001bc000000000000000005dbbb6000000000703010816d8002125d00224601b80000209017480ad7b000160045222a002f5d5fc7adebb50950a0502caee40301655c0edc000e00005640002089c016337557640000000015155816371f826d480c0b218954d8016db6fb21021408003a03194afc0dcadf410c0002e3004189360872d8014d0c39bc7bd044dc73fbeb00e08104d16012c622871a0020dd051768df5dd9be90b6e71387f6ce6eb1507bbdc87c01ecaa6fc000767800004dfe01f05000121000007000080000006707ff3fe0275cf00081b9f65df6dac0000014bd000004811e7df77dff80000000016457bfded8000000022edec03bc9d75f80012cea9dc0368f80e1023e1f8b8ab9050d7542410c8d52d95d260001a9a31fe9b810c827fdfed08464e4a56add6a78a7045bae02bf8adc576bf17fc1e70dddeab5b96b55af6be3f6fa07e00025978831feff67de7a7ff045afaffe6b3fb67e7f0bef8dc6ff83d984fff5326cf81ac0ad4fff92af775f3bf2ffff5ffcfefc000000000b01069112000822863100000080d0a000001004602244a2a0080708801405ff602201f404040002440544200501040000800003f80026200000101041fc0004016ffc2100000000401210103cb2800280010808404c0000026ca14c128504080080006000850004000000000100230000000000214340120212120200002410800000000070004400c180020016255290d00275030580a220800005088027f4c6163111529780026c9289cc002280055ed9a58d24c54ad0d0014c50007f31b524c32841c0019f8174eec04042010893c401a7200181a7000800108261bfa000f410010d2812900202561e28100be00014c492407f790419bec01001014c125010a005408e854f34d7abff00200841c45ebaffc08c00703023da011ffa94018044988180487257fc50590b9441008841360800907ffec00ac3292553afc7b37f5fe288021400915fe0008827f3fe92918032734d2e001051cfd801008067fff00202446d856d28d68ffe82e9909501ff779b62f73fe101252f87f5fe01413b810235b690e4804a8013fffffc005a8a88b4e1c3746f77fe60295b0000813fb5b4686e9af807ffe06c17c4bd6bbf0bc1c1658ab81d782f9e1b1f955e00012000000000848000100021110000000900000002080001000000000000000200000000000002000000c14b8008812440000001002008100010000a00880000100000001200800101024000000401080000e004030008000001a00d6820203933c11c008204580040000a0000189b081288a48015b1203a00000056b5c0557ed00004851ec2408c000300000017802bba899a2014001740380004003c000003b0001000000b742a610c200284aa80380140008085edc400900000000000080800800c200000040b4b3f0081010213f2fe0002247c000a00000205a02d80000003c00040101ecffeff0000000000000000c003c00010a940d3bf7de001081047034b98003ffe012090808c2effe12380006400424600457a9168084070cdc000069c8560107f0000248af1c6bf0200000026e800020040905816c28031a059c84080ebbff802598d3301412133bfe0210000254fc0414d440551840001600c000001800811d0321e04088601a0000015001120000f62050d500164c000100200cfc706050b4f90002000d040e77800dd4000029af80128002247d007e428d5384000294014002000000007460e7807b80500815069b1298c207dfe0408c002b51441c31f7a40fa6e15fc002351840000041c00000d2dadffc61eff481007b708012198958f08b3fbff8101dd300041c0020024969c300a40002730000114000456b6d87ee02275f327dcbe4aa520224eab2ee4583f0280000840358a06b5748f2eb5bc7c411996f9ba9ec5b96d9541ef31f69084802080004f7ff983ddcdffeedd790b5d5dfe55df170010400000057580366ef7b0df840100090bc0384000df9e00a208001fe82764eaff0221ff071502fdfcfc22843407306337bef8880116007f177cffc10162f44e99c52f7609321064083811980014abd2039c80008c86777ff5762a1068bff41042b04a0a68fc005df5fb198bff67ff00004ca0c581420200265200b829a41111d4926a4ed5ddbf080138275a40bfcf39edeb9f8bfcf63feffbf08c800027bca19336c23745f7ff7dffc42906f7cff80db71212804014e68bb4c0000080100a0682c231d61845b94340bcfc109b0780afe8ad71c4ff9f7bbff7fe0038264b838fe17dfc3a7f3dff7fc7e4000de91f101f3d39f81fffcaf051b11fb8838a7fd09b7e0b5fdfdba4547ebfe7bf9c92afb908c4fa7f42e0020fcf7bfff4ffdf67bffffffec00efe4fc83ec3d67fcc4737dff00000080100000a82080000000000020010000080000004044000800030a60040809480512000800004601ab20177c9aabf01450208096e00933879a4ff8000418000000084016f140001e00000097e0049ef79bc600801000000f410001a0001df003203a90000890ac016eb0701842e00022002a00000f140001000079814000f004bbf9a0418004420e93020082508d1288ba93e01354d24414443e1e8cdf7fefede809108c8a3597462ee97c140a2607025e3fc066dc0ce73f4dcb795e00c4fe8adbdc040da0000041801cc50006000804b0000d69820040504030a80000000000f95403001210044005e12a3610080421700002e80007f8a2c33a42c913200008b671f0b04a9234b6028901734bf377db941220b4a84584213700000011ac1a0010ee78900eb16e300084539011fe760c134329000005cd00005a43aad09e7d0014013fc7fffa192adfffe7a040a01557bf54588eb5a22008759dd9bffbf21e820c0280340f9780010625759e79e8ff4cadeb7d362a3cb1b1b3db8ad768a7e940000260a3df76ef9ddd64fcc2c74001a77c0001f1ccffff78604143c1c1358d089826dd600217067fc184ffd90ac088a0808c118080251040477131c8040e28d6a7b4fef80005fe1ff5d1020000246a06a30375d7fadffff0268b9144f3f1167f9a97b564006f08b2001bfb5b2e6fed601ee29810808950d14a40404a2102e79b5f36c46b71f378075fff3e7bffc3a04f7fc7cf0123b6f99b60b84e18df7e4f8cfbfc07ae2815f987eff817efffff4026837bfc5300045c6c7fffc1557dbff9ffbf2bbff7ffffe1b7fb67e626e6ffeebef000000000000002000000800040804800088c02000000080000002800000000800000000a80000003d2ef940330c0002002082111800001769a00001f961b80000000000000000008800000050c3444000000004000810828000000542a609900032c7d80000000815431d0d10000910000000000110cec2200000355a0224ca415861400102501aa004d79630cbbda201042519194a144fa00000000142800000000000000054138c2a8ac7bb5000000068ee8855779b5d4aec04001800902dacacaa010b716b000001490aa1ebd3cbb6eee5edb400000010000000080400000840000156102645e4000000000202378a0c2e455e002594d729a1eea2a37365605001e805500000000002ba7a00000000000080904828555ee873c809aa2de000221c73d2ccb1e94b1084b481b46d1553b1108fce6e0c87e700a54000000000b00707eedf000000000000000440ad4013d2dfeb2e2d16dd7cc0119100010241281000442001d80e0006db9fa010002041000a5800000085000882ca3000b200064864a41933d3bd8000941e045d2875ebdefda000010000c2200050eefbe119000100016e2500310280c285c801074e8d8d000fcc4cde101c25be83880200800411248bb212bb6ba66208804140102000c0584410186e5d10198934640662e0492a28d17007dfd1f9fd6fdfff92c17418bb2cd98c02505c5bba032f7660873117ad40040400660c00002eb78685f0000001150080800019c3e7047a041c8298bca7fc022d527aee1ef7f80138e02000016d1c053cfbe332e2f8009008ce60697f7ffc010050a85bff196a2abfffe100005502c001303e002414240000020000811004375000920010ec01b7c124cb0000c943804e46601511b82fa612100a40c0afbb50001000240000020f40023e00400003d2dc9080003a0a0ee5f1ee0019aafa14380063714000000076000000006dabdff057ac3aaa10009939a82ea00001237dc00358d6f9000880807106407f2448b3807974010da4a818a0332de6fae00d7772c000bde40ee01fe133edc02620fd16fffe40223efff412ff790025ff7198adbe8103fad7eaa4fd7fc27ff224953011095ddda99bfd7df141000453d8f78dffeab7c1bf0ac77e7be3e880834ff7bfcfffbc7ffef00ff97e802b7df5ffffbfffffeb9be3dfbe3ff79f]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
lemma glue : blockAll = (30689,frames) := by decide +kernel
def input : Pack := (30689,frames)
lemma covered : Valid full 6 [] input := by unfold input; exact glue ▸ okAll

/- Check one top order at a time, with all 720 lower permutations in each
block, so the kernel can release its working memory between orders. -/
lemma tops : topMasks.permutations' = [[{1,2,3},{2,0,4},{0,1,5}],
    [{2,0,4},{1,2,3},{0,1,5}],
    [{2,0,4},{0,1,5},{1,2,3}],
    [{1,2,3},{0,1,5},{2,0,4}],
    [{0,1,5},{1,2,3},{2,0,4}],
    [{0,1,5},{2,0,4},{1,2,3}]] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
def place0 : PLift (search (2^input.1-1) input.2 [{1,2,3},{2,0,4},{0,1,5}] = 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
def place1 : PLift (search (2^input.1-1) input.2 [{2,0,4},{1,2,3},{0,1,5}] = 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
def place2 : PLift (search (2^input.1-1) input.2 [{2,0,4},{0,1,5},{1,2,3}] = 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
def place3 : PLift (search (2^input.1-1) input.2 [{1,2,3},{0,1,5},{2,0,4}] = 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
def place4 : PLift (search (2^input.1-1) input.2 [{0,1,5},{1,2,3},{2,0,4}] = 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
def place5 : PLift (search (2^input.1-1) input.2 [{0,1,5},{2,0,4},{1,2,3}] = 0) := ⟨by decide +kernel⟩

lemma eliminated (a : List Mask) (ha : a ∈ topMasks.permutations') :
    search (2^input.1-1) input.2 a = 0 := by
  rw [tops] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h
  · rw [h]; exact place0.down
  · rw [h]; exact place1.down
  · rw [h]; exact place2.down
  · rw [h]; exact place3.down
  · rw [h]; exact place4.down
  · rw [h]; exact place5.down

end Placement

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro b hb G U u n T A B cap shape X S P L t ht hw
  exact Placement.reject Placement.input Placement.covered Placement.eliminated b hb ⟨cap,shape⟩ t ht hw
