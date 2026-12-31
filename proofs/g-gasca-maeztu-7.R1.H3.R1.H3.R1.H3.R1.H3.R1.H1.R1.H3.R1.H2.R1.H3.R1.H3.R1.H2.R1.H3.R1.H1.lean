import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1


/-!
# The numerical sieve by bit-parallel case analysis

The matching data come from the parent reduction (PR #418966), adapting
@drdedge, PR #417091 (Apache 2.0), in turn adapting PR #396481.

There are 27 free choices. We use 64 blocks indexed by six choices and
represent all assignments of the last 21 choices as bit positions of a
natural number. All sieve operations work independently on each bit.
-/

namespace Profile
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

def badPair (m : Nat) (g : Inputs) (z w : C) : Nat :=
  if z ≠ w ∧ (z.1 = w.1 ∨ z.2.1 = w.2.1 ∨ z.2.2 = w.2.2) then m else
  let overlap := masks (hits g w)
  atleast m overlap 1 ^^^ atleast m overlap 3

/-- The cap lets us use the fourth threshold in place of exact count four.
With E empty cells among the 37, the space restriction reads 2E + T₁ ≤ 16.
Pairs of fourth-tier cells with one or two joint users or clashing coordinates are forbidden.
The last disjunct removes the desired profiles, so every surviving bit would
still need to be excluded. -/
def sieve (m : Nat) (xs : List Nat) : Nat :=
  let g := (pivot,m)::deck.zip xs
  let us := zs.map fun z => masks (hits g z)
  let a := us.map fun l => atleast m l 4
  let b := us.map fun l => exactN m l 3
  let e := us.map fun l => m ^^^ atleast m l 1
  let t := us.map fun l => exactN m l 1
  let pairs := zs.map fun z =>
    atleast m (masks (hits g z)) 4 &&& (zs.map fun w =>
      atleast m (masks (hits g w)) 4 &&& badPair m (hits g z) z w).foldr Nat.lor 0
  let cut := (us.map fun l => atleast m l 5).foldr Nat.lor 0 |||
    atleast m (e ++ e ++ t) 17 ||| atleast m a 5 ||| atleast m b 7 |||
    atleast m (a ++ b) 10 ||| atleast m (a ++ a ++ a ++ b) 16 |||
    pairs.foldr Nat.lor 0 |||
    (atleast m b 4 &&& atleast m a 1 &&& (m ^^^ atleast m a 4) &&& atleast m (a ++ b) 7)
  (exactN m xs 9) &&& (m ^^^ cut)

def runShard (p : List Nat) := sieve (allOn 21) (p ++ cube 21)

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

lemma sieve_sound {i m : Nat} {xs : List Nat} (hi : m.testBit i = true)
    (hz : sieve m xs = 0) (hsize : score i xs = 9)
    (nd : (picked i ((pivot,m)::deck.zip xs)).Nodup)
    (cov : (picked i ((pivot,m)::deck.zip xs)).toFinset.biUnion id ⊆ zs.toFinset) :
    let G := (picked i ((pivot,m)::deck.zip xs)).toFinset
    let U := G.biUnion id
    let u (z : C) := G.filter fun l => z ∈ l
    let n z := (u z).card
    let T r := U.filter fun z => n z = r
    let A := T 4
    let B := T 3
    (∀ z ∈ U, n z ≤ 4) →
    58 + (T 1).card ≤ 2 * U.card →
    A.card ≤ 4 → B.card ≤ 6 →
    A.card + B.card ≤ 9 → 3*A.card + B.card ≤ 15 →
    (∀ z ∈ A, ∀ w ∈ A, Disjoint (u z) (u w) ∨ 3 ≤ (u z ∩ u w).card) →
    (∀ z ∈ A, ∀ w ∈ A, z ≠ w → ¬ (z.1 = w.1 ∨ z.2.1 = w.2.1 ∨ z.2.2 = w.2.2)) →
    4 ≤ B.card ∧ B.card ≤ 6 ∧ 1 ≤ A.card ∧ A.card ≤ 3 ∧ 7 ≤ A.card + B.card := by
  intro G U u n T A B cap slots ha hb hab hw hp hx
  let g : Inputs := (pivot,m)::deck.zip xs
  let f z := masks (hits g z)
  let us := zs.map f
  let a := us.map fun l => atleast m l 4
  let b := us.map fun l => exactN m l 3
  let e := us.map fun l => m ^^^ atleast m l 1
  let t := us.map fun l => exactN m l 1
  have cnt (z : C) : score i (f z) = n z := count_hits nd z
  have live (z : C) : z ∈ U ↔ 1 ≤ n z := by
    change z ∈ G.biUnion id ↔ 0 < (G.filter fun l => z ∈ l).card
    simp [card_pos,Finset.Nonempty]
  have bounded (z : C) : n z ≤ 4 := by
    by_cases h : z ∈ U
    · exact cap z h
    replace h := mt (live z).mpr h
    omega
  have tier (k : Nat) (hk : 0 < k) : (zs.toFinset.filter fun z => n z = k) = T k := by
    ext z
    simp only [T,mem_filter]
    constructor
    · rintro ⟨_,e'⟩
      exact ⟨(live z).mpr (e' ▸ hk),e'⟩
    · exact fun h => ⟨cov h.1,h.2⟩
  have ac : score i a = A.card := by
    change score i ((zs.map f).map _) = (T 4).card
    rw [List.map_map,← tier 4 (by decide)]
    apply score_filter
    intro z _
    rw [Function.comp_apply,atleast_bit hi,cnt]
    have := bounded z
    omega
  have tc (k : Nat) (hk : 0 < k) :
      score i (us.map fun l => exactN m l k) = (T k).card := by
    rw [← tier k hk]
    unfold us
    rw [List.map_map]
    apply score_filter
    intro z _
    rw [Function.comp_apply,exactN_bit hi,cnt]
  have bc : score i b = B.card := tc 3 (by decide)
  have ec : score i e + U.card = 37 := by
    have hc : score i e = (zs.toFinset.filter fun z => z ∉ U).card := by
      unfold e us
      rw [List.map_map]
      apply score_filter
      intro z _
      simp [Nat.testBit_xor,hi,atleast_test hi,cnt,live]
    have he : zs.toFinset.filter (fun z => z ∈ U) = U := by
      ext z
      simp only [mem_filter,and_iff_right_iff_imp]
      exact fun h => cov h
    have he' := card_filter_add_card_filter_not (s := zs.toFinset) (fun z => z ∈ U)
    rw [he,List.toFinset_card_of_nodup data_ok.2.2.1,data_ok.2.2.2.1] at he'
    rw [hc,Nat.add_comm]
    exact he'
  have hpair (z w : C) (hz' : 4 ≤ n z) (hw' : 4 ≤ n w) :
      (badPair m (hits g z) z w).testBit i ≠ true := by
    have az : z ∈ A := mem_filter.mpr ⟨(live z).mpr (by omega), Nat.le_antisymm (bounded z) hz'⟩
    have aw : w ∈ A := mem_filter.mpr ⟨(live w).mpr (by omega), Nat.le_antisymm (bounded w) hw'⟩
    unfold badPair
    rw [if_neg (fun h => hx z az w aw h.1 h.2)]
    dsimp only
    rw [Nat.testBit_xor,atleast_test hi,atleast_test hi,count_joint nd]
    change (decide (1 ≤ (u z ∩ u w).card) ^^ decide (3 ≤ (u z ∩ u w).card)) ≠ true
    rcases hp z az w aw with h|h
    · have h0 : u z ∩ u w = ∅ := h.eq_bot
      simp [h0]
    · simp [h,show 1 ≤ (u z ∩ u w).card by omega]
  by_cases hc : 4 ≤ B.card ∧ B.card ≤ 6 ∧ 1 ≤ A.card ∧ A.card ≤ 3 ∧ 7 ≤ A.card + B.card
  · exact hc
  exfalso
  have hbad : (sieve m xs).testBit i = true := by
    unfold sieve
    dsimp only
    rw [Nat.testBit_and,Bool.and_eq_true,exactN_bit hi]
    refine ⟨hsize,?_⟩
    apply complement_bit hi
    simp only [or_bit,and_bit,
      fold_map,atleast_bit hi,score_append]
    intro h
    rcases h with ((((((h|h)|h)|h)|h)|h)|h)|h
    · obtain ⟨l,hl,h⟩ := h
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hl
      rw [cnt] at h
      have := bounded z
      omega
    · change 17 ≤ score i e + score i e + score i t at h
      have ht : score i t = (T 1).card := tc 1 (by decide)
      omega
    · exact (by omega : ¬5 ≤ score i a) h
    · exact (by omega : ¬7 ≤ score i b) h
    · change 10 ≤ score i a + score i b at h
      omega
    · change 16 ≤ score i a + score i a + score i a + score i b at h
      omega
    · obtain ⟨z,_,zh,w,_,wh,hwz⟩ := h
      exact hpair z w ((cnt z) ▸ zh) ((cnt w) ▸ wh) hwz
    · change ((4 ≤ score i b ∧ 1 ≤ score i a) ∧ (m ^^^ atleast m a 4).testBit i = true) ∧
        7 ≤ score i a + score i b at h
      simp [Nat.testBit_xor,hi,atleast_test hi,ac,bc] at h
      omega
  rw [hz] at hbad
  simp at hbad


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

/-- Each outer choice prepends either the zero mask or the full mask. -/
def covers : Nat → List Nat → Prop
  | 0, s => runShard s = 0
  | k+1, s => covers k (0::s) ∧ covers k (allOn 21::s)

lemma covers_full (bs : List Bool) (s : List Nat) (hc : covers bs.length s) :
    ∃ p : List Nat, runShard (p ++ s) = 0 ∧ ∀ i < 2^21, bits i p = bs := by
  induction bs using List.reverseRecOn generalizing s with
  | nil => exact ⟨[],hc,fun _ _ => rfl⟩
  | append_singleton l b ih =>
    rw [List.length_append,List.length_singleton,covers] at hc
    cases b
    · obtain ⟨p,hp,hq⟩ := ih _ hc.1
      refine ⟨p ++ [0],by simpa using hp,?_⟩
      intro i hi
      simp [bits] at hq ⊢
      exact hq i hi
    · obtain ⟨p,hp,hq⟩ := ih _ hc.2
      refine ⟨p ++ [allOn 21],by simpa using hp,?_⟩
      intro i hi
      simp [bits,allOn_bit hi] at hq ⊢
      exact hq i hi

lemma cover_all (cert : covers 6 []) (bs : List Bool) (h : bs.length = 27) :
    ∃ xs : List Nat, sieve (allOn 21) xs = 0 ∧ ∃ i < 2^21, bits i xs = bs := by
  have hp : (bs.take 6).length = 6 := by simp [h]
  have hq : (bs.drop 6).length = 21 := by simp [h]
  obtain ⟨p,hs,hp'⟩ := covers_full (bs.take 6) [] (hp.symm ▸ cert)
  obtain ⟨i,hi,ei⟩ := cube_full (bs.drop 6)
  rw [hq] at hi ei
  rw [List.append_nil,runShard] at hs
  refine ⟨_,hs,i,hi,?_⟩
  rw [bits,List.map_append,← bits,← bits,hp' i hi,ei,List.take_append_drop]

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


lemma profile (cert : covers 6 []) : ∀ b ∈ (parentDeck.erase pivot).powersetCard 9,
    let G := insert pivot b
    let U := G.biUnion id
    let u (z : C) := G.filter fun l => z ∈ l
    let n z := (u z).card
    let T r := U.filter fun z => n z = r
    let A := T 4
    let B := T 3
    (∀ z ∈ U, n z ≤ 4) →
    58 + (T 1).card ≤ 2 * U.card →
    A.card ≤ 4 → B.card ≤ 6 →
    A.card + B.card ≤ 9 → 3*A.card + B.card ≤ 15 →
    (∀ z ∈ A, ∀ w ∈ A, Disjoint (u z) (u w) ∨ 3 ≤ (u z ∩ u w).card) →
    (∀ z ∈ A, ∀ w ∈ A, z ≠ w → ¬ (z.1 = w.1 ∨ z.2.1 = w.2.1 ∨ z.2.2 = w.2.2)) →
    4 ≤ B.card ∧ B.card ≤ 6 ∧ 1 ≤ A.card ∧ A.card ≤ 3 ∧ 7 ≤ A.card + B.card := by
  intro b hb
  obtain ⟨sb,sz⟩ := mem_powersetCard.mp hb
  let p (l : Finset C) := decide (l ∈ b)
  obtain ⟨dd,len,_,_,union,base⟩ := data_ok
  have nd := (List.nodup_cons.mp dd).2.filter p
  have eb : (deck.filter p).toFinset = b := by
    unfold p
    rw [← List.filter_toFinset,base]
    ext l
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => sb h
  obtain ⟨xs,hz,i,hi,ei⟩ := cover_all cert (deck.map p) (by rw [List.length_map,len])
  have hs : score i xs = 9 := by
    rw [score_zip i deck xs p ei,← List.toFinset_card_of_nodup nd,eb,sz]
  have hm := allOn_bit hi
  have pick : picked i ((pivot,allOn 21)::deck.zip xs) = pivot::deck.filter p := by
    have e := picked_zip i deck xs p ei
    simp [picked] at e ⊢
    simp [hm,e]
  have np : (pivot::deck.filter p).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun h => (List.nodup_cons.mp dd).1 (List.mem_filter.mp h).1,nd⟩
  have cv : (pivot::deck.filter p).toFinset.biUnion id ⊆ zs.toFinset := by
    rw [← union]
    intro z hz'
    obtain ⟨l,hl,hzl⟩ := mem_biUnion.mp hz'
    apply mem_biUnion.mpr
    refine ⟨l,List.mem_toFinset.mpr ?_,hzl⟩
    simp only [List.mem_toFinset,List.mem_cons,List.mem_filter] at hl
    exact List.mem_cons.mpr (hl.imp_right And.left)
  have he := sieve_sound hm hz hs (pick.symm ▸ np) (pick.symm ▸ cv)
  rw [pick,List.toFinset_cons,eb] at he
  exact he


/- Keep each large packed equality in its own kernel check. The transparent
certificate values are computed in declaration order to bound peak memory.
‘PLift’ packages each proof as a certificate without storing the table. -/
abbrev full := allOn 21

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check000000 : PLift (runShard [0,0,0,0,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check000001 : PLift (runShard [full,0,0,0,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check000010 : PLift (runShard [0,full,0,0,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check000011 : PLift (runShard [full,full,0,0,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check000100 : PLift (runShard [0,0,full,0,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check000101 : PLift (runShard [full,0,full,0,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check000110 : PLift (runShard [0,full,full,0,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check000111 : PLift (runShard [full,full,full,0,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check001000 : PLift (runShard [0,0,0,full,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check001001 : PLift (runShard [full,0,0,full,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check001010 : PLift (runShard [0,full,0,full,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check001011 : PLift (runShard [full,full,0,full,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check001100 : PLift (runShard [0,0,full,full,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check001101 : PLift (runShard [full,0,full,full,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check001110 : PLift (runShard [0,full,full,full,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check001111 : PLift (runShard [full,full,full,full,0,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check010000 : PLift (runShard [0,0,0,0,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check010001 : PLift (runShard [full,0,0,0,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check010010 : PLift (runShard [0,full,0,0,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check010011 : PLift (runShard [full,full,0,0,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check010100 : PLift (runShard [0,0,full,0,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check010101 : PLift (runShard [full,0,full,0,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check010110 : PLift (runShard [0,full,full,0,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check010111 : PLift (runShard [full,full,full,0,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check011000 : PLift (runShard [0,0,0,full,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check011001 : PLift (runShard [full,0,0,full,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check011010 : PLift (runShard [0,full,0,full,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check011011 : PLift (runShard [full,full,0,full,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check011100 : PLift (runShard [0,0,full,full,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check011101 : PLift (runShard [full,0,full,full,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check011110 : PLift (runShard [0,full,full,full,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check011111 : PLift (runShard [full,full,full,full,full,0] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check100000 : PLift (runShard [0,0,0,0,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check100001 : PLift (runShard [full,0,0,0,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check100010 : PLift (runShard [0,full,0,0,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check100011 : PLift (runShard [full,full,0,0,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check100100 : PLift (runShard [0,0,full,0,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check100101 : PLift (runShard [full,0,full,0,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check100110 : PLift (runShard [0,full,full,0,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check100111 : PLift (runShard [full,full,full,0,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check101000 : PLift (runShard [0,0,0,full,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check101001 : PLift (runShard [full,0,0,full,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check101010 : PLift (runShard [0,full,0,full,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check101011 : PLift (runShard [full,full,0,full,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check101100 : PLift (runShard [0,0,full,full,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check101101 : PLift (runShard [full,0,full,full,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check101110 : PLift (runShard [0,full,full,full,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check101111 : PLift (runShard [full,full,full,full,0,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check110000 : PLift (runShard [0,0,0,0,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check110001 : PLift (runShard [full,0,0,0,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check110010 : PLift (runShard [0,full,0,0,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check110011 : PLift (runShard [full,full,0,0,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check110100 : PLift (runShard [0,0,full,0,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check110101 : PLift (runShard [full,0,full,0,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check110110 : PLift (runShard [0,full,full,0,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check110111 : PLift (runShard [full,full,full,0,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check111000 : PLift (runShard [0,0,0,full,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check111001 : PLift (runShard [full,0,0,full,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check111010 : PLift (runShard [0,full,0,full,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check111011 : PLift (runShard [full,full,0,full,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check111100 : PLift (runShard [0,0,full,full,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check111101 : PLift (runShard [full,0,full,full,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check111110 : PLift (runShard [0,full,full,full,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def check111111 : PLift (runShard [full,full,full,full,full,full] = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma certificate : covers 6 [] :=
  ⟨⟨⟨⟨⟨⟨check000000.down, check000001.down⟩, ⟨check000010.down, check000011.down⟩⟩, ⟨⟨check000100.down, check000101.down⟩, ⟨check000110.down, check000111.down⟩⟩⟩,
    ⟨⟨⟨check001000.down, check001001.down⟩, ⟨check001010.down, check001011.down⟩⟩, ⟨⟨check001100.down, check001101.down⟩, ⟨check001110.down, check001111.down⟩⟩⟩⟩,
   ⟨⟨⟨⟨check010000.down, check010001.down⟩, ⟨check010010.down, check010011.down⟩⟩, ⟨⟨check010100.down, check010101.down⟩, ⟨check010110.down, check010111.down⟩⟩⟩,
    ⟨⟨⟨check011000.down, check011001.down⟩, ⟨check011010.down, check011011.down⟩⟩, ⟨⟨check011100.down, check011101.down⟩, ⟨check011110.down, check011111.down⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨check100000.down, check100001.down⟩, ⟨check100010.down, check100011.down⟩⟩, ⟨⟨check100100.down, check100101.down⟩, ⟨check100110.down, check100111.down⟩⟩⟩,
    ⟨⟨⟨check101000.down, check101001.down⟩, ⟨check101010.down, check101011.down⟩⟩, ⟨⟨check101100.down, check101101.down⟩, ⟨check101110.down, check101111.down⟩⟩⟩⟩,
   ⟨⟨⟨⟨check110000.down, check110001.down⟩, ⟨check110010.down, check110011.down⟩⟩, ⟨⟨check110100.down, check110101.down⟩, ⟨check110110.down, check110111.down⟩⟩⟩,
    ⟨⟨⟨check111000.down, check111001.down⟩, ⟨check111010.down, check111011.down⟩⟩, ⟨⟨check111100.down, check111101.down⟩, ⟨check111110.down, check111111.down⟩⟩⟩⟩⟩⟩

end Profile

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro b hb G U u n T A B X cap slots ha hb' hab hw hp hx
  exact Profile.profile Profile.certificate b hb cap slots ha hb' hab hw hp hx

