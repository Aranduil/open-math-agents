import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

-- Credit: @lfzax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.lean

namespace R38Unit21Proof

open Finset SimpleGraph
open scoped Classical

private def row7 (p : Nat) (i : Fin 21) : Nat :=
  (p >>> (7 * i.val)) &&& 127

private def row21 (m : Nat) (i : Fin 21) : Nat :=
  (m >>> (21 * i.val)) &&& 2097151

private def rows (p : Nat) (i : Fin 21) : Finset (Fin 7) :=
  univ.filter fun x => (row7 p i).testBit x.val

private def Impossible (p : Nat) : Prop :=
  ∀ G : SimpleGraph (Fin 21), G.CliqueFree 3 →
    (∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j)) →
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (rows p)).card) → False

private def vertices : List (Fin 21) := List.finRange 21

private def pop7 (b : Nat) : Nat :=
  (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) +
  ((b >>> 4) &&& 1) + ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1)

private def labelBits (p : Nat) (s : List (Fin 21)) : Nat :=
  s.foldr (fun i a => row7 p i ||| a) 0

private def addEdge (m : Nat) (i j : Fin 21) : Nat :=
  m ||| (1 <<< (21 * i.val + j.val)) ||| (1 <<< (21 * j.val + i.val))

private theorem bitAt_eq_testBit (n k : Nat) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  cases h : n.testBit k
  · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h
    simp; omega
  · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
    simp [h]

private theorem pop7_eq_card (b : Nat) :
    pop7 b = (univ.filter fun x : Fin 7 => b.testBit x.val = true).card := by
  have hmod : ∀ n : Fin 128, pop7 n.val = (univ.filter fun x : Fin 7 => n.val.testBit x.val = true).card := by
    decide +kernel
  have hbit (k : Nat) (hk : k < 7) : b.testBit k = (b % 2 ^ 7).testBit k := by
    rw [Nat.testBit_mod_two_pow]; simp [hk]
  have h1 : pop7 b = pop7 (b % 2 ^ 7) := by
    have hb (k : Nat) (hk : k < 7) : ((b >>> k) &&& 1) = (((b % 2 ^ 7) >>> k) &&& 1) := by
      rw [bitAt_eq_testBit, bitAt_eq_testBit, hbit k hk]
    unfold pop7
    have h0 : (b &&& 1) = ((b % 2 ^ 7) &&& 1) := by
      have := hb 0 (by omega)
      simpa only [Nat.shiftRight_zero] using this
    rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega), hb 6 (by omega)]
  have h2 : (univ.filter fun x : Fin 7 => b.testBit x.val = true) =
      (univ.filter fun x : Fin 7 => (b % 2 ^ 7).testBit x.val = true) := by
    ext x
    simp [hbit x.val x.isLt]
  rw [h1, h2]
  exact hmod ⟨b % 2 ^ 7, Nat.mod_lt b (by decide)⟩

private theorem labels_bound (p : Nat) (s : List (Fin 21)) :
    (s.toFinset.biUnion (rows p)).card ≤ pop7 (labelBits p s) := by
  rw [pop7_eq_card]
  apply card_le_card
  intro x hx0
  obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx0
  have hit : (row7 p i).testBit x.val = true := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ x, ?_⟩
  have mem := List.mem_toFinset.mp hi
  clear hi hx hx0
  unfold labelBits
  induction s with
  | nil => simp at mem
  | cons j s ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Or.inl hit
    · exact Or.inr (ih tail)

private def Known (G : SimpleGraph (Fin 21)) (m : Nat) : Prop :=
  ∀ i j : Fin 21, m.testBit (21 * i.val + j.val) = true → G.Adj i j

private theorem add_sound {G : SimpleGraph (Fin 21)} {m : Nat} (kn : Known G m)
    {i j : Fin 21} (e : G.Adj i j) : Known G (addEdge m i j) := by
  intro x y hit
  simp only [addEdge, Nat.shiftLeft_eq, one_mul, Nat.testBit_or, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hit
  rcases hit with (old | fwd) | rev
  · exact kn x y old
  · rw [show x = i by omega, show y = j by omega]; exact e
  · rw [show x = j by omega, show y = i by omega]; exact e.symm

private theorem row7_eq_mod (p : Nat) (i : Fin 21) :
    row7 p i = (p >>> (7 * i.val)) % 2 ^ 7 := by
  unfold row7
  exact Nat.and_two_pow_sub_one_eq_mod (p >>> (7 * i.val)) 7

private theorem row21_eq_mod (m : Nat) (i : Fin 21) :
    row21 m i = (m >>> (21 * i.val)) % 2 ^ 21 := by
  unfold row21
  exact Nat.and_two_pow_sub_one_eq_mod (m >>> (21 * i.val)) 21

private theorem possible_of_edge {G : SimpleGraph (Fin 21)} {p m : Nat}
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j))
    (kn : Known G m) {i j : Fin 21} (e : G.Adj i j) :
    row7 p i &&& row7 p j = 0 ∧ row21 m i &&& row21 m j = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 7
    · apply Bool.eq_false_iff.mpr
      intro h
      rw [Bool.and_eq_true] at h
      exact disjoint_left.mp (apart i j e)
        (mem_filter.mpr ⟨mem_univ (⟨k, hk⟩ : Fin 7), h.1⟩)
        (mem_filter.mpr ⟨mem_univ (⟨k, hk⟩ : Fin 7), h.2⟩)
    · rw [row7_eq_mod p i, Nat.testBit_mod_two_pow]
      simp [hk]
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 21
    · apply Bool.eq_false_iff.mpr
      intro h
      rw [Bool.and_eq_true, row21_eq_mod, row21_eq_mod,
        Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight] at h
      simp only [hk, decide_true, Bool.true_and] at h
      exact tri {i, j, ⟨k, hk⟩} (is3Clique_triple_iff.mpr ⟨e, kn i ⟨k, hk⟩ h.1, kn j ⟨k, hk⟩ h.2⟩)
    · rw [row21_eq_mod m i, Nat.testBit_mod_two_pow]
      simp [hk]

private def markedVertices : List (Fin 21) → Nat → List (Fin 21)
  | [], _ => []
  | i :: is, a =>
    if a == 0 then []
    else if a &&& 1 == 1 then i :: markedVertices is (a >>> 1)
    else markedVertices is (a >>> 1)

private theorem markedVertices_sublist : ∀ (is : List (Fin 21)) (a : Nat),
    (markedVertices is a).Sublist is
  | [], _ => .slnil
  | i :: is, a => by
    unfold markedVertices
    split
    · exact List.nil_sublist _
    · split
      · exact .cons_cons i (markedVertices_sublist is (a >>> 1))
      · exact .cons i (markedVertices_sublist is (a >>> 1))

private theorem markedVertices_nodup (a : Nat) : (markedVertices vertices a).Nodup :=
  (List.nodup_finRange 21).sublist (markedVertices_sublist vertices a)

private def walkInner (p m : Nat) (go : Fin 21 → Fin 21 → Nat → Option Nat)
    (i : Fin 21) (pi mi : Nat) : List (Fin 21) → Nat → Option Nat
  | [], w => some w
  | j :: js, w =>
    if (pi &&& row7 p j == 0) && (mi &&& row21 m j == 0) then
      match go i j w with
      | none => none
      | some q => walkInner p m go i pi mi js q
    else walkInner p m go i pi mi js w

private theorem walkInner_ok {p m : Nat} {go : Fin 21 → Fin 21 → Nat → Option Nat}
    {i : Fin 21} {pi mi : Nat} {s : List (Fin 21)} {w out : Nat}
    (ok : walkInner p m go i pi mi s w = some out) :
    ∀ j ∈ s, pi &&& row7 p j = 0 → mi &&& row21 m j = 0 → ∃ q r, go i j q = some r := by
  induction s generalizing w with
  | nil => simp
  | cons x xs ih =>
    rw [walkInner] at ok
    split at ok
    · rename_i hcond
      split at ok
      · contradiction
      · rename_i q hgo
        intro j hj h1 h2
        rcases List.mem_cons.mp hj with rfl | tail
        · exact ⟨w, q, hgo⟩
        · exact ih ok j tail h1 h2
    · rename_i hcond
      intro j hj h1 h2
      rcases List.mem_cons.mp hj with rfl | tail
      · simp [h1, h2] at hcond
      · exact ih ok j tail h1 h2

private def walkPairs (p m : Nat) (go : Fin 21 → Fin 21 → Nat → Option Nat) :
    List (Fin 21) → Nat → Option Nat
  | [], w => some w
  | i :: s, w =>
    match walkInner p m go i (row7 p i) (row21 m i) s w with
    | none => none
    | some q => walkPairs p m go s q

private theorem walkPairs_indep {G : SimpleGraph (Fin 21)} {p m : Nat}
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j))
    (kn : Known G m) {go : Fin 21 → Fin 21 → Nat → Option Nat}
    {s : List (Fin 21)} {w out : Nat}
    (ok : walkPairs p m go s w = some out)
    (no : ∀ i j q r, go i j q = some r → ¬ G.Adj i j) : Gᶜ.IsClique s.toFinset := by
  induction s generalizing w with
  | nil => simp
  | cons i s ih =>
    rw [walkPairs] at ok
    split at ok
    · contradiction
    · rename_i q hinner
      have miss (j : Fin 21) (hj : j ∈ s) (e : G.Adj i j) : False := by
        have hposs := possible_of_edge tri apart kn e
        obtain ⟨q0, r0, hgo⟩ := walkInner_ok hinner j hj hposs.1 hposs.2
        exact no i j q0 r0 hgo e
      have tail := ih ok
      intro x hx y hy ne
      rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | xs
      · rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | ys
        · exact (ne rfl).elim
        · exact ⟨ne, miss _ ys⟩
      · rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | ys
        · exact ⟨ne, fun e => miss _ xs e.symm⟩
        · exact tail (List.mem_toFinset.mpr xs) (List.mem_toFinset.mpr ys) ne

private def walk (p : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | k + 1, w, m =>
    let s := markedVertices vertices (w &&& 2097151)
    if pop7 (labelBits p s) < s.length then
      walkPairs p m (fun i j q => walk p k q (addEdge m i j)) s (w >>> 21)
    else none

private theorem walk_sound {G : SimpleGraph (Fin 21)} {p m : Nat}
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (rows p)).card)
    {k w out : Nat} (kn : Known G m) (ok : walk p k w m = some out) : False := by
  induction k generalizing w m out with
  | zero => simp [walk] at ok
  | succ k ih =>
    rw [walk] at ok
    split at ok
    · rename_i test
      let s := markedVertices vertices (w &&& 2097151)
      have hind := walkPairs_indep tri apart kn ok (fun i j q r hgo edge => ih (add_sound kn edge) hgo)
      have bound := (hall _ hind).trans (labels_bound p s)
      have nd : s.Nodup := markedVertices_nodup (w &&& 2097151)
      rw [List.toFinset_card_of_nodup nd] at bound
      exact (not_lt_of_ge bound) test
    · contradiction

private def valid (x : Nat × Nat) : Bool := decide (walk x.1 64 x.2 0 = some 0)

private theorem sound (x : Nat × Nat) (ok : valid x = true) : Impossible x.1 := by
  intro G tri apart hall
  exact walk_sound tri apart hall (fun _ _ h => by simp at h) (of_decide_eq_true ok)

private theorem of_valid (xs : List (Nat × Nat)) (ok : xs.all valid = true) :
    ∀ p ∈ xs.map Prod.fst, Impossible p := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact sound e (List.all_eq_true.mp ok e he)

-- Fast BST membership check for certified p values
private inductive SetTree where
  | empty
  | node (v : Nat) (l r : SetTree)

private def SetTree.mem (x : Nat) : SetTree → Bool
  | .empty => false
  | .node v l r =>
    if x == v then true
    else if x < v then l.mem x
    else r.mem x

private def SetTree.All (P : Nat → Prop) : SetTree → Prop
  | .empty => True
  | .node v l r => P v ∧ l.All P ∧ r.All P

private theorem SetTree.mem_all {P : Nat → Prop} {t : SetTree} (ht : t.All P) {x : Nat}
    (hx : t.mem x = true) : P x := by
  induction t with
  | empty => simp [SetTree.mem] at hx
  | node v l r ihl ihr =>
    unfold SetTree.mem at hx
    split at hx
    · rename_i heq
      exact (beq_iff_eq.mp heq) ▸ ht.1
    · split at hx
      · exact ihl ht.2.1 hx
      · exact ihr ht.2.2 hx

private def buildTreeAux : Nat → List Nat → SetTree
  | 0, _ => .empty
  | _ + 1, [] => .empty
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match xs.drop mid with
    | [] => .empty
    | v :: right => .node v (buildTreeAux fuel (xs.take mid)) (buildTreeAux fuel right)

private theorem buildTreeAux_all {P : Nat → Prop} :
    ∀ (fuel : Nat) (xs : List Nat), (∀ x ∈ xs, P x) → (buildTreeAux fuel xs).All P
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | fuel + 1, x :: xs, h => by
    unfold buildTreeAux
    dsimp only
    cases hdrop : (x :: xs).drop ((x :: xs).length / 2) with
    | nil => trivial
    | cons v right =>
      have hv_mem : v ∈ x :: xs := by
        have : v ∈ (x :: xs).drop ((x :: xs).length / 2) := by rw [hdrop]; simp
        exact List.mem_of_mem_drop this
      have hleft : ∀ y ∈ (x :: xs).take ((x :: xs).length / 2), P y :=
        fun y hy => h y (List.mem_of_mem_take hy)
      have hright : ∀ y ∈ right, P y := fun y hy => by
        have : y ∈ (x :: xs).drop ((x :: xs).length / 2) := by rw [hdrop]; exact List.mem_cons_of_mem v hy
        exact h y (List.mem_of_mem_drop this)
      exact ⟨h v hv_mem, buildTreeAux_all fuel _ hleft, buildTreeAux_all fuel _ hright⟩

-- Bitmask <-> Finset (Fin 7) bridge
private def ofMask (m : Nat) : Finset (Fin 7) :=
  univ.filter fun a : Fin 7 => m.testBit a.val = true

private lemma ofMask_lt_inj {m1 m2 : Nat} (h1 : m1 < 128) (h2 : m2 < 128)
    (heq : ofMask m1 = ofMask m2) : m1 = m2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · have h := Finset.ext_iff.mp heq ⟨k, hk⟩
    simp only [ofMask, mem_filter, mem_univ, true_and] at h
    exact Bool.eq_iff_iff.mpr h
  · have hm1 : m1.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ k)))
    have hm2 : m2.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ k)))
    rw [hm1, hm2]

private def pack21Aux : Nat → List Nat → Nat
  | _, [] => 0
  | shift, m :: ms => (m <<< shift) ||| pack21Aux (shift + 7) ms

private def pack21 (ms : List Nat) : Nat := pack21Aux 0 ms

private lemma testBit_pack21Aux :
    ∀ (ms : List Nat) (shift idx k : Nat), (∀ m ∈ ms, m < 128) → (hidx : idx < ms.length) → k < 7 →
      (pack21Aux shift ms).testBit (shift + 7 * idx + k) = (ms[idx]'hidx).testBit k
  | [], _, _, _, _, hlt, _ => by simp at hlt
  | m :: ms, shift, idx, k, hlt128, hidx, hk => by
    cases idx with
    | zero =>
      simp only [pack21Aux, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_zero, Nat.add_zero]
      have hge : shift ≤ shift + k := by omega
      have hsub : shift + k - shift = k := by omega
      have htail : (pack21Aux (shift + 7) ms).testBit (shift + k) = false := by
        have hlow : ∀ (l : List Nat) (s pos : Nat), pos < s → (pack21Aux s l).testBit pos = false := by
          intro l
          induction l with
          | nil => intro _ _ _; simp [pack21Aux]
          | cons a as iha =>
            intro s pos hpos
            simp only [pack21Aux, Nat.testBit_or, Nat.testBit_shiftLeft]
            have h1 : decide (s ≤ pos) = false := decide_eq_false (by omega)
            rw [h1, Bool.false_and, iha (s + 7) pos (by omega), Bool.false_or]
        exact hlow ms (shift + 7) (shift + k) (by omega)
      simp [hge, hsub, htail]
    | succ j =>
      simp only [pack21Aux, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : m.testBit (shift + 7 * (j + 1) + k - shift) = false := by
        apply Nat.testBit_lt_two_pow
        have hm : m < 2 ^ 7 := hlt128 m List.mem_cons_self
        exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ shift + 7 * (j + 1) + k - shift))
      rw [h1, Bool.and_false, Bool.false_or]
      have hpos : shift + 7 * (j + 1) + k = (shift + 7) + 7 * j + k := by omega
      rw [hpos]
      exact testBit_pack21Aux ms (shift + 7) j k
        (fun x hx => hlt128 x (List.mem_cons_of_mem m hx)) (by simp at hidx; omega) hk

private lemma row7_pack21 {ms : List Nat} (hlen : ms.length = 21) (hlt : ∀ m ∈ ms, m < 128)
    (i : Fin 21) : row7 (pack21 ms) i = ms[i.val]'(by omega) := by
  rw [row7_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
      Nat.testBit_shiftRight, pack21]
    have h := testBit_pack21Aux ms 0 i.val k hlt (by omega) hk
    simpa only [Nat.zero_add] using h
  · simp only [Nat.testBit_mod_two_pow, hk, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_lt_two_pow
    have hm : ms[i.val]'(by omega) < 2 ^ 7 := hlt _ (List.getElem_mem _)
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ k))

private lemma rows_pack21 {ms : List Nat} (hlen : ms.length = 21) (hlt : ∀ m ∈ ms, m < 128)
    (i : Fin 21) : rows (pack21 ms) i = ofMask (ms[i.val]'(by omega)) := by
  simp only [rows, ofMask, row7_pack21 hlen hlt i]

-- Symmetry permutation of a 7-bit mask
private def permMask (σ : Equiv.Perm (Fin 7)) (m : Nat) : Nat :=
  (List.finRange 7).foldl (fun acc a => if m.testBit a.val then acc ||| (1 <<< (σ a).val) else acc) 0

private lemma permMask_lt (σ : Equiv.Perm (Fin 7)) (m : Nat) : permMask σ m < 128 := by
  have haux : ∀ (l : List (Fin 7)) (acc : Nat), acc < 128 →
      (l.foldl (fun acc a => if m.testBit a.val then acc ||| (1 <<< (σ a).val) else acc) acc) < 128 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a as ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · apply Nat.or_lt_two_pow (n := 7) hacc
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) (σ a).isLt
      · exact hacc
  exact haux _ 0 (by omega)

private lemma testBit_permMask (σ : Equiv.Perm (Fin 7)) (m : Nat) (b : Fin 7) :
    (permMask σ m).testBit b.val = m.testBit (σ.symm b).val := by
  have hfold : ∀ (l : List (Fin 7)) (acc : Nat),
      (l.foldl (fun acc a => if m.testBit a.val then acc ||| (1 <<< (σ a).val) else acc) acc).testBit b.val =
        (acc.testBit b.val || decide (∃ a ∈ l, m.testBit a.val = true ∧ σ a = b)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc
      rw [List.foldl_cons, ih]
      by_cases hm : m.testBit a.val = true
      · simp only [hm, ite_true, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hab : σ a = b
        · simp [hab, hm]
        · have hne : (σ a).val ≠ b.val := fun h => hab (Fin.ext h)
          simp [hab, hne]
      · have hmf : m.testBit a.val = false := Bool.eq_false_iff.mpr hm
        simp [hmf]
  unfold permMask
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, hm, rfl⟩
    simpa only [Equiv.symm_apply_apply] using hm
  · intro hm
    exact ⟨σ.symm b, List.mem_finRange _, hm, σ.apply_symm_apply b⟩

private lemma ofMask_permMask (σ : Equiv.Perm (Fin 7)) (m : Nat) :
    ofMask (permMask σ m) = (ofMask m).map σ.toEmbedding := by
  ext b
  simp only [ofMask, mem_filter, mem_univ, true_and, mem_map_equiv, testBit_permMask]

-- Sorting a list of Nats (insertion sort, trivial permutation + nodup proofs)
private def insSort : Nat → List Nat → List Nat
  | x, [] => [x]
  | x, y :: ys => if x ≤ y then x :: y :: ys else y :: insSort x ys

private def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insSort x (sortNat xs)

private lemma mem_insSort {x y : Nat} {ys : List Nat} : y ∈ insSort x ys ↔ y = x ∨ y ∈ ys := by
  induction ys with
  | nil => simp [insSort]
  | cons z zs ih =>
    unfold insSort
    split
    · simp
    · simp only [List.mem_cons, ih]; tauto

private lemma mem_sortNat {x : Nat} {xs : List Nat} : x ∈ sortNat xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons a as ih => simp only [sortNat, mem_insSort, ih, List.mem_cons]

private lemma length_insSort (x : Nat) (ys : List Nat) : (insSort x ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons z zs ih => unfold insSort; split <;> simp [ih]

private lemma length_sortNat (xs : List Nat) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [sortNat, length_insSort, ih]

private lemma nodup_insSort {x : Nat} {ys : List Nat} (hx : x ∉ ys) (hys : ys.Nodup) :
    (insSort x ys).Nodup := by
  induction ys with
  | nil => simp [insSort]
  | cons z zs ih =>
    unfold insSort
    split
    · exact List.nodup_cons.mpr ⟨hx, hys⟩
    · rw [List.nodup_cons] at hys
      simp only [List.mem_cons, not_or] at hx
      exact List.nodup_cons.mpr ⟨fun h => hx.1 (mem_insSort.mp h |>.elim Eq.symm (fun hz => (hys.1 hz).elim)), ih hx.2 hys.2⟩

private lemma nodup_sortNat {xs : List Nat} (h : xs.Nodup) : (sortNat xs).Nodup := by
  induction xs with
  | nil => simp [sortNat]
  | cons a as ih =>
    rw [List.nodup_cons] at h
    exact nodup_insSort (fun hm => h.1 (mem_sortNat.mp hm)) (ih h.2)

-- Transport (G, L) along σ and an injective row-matching f : Fin 21 → Fin 21
private theorem transport_impossible
    {G : SimpleGraph (Fin 21)} {L : Fin 21 → Finset (Fin 7)}
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (L i) (L j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)
    {S : Finset (Finset (Fin 7))} (hcov : ∀ r ∈ S, ∃ i, L i = r)
    (σ : Equiv.Perm (Fin 7)) {p : Nat}
    (hmem : ∀ i : Fin 21, rows p i ∈ S.image (fun r => r.map σ.toEmbedding))
    (hinj : ∀ i j : Fin 21, rows p i = rows p j → i = j)
    (himp : Impossible p) : False := by
  have hex : ∀ i : Fin 21, ∃ j : Fin 21, (L j).map σ.toEmbedding = rows p i := by
    intro i
    obtain ⟨r, hr, heq⟩ := mem_image.mp (hmem i)
    obtain ⟨j, hj⟩ := hcov r hr
    exact ⟨j, hj.symm ▸ heq⟩
  choose f hf using hex
  have f_inj : Function.Injective f := by
    intro a b hab
    apply hinj
    rw [← hf a, ← hf b, hab]
  let G' : SimpleGraph (Fin 21) := G.comap f
  have emb : G' ↪g G := SimpleGraph.Embedding.comap ⟨f, f_inj⟩ G
  apply himp G'
  · exact tri.comap emb.isContained
  · intro i j hij
    have hd : Disjoint (L (f i)) (L (f j)) := apart (f i) (f j) hij
    rw [← hf i, ← hf j]
    exact Finset.disjoint_map σ.toEmbedding |>.mpr hd
  · intro I hI
    have hIc : Gᶜ.IsClique (I.image f) := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      have hab : a ≠ b := fun h => hxy (congrArg f h)
      exact ⟨hxy, (hI ha hb hab).2⟩
    have h1 := hall (I.image f) hIc
    rw [card_image_of_injective I f_inj] at h1
    have h2 : ((I.image f).biUnion L).map σ.toEmbedding = I.biUnion (rows p) := by
      ext x
      simp only [mem_map, mem_biUnion, mem_image, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, ⟨j, ⟨i, hi, rfl⟩, hy⟩, rfl⟩
        exact ⟨i, hi, by rw [← hf i]; exact mem_map.mpr ⟨y, hy, rfl⟩⟩
      · rintro ⟨i, hi, hx⟩
        rw [← hf i] at hx
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact ⟨y, ⟨f i, ⟨i, hi, rfl⟩, hy⟩, rfl⟩
    rw [← h2, card_map]
    exact h1

-- Subset enumerator with exact degree-vector pruning on U = {0,1,2,3,4}
private def countBit (xs : List Nat) (b : Nat) : Nat :=
  xs.countP (fun m => m.testBit b)

private lemma countBit_nil (b : Nat) : countBit [] b = 0 := rfl

private lemma countBit_cons (m : Nat) (ms : List Nat) (b : Nat) :
    countBit (m :: ms) b = (if m.testBit b then 1 else 0) + countBit ms b := by
  simp only [countBit, List.countP_cons]
  split <;> omega

private lemma countBit_append (xs ys : List Nat) (b : Nat) :
    countBit (xs ++ ys) b = countBit xs b + countBit ys b := by
  simp only [countBit, List.countP_append]

private def chooseList : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (chooseList xs k).map (x :: ·) ++ chooseList xs (k + 1)

private lemma mem_chooseList {pool picked : List Nat} {k : Nat}
    (hsub : picked.Sublist pool) (hlen : picked.length = k) :
    picked ∈ chooseList pool k := by
  induction hsub generalizing k with
  | slnil =>
    simp only [List.length_nil] at hlen
    subst hlen; simp [chooseList]
  | cons a h ih =>
    cases k with
    | zero =>
      have hnil := List.length_eq_zero_iff.mp hlen
      subst hnil; simp [chooseList]
    | succ k' =>
      exact List.mem_append_right _ (ih hlen)
  | cons_cons a h ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih hlen, rfl⟩)

private def degStep (m d0 d1 d2 d3 d4 : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  let b0 := if m.testBit 0 then 1 else 0
  let b1 := if m.testBit 1 then 1 else 0
  let b2 := if m.testBit 2 then 1 else 0
  let b3 := if m.testBit 3 then 1 else 0
  let b4 := if m.testBit 4 then 1 else 0
  if b0 ≤ d0 && b1 ≤ d1 && b2 ≤ d2 && b3 ≤ d3 && b4 ≤ d4 then
    some (d0 - b0, d1 - b1, d2 - b2, d3 - b3, d4 - b4)
  else none

private def genSubsets : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → List (List Nat)
  | [], 0, 0, 0, 0, 0, 0 => [[]]
  | [], _, _, _, _, _, _ => []
  | m :: ms, k, d0, d1, d2, d3, d4 =>
    let without := genSubsets ms k d0 d1 d2 d3 d4
    match k with
    | 0 => without
    | k' + 1 =>
      match degStep m d0 d1 d2 d3 d4 with
      | none => without
      | some (r0, r1, r2, r3, r4) =>
        (genSubsets ms k' r0 r1 r2 r3 r4).map (m :: ·) ++ without

private lemma mem_genSubsets {pool picked : List Nat} {k d0 d1 d2 d3 d4 : Nat}
    (hsub : picked.Sublist pool) (hlen : picked.length = k)
    (h0 : countBit picked 0 = d0) (h1 : countBit picked 1 = d1)
    (h2 : countBit picked 2 = d2) (h3 : countBit picked 3 = d3)
    (h4 : countBit picked 4 = d4) :
    picked ∈ genSubsets pool k d0 d1 d2 d3 d4 := by
  induction hsub generalizing k d0 d1 d2 d3 d4 with
  | slnil =>
    simp only [List.length_nil] at hlen
    simp only [countBit_nil] at h0 h1 h2 h3 h4
    subst hlen; subst h0; subst h1; subst h2; subst h3; subst h4
    simp [genSubsets]
  | cons a h ih =>
    unfold genSubsets
    cases k with
    | zero => exact ih hlen h0 h1 h2 h3 h4
    | succ k' =>
      cases degStep a d0 d1 d2 d3 d4 with
      | none => exact ih hlen h0 h1 h2 h3 h4
      | some _ => exact List.mem_append_right _ (ih hlen h0 h1 h2 h3 h4)
  | cons_cons a h ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [countBit_cons] at h0 h1 h2 h3 h4
      unfold genSubsets
      have hstep : degStep a d0 d1 d2 d3 d4 =
          some (d0 - (if a.testBit 0 then 1 else 0),
                d1 - (if a.testBit 1 then 1 else 0),
                d2 - (if a.testBit 2 then 1 else 0),
                d3 - (if a.testBit 3 then 1 else 0),
                d4 - (if a.testBit 4 then 1 else 0)) := by
        unfold degStep
        have : ((if a.testBit 0 then 1 else 0) ≤ d0 &&
                (if a.testBit 1 then 1 else 0) ≤ d1 &&
                (if a.testBit 2 then 1 else 0) ≤ d2 &&
                (if a.testBit 3 then 1 else 0) ≤ d3 &&
                (if a.testBit 4 then 1 else 0) ≤ d4) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
        simp only [this, ite_true]
      rw [hstep]
      apply List.mem_append_left
      refine List.mem_map.mpr ⟨_, ih hlen (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩

-- Filter pool helper
private def filterPool (pool : List Nat) (S : Finset (Finset (Fin 7))) : List Nat :=
  pool.filter fun m => decide (ofMask m ∈ S)

private lemma filterPool_sublist (pool : List Nat) (S : Finset (Finset (Fin 7))) :
    (filterPool pool S).Sublist pool :=
  List.filter_sublist

private lemma filterPool_nodup {pool : List Nat} (hnd : pool.Nodup) (S : Finset (Finset (Fin 7))) :
    (filterPool pool S).Nodup :=
  hnd.filter _

private lemma filterPool_toFinset {pool : List Nat} (S : Finset (Finset (Fin 7)))
    (hsub : S ⊆ (pool.map ofMask).toFinset) :
    ((filterPool pool S).map ofMask).toFinset = S := by
  ext s
  simp only [List.mem_toFinset, List.mem_map, filterPool, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨m, ⟨_, hm⟩, rfl⟩; exact hm
  · intro hs
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub hs))
    exact ⟨m, ⟨hm, hs⟩, rfl⟩

private lemma filterPool_length {pool : List Nat} (hnd : pool.Nodup) (hlt : ∀ m ∈ pool, m < 128)
    {S : Finset (Finset (Fin 7))} (hsub : S ⊆ (pool.map ofMask).toFinset) :
    (filterPool pool S).length = S.card := by
  have hmap_nd : ((filterPool pool S).map ofMask).Nodup := by
    apply List.Nodup.map_on _ (filterPool_nodup hnd S)
    intro x hx y hy heq
    exact ofMask_lt_inj (hlt x (List.mem_of_mem_filter hx)) (hlt y (List.mem_of_mem_filter hy)) heq
  calc (filterPool pool S).length
      = ((filterPool pool S).map ofMask).length := (List.length_map _).symm
    _ = ((filterPool pool S).map ofMask).toFinset.card := (List.toFinset_card_of_nodup hmap_nd).symm
    _ = S.card := by rw [filterPool_toFinset S hsub]

private lemma filterPool_countBit {pool : List Nat} (hnd : pool.Nodup) (hlt : ∀ m ∈ pool, m < 128)
    {S : Finset (Finset (Fin 7))} (hsub : S ⊆ (pool.map ofMask).toFinset) (a : Fin 7) :
    countBit (filterPool pool S) a.val = (S.filter (fun t => a ∈ t)).card := by
  have hmap_nd : ((filterPool pool S).map ofMask).Nodup := by
    apply List.Nodup.map_on _ (filterPool_nodup hnd S)
    intro x hx y hy heq
    exact ofMask_lt_inj (hlt x (List.mem_of_mem_filter hx)) (hlt y (List.mem_of_mem_filter hy)) heq
  have hfilt_nd : (((filterPool pool S).filter (fun m => m.testBit a.val)).map ofMask).Nodup :=
    hmap_nd.sublist (List.Sublist.map _ List.filter_sublist)
  have hset : (((filterPool pool S).filter (fun m => m.testBit a.val)).map ofMask).toFinset =
      S.filter (fun t => a ∈ t) := by
    ext t
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, filterPool, decide_eq_true_eq, mem_filter]
    constructor
    · rintro ⟨m, ⟨⟨_, hmS⟩, hbit⟩, rfl⟩
      exact ⟨hmS, by simp [ofMask, hbit]⟩
    · rintro ⟨htS, hat⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub htS))
      have hbit : m.testBit a.val = true := by simpa [ofMask] using hat
      exact ⟨m, ⟨⟨hm, htS⟩, hbit⟩, rfl⟩
  rw [← hset, List.toFinset_card_of_nodup hfilt_nd, List.length_map, countBit, List.countP_eq_length_filter]

-- Problem-specific pools and symmetries
private def pMasks : List Nat := [33, 65, 6, 24]
private def base12 : List Nat := [127, 1, 2, 4, 8, 16, 32, 64] ++ pMasks
private def poolA : List Nat := [97, 98, 100, 104, 112]
private def poolD : List Nat := [7, 11, 19, 13, 21, 25, 14, 22, 26, 28]
private def poolY : List Nat := [35, 37, 41, 49, 38, 42, 50, 44, 52, 56]
private def poolZ : List Nat := [67, 69, 73, 81, 70, 74, 82, 76, 84, 88]

private def symFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 4, 6, 5]
  | 2 => ![0, 3, 4, 1, 2, 5, 6]
  | 3 => ![0, 3, 4, 1, 2, 6, 5]
  | 4 => ![0, 1, 2, 4, 3, 5, 6]
  | 5 => ![0, 1, 2, 4, 3, 6, 5]
  | 6 => ![0, 4, 3, 1, 2, 5, 6]
  | 7 => ![0, 4, 3, 1, 2, 6, 5]
  | 8 => ![0, 2, 1, 3, 4, 5, 6]
  | 9 => ![0, 2, 1, 3, 4, 6, 5]
  | 10 => ![0, 3, 4, 2, 1, 5, 6]
  | 11 => ![0, 3, 4, 2, 1, 6, 5]
  | 12 => ![0, 2, 1, 4, 3, 5, 6]
  | 13 => ![0, 2, 1, 4, 3, 6, 5]
  | 14 => ![0, 4, 3, 2, 1, 5, 6]
  | 15 => ![0, 4, 3, 2, 1, 6, 5]
  | _ => id

private def symInvFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 4, 6, 5]
  | 2 => ![0, 3, 4, 1, 2, 5, 6]
  | 3 => ![0, 3, 4, 1, 2, 6, 5]
  | 4 => ![0, 1, 2, 4, 3, 5, 6]
  | 5 => ![0, 1, 2, 4, 3, 6, 5]
  | 6 => ![0, 3, 4, 2, 1, 5, 6]
  | 7 => ![0, 3, 4, 2, 1, 6, 5]
  | 8 => ![0, 2, 1, 3, 4, 5, 6]
  | 9 => ![0, 2, 1, 3, 4, 6, 5]
  | 10 => ![0, 4, 3, 1, 2, 5, 6]
  | 11 => ![0, 4, 3, 1, 2, 6, 5]
  | 12 => ![0, 2, 1, 4, 3, 5, 6]
  | 13 => ![0, 2, 1, 4, 3, 6, 5]
  | 14 => ![0, 4, 3, 2, 1, 5, 6]
  | 15 => ![0, 4, 3, 2, 1, 6, 5]
  | _ => id

private def symPerm (k : Nat) : Equiv.Perm (Fin 7) :=
  match k with
  | 0 => ⟨symFun 0, symInvFun 0, by decide, by decide⟩
  | 1 => ⟨symFun 1, symInvFun 1, by decide, by decide⟩
  | 2 => ⟨symFun 2, symInvFun 2, by decide, by decide⟩
  | 3 => ⟨symFun 3, symInvFun 3, by decide, by decide⟩
  | 4 => ⟨symFun 4, symInvFun 4, by decide, by decide⟩
  | 5 => ⟨symFun 5, symInvFun 5, by decide, by decide⟩
  | 6 => ⟨symFun 6, symInvFun 6, by decide, by decide⟩
  | 7 => ⟨symFun 7, symInvFun 7, by decide, by decide⟩
  | 8 => ⟨symFun 8, symInvFun 8, by decide, by decide⟩
  | 9 => ⟨symFun 9, symInvFun 9, by decide, by decide⟩
  | 10 => ⟨symFun 10, symInvFun 10, by decide, by decide⟩
  | 11 => ⟨symFun 11, symInvFun 11, by decide, by decide⟩
  | 12 => ⟨symFun 12, symInvFun 12, by decide, by decide⟩
  | 13 => ⟨symFun 13, symInvFun 13, by decide, by decide⟩
  | 14 => ⟨symFun 14, symInvFun 14, by decide, by decide⟩
  | 15 => ⟨symFun 15, symInvFun 15, by decide, by decide⟩
  | _ => Equiv.refl _

private def permMaskFast (f : Fin 7 → Fin 7) (m : Nat) : Nat :=
  (if m.testBit 0 then 1 <<< (f 0).val else 0) |||
  (if m.testBit 1 then 1 <<< (f 1).val else 0) |||
  (if m.testBit 2 then 1 <<< (f 2).val else 0) |||
  (if m.testBit 3 then 1 <<< (f 3).val else 0) |||
  (if m.testBit 4 then 1 <<< (f 4).val else 0) |||
  (if m.testBit 5 then 1 <<< (f 5).val else 0) |||
  (if m.testBit 6 then 1 <<< (f 6).val else 0)

private lemma testBit_bitIf (c : Bool) (n b : Nat) :
    (if c then 1 <<< n else 0).testBit b = (c && decide (n = b)) := by
  cases c <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

private lemma permMaskFast_eq (k : Nat) (hk : k < 16) (m : Nat) :
    permMaskFast (symFun k) m = permMask (symPerm k) m := by
  have hfn : ∀ a : Fin 7, symFun k a = symPerm k a := by
    have h : ∀ j : Fin 16, ∀ a : Fin 7, symFun j.val a = symPerm j.val a := by decide +kernel
    exact h ⟨k, hk⟩
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 7
  · rw [testBit_permMask (symPerm k) m ⟨b, hb⟩]
    have heq (i : Fin 7) : decide ((symFun k i).val = b) = decide (i = (symPerm k).symm ⟨b, hb⟩) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, hfn i]
      constructor
      · intro h; exact (Equiv.eq_symm_apply _).mpr (Fin.ext h)
      · intro h; subst h; simp
    unfold permMaskFast
    simp only [Nat.testBit_or, testBit_bitIf, heq]
    generalize (symPerm k).symm ⟨b, hb⟩ = c
    fin_cases c <;> simp
  · have hlt1 : permMask (symPerm k) m < 2 ^ 7 := permMask_lt (symPerm k) m
    have hlt2 : permMaskFast (symFun k) m < 2 ^ 7 := by
      unfold permMaskFast
      have hb_lt (a : Fin 7) : (if m.testBit a.val then 1 <<< (symFun k a).val else 0) < 2 ^ 7 := by
        split
        · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (symFun k a).isLt
        · omega
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
        (Nat.or_lt_two_pow (Nat.or_lt_two_pow (hb_lt 0) (hb_lt 1)) (hb_lt 2)) (hb_lt 3)) (hb_lt 4)) (hb_lt 5)) (hb_lt 6)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ b))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ b)))]

private def permMaskBit : Nat → Nat → Nat
  | 0, m => m
  | 1, m => ((m &&& 64) >>> 1) ||| (m &&& 31) ||| ((m &&& 32) <<< 1)
  | 2, m => ((m &&& 24) >>> 2) ||| (m &&& 97) ||| ((m &&& 6) <<< 2)
  | 3, m => ((m &&& 24) >>> 2) ||| ((m &&& 64) >>> 1) ||| (m &&& 1) ||| ((m &&& 32) <<< 1) ||| ((m &&& 6) <<< 2)
  | 4, m => ((m &&& 16) >>> 1) ||| (m &&& 103) ||| ((m &&& 8) <<< 1)
  | 5, m => ((m &&& 80) >>> 1) ||| (m &&& 7) ||| ((m &&& 40) <<< 1)
  | 6, m => ((m &&& 24) >>> 2) ||| (m &&& 97) ||| ((m &&& 4) <<< 1) ||| ((m &&& 2) <<< 3)
  | 7, m => ((m &&& 24) >>> 2) ||| ((m &&& 64) >>> 1) ||| (m &&& 1) ||| ((m &&& 36) <<< 1) ||| ((m &&& 2) <<< 3)
  | 8, m => ((m &&& 4) >>> 1) ||| (m &&& 121) ||| ((m &&& 2) <<< 1)
  | 9, m => ((m &&& 68) >>> 1) ||| (m &&& 25) ||| ((m &&& 34) <<< 1)
  | 10, m => ((m &&& 16) >>> 3) ||| ((m &&& 8) >>> 1) ||| (m &&& 97) ||| ((m &&& 6) <<< 2)
  | 11, m => ((m &&& 16) >>> 3) ||| ((m &&& 72) >>> 1) ||| (m &&& 1) ||| ((m &&& 32) <<< 1) ||| ((m &&& 6) <<< 2)
  | 12, m => ((m &&& 20) >>> 1) ||| (m &&& 97) ||| ((m &&& 10) <<< 1)
  | 13, m => ((m &&& 84) >>> 1) ||| (m &&& 1) ||| ((m &&& 42) <<< 1)
  | 14, m => ((m &&& 16) >>> 3) ||| ((m &&& 8) >>> 1) ||| (m &&& 97) ||| ((m &&& 4) <<< 1) ||| ((m &&& 2) <<< 3)
  | 15, m => ((m &&& 16) >>> 3) ||| ((m &&& 72) >>> 1) ||| (m &&& 1) ||| ((m &&& 36) <<< 1) ||| ((m &&& 2) <<< 3)
  | _, m => m

private lemma permMaskBit_eq (k : Nat) (hk : k < 16) (m : Nat) (hm : m < 128) :
    permMaskBit k m = permMaskFast (symFun k) m := by
  have h : ∀ j : Fin 16, ∀ x : Fin 128, permMaskBit j.val x.val = permMaskFast (symFun j.val) x.val := by
    decide +kernel
  exact h ⟨k, hk⟩ ⟨m, hm⟩

private def permMasks (k : Nat) (ts : List Nat) : List Nat :=
  sortNat (ts.map (permMaskBit k))

private def base12Val : Nat := 0x301a0a1808080808080ff

private lemma base12Val_eq : base12Val = pack21 base12 := by decide +kernel

private lemma pack21Aux_shift (s d : Nat) (ms : List Nat) :
    pack21Aux (s + d) ms = pack21Aux s ms <<< d := by
  induction ms generalizing s with
  | nil => simp [pack21Aux]
  | cons m ms ih =>
    simp only [pack21Aux]
    have h1 : s + d + 7 = (s + 7) + d := by omega
    rw [h1, ih (s + 7)]
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hbd : d ≤ b
    · have hs : decide (s + d ≤ b) = decide (s ≤ b - d) := by
        apply Bool.eq_iff_iff.mpr; simp; omega
      have hsub : b - (s + d) = b - d - s := by omega
      simp [hbd, hs, hsub]
    · have hs : ¬ (s + d ≤ b) := by omega
      simp [hbd, hs]

private lemma pack21Aux_append (s : Nat) (xs ys : List Nat) :
    pack21Aux s (xs ++ ys) = pack21Aux s xs ||| pack21Aux (s + 7 * xs.length) ys := by
  induction xs generalizing s with
  | nil => simp [pack21Aux]
  | cons x xs ih =>
    simp only [List.cons_append, pack21Aux, List.length_cons, ih (s + 7), Nat.or_assoc]
    rw [show s + 7 + 7 * xs.length = s + 7 * (xs.length + 1) by omega]

private lemma pack21_base12_append (ms : List Nat) :
    pack21 (base12 ++ ms) = base12Val ||| (pack21 ms <<< 84) := by
  rw [base12Val_eq, pack21, pack21, pack21, pack21Aux_append]
  have hlen : 7 * base12.length = 84 := by decide
  rw [hlen, Nat.zero_add, ← pack21Aux_shift 0 84 ms, Nat.zero_add]

private def canonLoop (ts : List Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, bk, bv => (bk, bv)
  | k + 1, bk, bv =>
    let v := pack21 (permMasks k ts)
    if v < bv then canonLoop ts k k v else canonLoop ts k bk bv

private def canonPack (ts : List Nat) : Nat × Nat :=
  let r := canonLoop ts 15 15 (pack21 (permMasks 15 ts))
  (r.1, base12Val ||| (r.2 <<< 84))

private lemma canonPack_spec (ts : List Nat) :
    ∃ k < 16, (canonPack ts).1 = k ∧ (canonPack ts).2 = pack21 (base12 ++ permMasks k ts) := by
  have hloop : ∀ (n bk bv : Nat), n ≤ 16 → bk < 16 → bv = pack21 (permMasks bk ts) →
      ∃ k < 16, (canonLoop ts n bk bv).1 = k ∧ (canonLoop ts n bk bv).2 = pack21 (permMasks k ts) := by
    intro n
    induction n with
    | zero => intro bk bv _ hbk hbv; exact ⟨bk, hbk, rfl, hbv⟩
    | succ m ih =>
      intro bk bv hm hbk hbv
      unfold canonLoop
      dsimp only
      split
      · exact ih m (pack21 (permMasks m ts)) (by omega) (by omega) rfl
      · exact ih bk bv (by omega) hbk hbv
  obtain ⟨k, hk, h1, h2⟩ := hloop 15 15 (pack21 (permMasks 15 ts)) (by omega) (by omega) rfl
  refine ⟨k, hk, h1, ?_⟩
  simp only [canonPack, h2, pack21_base12_append]

-- Certified Unit21 proofs
private def b0 : List (Nat × Nat) := [
  (0x68c5161b25870c96301a0a1808080808080ff, 0x80a104040c4020a8006800a04a3f003e23010240c47a046c46061dc000ec1007502140700a030200141000508010600040c),
  (0x68c5161b25870d15301a0a1808080808080ff, 0x120a009030048180141200a0523f0021ec000f41007a04140700a030200141000508010600040c),
  (0x68c5161b44c70d19301a0a1808080808080ff, 0x402881010320031010889d814100c1145e0862f0236130374240181a01d0a00e83007420207902140700a030200141000508010600040c),
  (0x68c5161b45470c96301a0a1808080808080ff, 0x350600402880ea0462030140700a030200141000508010600040c),
  (0x68c5161b45470d15301a0a1808080808080ff, 0x48280240c0120600504802814d41806a05003d8001e8200f40862030140700a030200141000508010600040c),
  (0x68c5161b45868c96301a0a1808080808080ff, 0x405082020620105365026c46061dc000ec1007502140700a030200141000508010600040c),
  (0x68c5161b45870d13301a0a1808080808080ff, 0xa090050281c80800141000508010600040c),
  (0x68c5161b46470c8e301a0a1808080808080ff, 0x11f801),
  (0x68c5161b46470d0d301a0a1808080808080ff, 0x1e820),
  (0x68c5161b84c70c96301a0a1808080808080ff, 0x108600842840034005025e2301b1181ba1200c0d00e8500741803a101140700a030200141000508010600040c),
  (0x68c5161b84c70d15301a0a1808080808080ff, 0x241401206009030028240140a3a1200c0d00e8500741803a101140700a030200141000508010600040c),
  (0x68c5161b85470b15301a0a1808080808080ff, 0x201441008290018820206d41806a0500c68101e8200f40862030140700a030200141000508010600040c),
  (0x68c5161b85868b15301a0a1808080808080ff, 0x40288201052003104040c634080f41007a04140700a030200141000508010600040c),
  (0x68c5161b85870b13301a0a1808080808080ff, 0x1c810),
  (0x68c5161b86470a8e301a0a1808080808080ff, 0x40288201052003104040d1f8010ec1007604140700a030200141000508010600040c),
  (0x68c5161b86470b0d301a0a1808080808080ff, 0x1e820),
  (0x68c5161b86864b0e301a0a1808080808080ff, 0x202841010310082996812e3405b218186e08140700a030200141000508010600040c),
  (0x68c5161b86868a8e301a0a1808080808080ff, 0x805104020a4006208081a3f0039d8000ec1007604140700a030200141000508010600040c),
  (0x68c5161b86868b0d301a0a1808080808080ff, 0x1e820),
  (0x68c5161b8687098e301a0a1808080808080ff, 0x1c820),
  (0x68c5161b86870b0b301a0a1808080808080ff, 0x1c820),
  (0x68c5161b86870d07301a0a1808080808080ff, 0x1c820),
  (0x68c51a1b15870c96301a0a1808080808080ff, 0x851600a14020468190a1e08c11bc10ba501593808e0504301446c1c06011c0102e000a14020468190a03782174a02b81c0040c14c9c04cc1a0f02b0624680a02c040062400340102340541802c120120600284804828a7408f6210790180800c430203020468100b01a10ae402478221466606e1885d8380c02380205c1000d0024140050a0090314e811ec420ba5015c0e002060a64e02660d078158312340e4060280b00c080c800c42024210122100188202068047004048b31283000d00140947e00764601123020f41007a04140700a030200141000508010600040c),
  (0x68c51a1b15870d15301a0a1808080808080ff, 0x120a009030048180141200a0523f0031e81127a0487608140700a030200141000508010600040c),
  (0x68c51a1b44a70d19301a0a1808080808080ff, 0x381582028148006874230003045178218bc08ca4c0dc0a082870260064280b00c051060406040a42003108090820284741403a101140700a030200141000508010600040c),
  (0x68c51a1b45270c96301a0a1808080808080ff, 0x1a8300),
  (0x68c51a1b45270d15301a0a1808080808080ff, 0x1a8300),
  (0x68c51a1b46270c8e301a0a1808080808080ff, 0x1e820),
  (0x68c51a1b46270d0d301a0a1808080808080ff, 0x11f801),
  (0x68c51a1b84a70c96301a0a1808080808080ff, 0x108600842840034005025aa301cc1a0ca8c0dc0a082870260064280b00c051060406040a42003108090820284741403a101140700a030200141000508010600040c),
  (0x68c51a1b84a70d15301a0a1808080808080ff, 0x48180141200a090050281086000815660d05c0a082870260064280b00c051060406040a42003108090820284741403a101140700a030200141000508010600040c),
  (0x68c51a1b85270b15301a0a1808080808080ff, 0x1a8300),
  (0x68c51a1b86270a8e301a0a1808080808080ff, 0x1e820),
  (0x68c51a1b86270b0d301a0a1808080808080ff, 0x6303843104410912ce060a7a0840b02402c14202440120a004851140c80080d27a0842b221108904e07086208b380c29e06102c09400343381821882202c09400340210a010860ce030816048210c0081600409147e00752603293030ec1007604140700a030200141000508010600040c),
  (0x68c51a2b14c70d19301a0a1808080808080ff, 0xc8404)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x68c51a2b15470c96301a0a1808080808080ff, 0x5910641022d0e51119381b27011c0e00a070230340081818250c1c8440e42080160939080810122a642801609180888101228047053a047e0503b038189540442b01930888030602a0c101221001880811687288f211000b049c84048047004a180202c1000d06026002146a90831c84040809144a880055400541802c1200509002850404882024218102a256002020a2024410121214a3312b00e420452106390808101228951000aa800a830058241010501206002848048288006800a04a3f003b23018f40887e08224605880c000141000508010600040c),
  (0x68c51a2b15470d15301a0a1808080808080ff, 0x31302),
  (0x68c51a2b15868c96301a0a1808080808080ff, 0x1a9080548c04a4810060d9c8418f420c00340050251f801ce0a0bb500764603b81418f408ba5024090480142466a024e8c003f0411230200141000508010600040c),
  (0x68c51a2b15870d13301a0a1808080808080ff, 0x9050048180240c00a09005029b8301d8980ee05063d0229130200141000508010600040c),
  (0x68c51a2b24a70d19301a0a1808080808080ff, 0x28302),
  (0x68c51a2b25270c96301a0a1808080808080ff, 0xd1404),
  (0x68c51a2b25270d15301a0a1808080808080ff, 0x9050048180240c00a090050291f8018f40887e082106810830200141000508010600040c),
  (0x68c51a2b26270c8e301a0a1808080808080ff, 0x2024200506180191908c085540422b0130381c48c04c18101806830a1418026e8c02642300298c0c04c060224016051808881006400a0a02a182001a15780120244101210c08150ab0008234400340208d1000d0202441012124f02327111919889d5026056200542802c0a0120a002828048188006802844809050048181010547e00754602081220141147a0862f0230a30200141000508010600040c),
  (0x68c51a2b26270d0d301a0a1808080808080ff, 0x120a009030048180141200a0523f003a93010409147a0861f0232130200141000508010600040c),
  (0x68c51a2b44670d19301a0a1808080808080ff, 0x241401206005029178116d202ca4c0dd0c00e8300741403a1011106808830200141000508010600040c),
  (0x68c51a2b45268c96301a0a1808080808080ff, 0x1a9080949402a4810060d000d0014096721063d0839c1417aa00ea8c07702830aa10841880120523d0233a30068a04345012106810830200141000508010600040c),
  (0x68c51a2b45270d13301a0a1808080808080ff, 0x9050048180140a47a044ea812d34055498187e082106810830200141000508010600040c),
  (0x68c51a2b46268c8e301a0a1808080808080ff, 0x2007204048810144180a10c040c206069d48040ac400b0301a90802a12200c1b390831e841ce0a0bd500754603b814185188020488050451e8210240a0050522f022f1409eaa00355012746010a30200141000508010600040c),
  (0x68c51a2b46270d0b301a0a1808080808080ff, 0x1a9301),
  (0x68c51a2b84670c96301a0a1808080808080ff, 0x8430042142001a002812d5180ca8c0dd0c00e8300741403a1011106808830200141000508010600040c),
  (0x68c51a2b84670d15301a0a1808080808080ff, 0x120a009030048180141200a051d0c00e8300741403a1011106808830200141000508010600040c),
  (0x68c51a2b84a68c96301a0a1808080808080ff, 0x28302),
  (0x68c51a2b84a70d13301a0a1808080808080ff, 0x28302),
  (0x68c51a2b86264b0e301a0a1808080808080ff, 0x1c820),
  (0x68c51a2b86268a8e301a0a1808080808080ff, 0x2a302),
  (0x68c51a2b86268b0d301a0a1808080808080ff, 0x28151040c0d29a808c540200d110060d213808845001905004848014168844807e00b280c0803444018304244a201c018822202442003113c04b108900080d40034080910800c40241200909009028638883010310181980888803444018301905004848014162024420031100188048240121200406809029e82818c0e006208a001a01085008430042180210a0048140121440034002035b814170160180a10c0814800c420242080828405101f802ca03004244a201c010860040b002048a3f0029e821d4980c760443f0412130200141000508010600040c),
  (0x68c51a2b86270b0b301a0a1808080808080ff, 0x1a9301),
  (0x68c5261b25870b15301a0a1808080808080ff, 0x1e0280),
  (0x68c5261b44c70c96301a0a1808080808080ff, 0x19408),
  (0x68c5261b44c70d15301a0a1808080808080ff, 0x1e0280),
  (0x68c5261b45470b15301a0a1808080808080ff, 0x1e0280),
  (0x68c5261b45868b15301a0a1808080808080ff, 0x1e0280),
  (0x68c5261b45870b13301a0a1808080808080ff, 0x1e408),
  (0x68c5261b84c70b15301a0a1808080808080ff, 0x1e0280),
  (0x68c5262b24c70c96301a0a1808080808080ff, 0x19404),
  (0x68c5262b24c70d15301a0a1808080808080ff, 0x241401206009030028240140a079012807014030200141000508010600040c),
  (0x68c5262b25470b15301a0a1808080808080ff, 0x62140108b0800c4012120620502d0c00e4480c40a0090901022c0102a0408b0090a0200c89036080068102a808144421222800682403804ea129a50509a90102a802764290360098b04003439022017a21012140090900c831000d020109079020424446001a0320c00909002054c8016c400a06205080425880504807007902081540800c410105080a20405101e4080c40a0120a00485004818e41807205003d8001e8200f202620302807014030200141000508010600040c),
  (0x68c5262b25868b15301a0a1808080808080ff, 0x1a02e140183080a201329180094a0160019052001a04d813103031a640a011c0212a00a430100848200c821222cd22000c0980a82c13160a01600521800c8281006480068100a42d02209f401b418007b00009048024240f410079012807014030200141000508010600040c),
  (0x68c5262b25870b13301a0a1808080808080ff, 0x3350800340620d03500b0009030402122014810084809050024280402c20031122608912240081326d015c250ab3404e01425a042250291080c840062044418405102020af0980b84c0ed06001ec000f410079022807014030200141000508010600040c),
  (0x68c5262b44c68c96301a0a1808080808080ff, 0x19408)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26730000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x68c5262b44c70d13301a0a1808080808080ff, 0x48280240c01206005048028144fa0088082b702133c109cd0a08fd00678813e1301dc0a08f50253680ae13035ca80079022807014030200141000508010600040c),
  (0x68c5262b45468b15301a0a1808080808080ff, 0x10144200d11001881a848092246781000681404824012120401a13e802212221da04a00d11001886a4130b43003214338881840e002412009090200d19c1415f200fe040770282ba4091da04884a800680c030260d424012090048481a84801a03012090048481006800815790a0730293c0284088a4044429001882020a10144079022001a040212e41807205003d8001e8200f202620302807014030200141000508010600040c),
  (0x68c5262b45470b13301a0a1808080808080ff, 0x390600202880f204620302807014030200141000508010600040c),
  (0x68c5262b45868b13301a0a1808080808080ff, 0x401a2200310100b1681100408d1008488a44810068a016018006880425000d0ce0a0add0053e803f8101f0980ee050440414ba4094ba02b84c0ed06001ec000f410079022807014030200141000508010600040c),
  (0x68c5262b46464b0e301a0a1808080808080ff, 0x141800a0a069080348101a40400141000508010600040c),
  (0x68c5262b46468a8e301a0a1808080808080ff, 0x48580242900740604032026160308501e621333010818186460410858401a2200310210b01e62146b028321400b030108584006201209009029309480240a4805638050820606090a4048429001882020a10144189c0e802a1000d0d886084848b322839d040a00a808888a001a01846010144080828090280141400a0c400340804251f8014fa00e760033a8001dc000ec10075012807014030200141000508010600040c),
  (0x68c5262b46468b0d301a0a1808080808080ff, 0x61202),
  (0x68c5262b4647098e301a0a1808080808080ff, 0x401a11444810068010132003111460810068050916c442440c0db014940062028418405102020a4fa008fd0066a813e23011ba04a6d015c46061dc000ec10075022807014030200141000508010600040c),
  (0x68c5262b46470b0b301a0a1808080808080ff, 0x1e820),
  (0x68c5262b46470d07301a0a1808080808080ff, 0x1e820),
  (0x68c5262b84c68b15301a0a1808080808080ff, 0x61a0210303200d110060c06c1003604080a210018806c040843018680840c0c803444018301a0a00c8282028840062042180090280242801212200d11001882020a04222021122807014030200141000508010600040c),
  (0x68c5262b84c70b13301a0a1808080808080ff, 0x106818025486001a101052a0520c9024232a088070688b04cb805402c080068788a06a12219a141972048170488042407c020360801b0800d80806c08d11609970080f80405c12a016001b0800d82006c0403604100848210c010850401a22003104041408444042242bd007c26022f40970981aad012807014030200141000508010600040c),
  (0x68c5262b86458a8e301a0a1808080808080ff, 0x2214011090088480141800a0a076082807014030200141000508010600040c),
  (0x68c5262b86470b07301a0a1808080808080ff, 0x1e820),
  (0x68c5262b8685898e301a0a1808080808080ff, 0xaf401),
  (0x68c5262b86868b07301a0a1808080808080ff, 0x1e820),
  (0x68c5263314c70c96301a0a1808080808080ff, 0xa8404),
  (0x68c5263314c70d15301a0a1808080808080ff, 0xa8404),
  (0x68c5263315470b15301a0a1808080808080ff, 0x8116b6088d324440d049920c901a0304452022214068240241401206004848902a40408b200312d9023f0281401a202045826a04220a412a8cae90140b024932600ac300190600d04804818088a40120a009030068240320a5b044444148034060121202045900188102e080068411d241022c20606205500331401c89006824862a88204580d04805822024140040a80903198541b6208ca1143508080242448152020152d9023f02812bc10d40a82001a010122080b004058020245c81100428d0190600d0480242480470040b80202c00102aaf400db2047e05039a14117a04d42a00090301110a01a0520031040908204888006810084ab9023c8300e40a0620302807014030200141000508010600040c),
  (0x68c5263315868b15301a0a1808080808080ff, 0x6640a011c0102e00408d01905080424101600402c46a1275c800220a401a03576004bf002af401e014220031040909ec081f2140f70407b0603d8141ae4088bd02409048024245720207e082807014030200141000508010600040c),
  (0x68c5263315870b13301a0a1808080808080ff, 0x489502a1050441500482801214244a800204d5e801b6408bc4a0734282ab405cd0608444180680c20488709828882a040910080580817066a1040302c9134010242040b82001a011106024144023800302c048280320c019053045c291260800686483840204d822e10320c01a090100b004818012120040980485001026080b057a00734282204881024200d01900189000d020109760c07b02835c810e8980244c0a807014030200141000508010600040c),
  (0x68c5263324a70c96301a0a1808080808080ff, 0xb1404),
  (0x68c5263324a70d15301a0a1808080808080ff, 0x241401206009030028240140a788a047e8023d409f41807a0a02807014030200141000508010600040c),
  (0x68c5263325270b15301a0a1808080808080ff, 0x48302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25380000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x68c5263326270a8e301a0a1808080808080ff, 0x898a004054a044850222081829306801a46048070069408105c1402c0040b0400340348c00a506480700605103020c082e0a0160020582001a020488102420cd40c40910900e0f088802058034a04082e0a0160008aa0102c1000d0102440080a8ce811558119ac080898a00a850058140241400505002831000d0201090dd026807014030200141000508010600040c),
  (0x68c5263326270b0d301a0a1808080808080ff, 0xb2404),
  (0x68c5263344670c96301a0a1808080808080ff, 0x1c8300),
  (0x68c5263344670d15301a0a1808080808080ff, 0x1c8300),
  (0x68c5263344a68c96301a0a1808080808080ff, 0x10a0c20488cc1a0a00c1bc9103429102010900a04a950304222280470500b00228901816002a0a10084802848100680240a00a04a001a0085061024402052100189e42815ea00f28c07d0601e828058a042c5012807014030200141000508010600040c),
  (0x68c5263344a70d13301a0a1808080808080ff, 0x48280240c01206005048028145ba00f88a047e8033c409e49808f50256680ac9303f41807a0a02807014030200141000508010600040c),
  (0x68c5263345268b15301a0a1808080808080ff, 0x48302),
  (0x68c5263345270b13301a0a1808080808080ff, 0x48302),
  (0x68c5263346264b0e301a0a1808080808080ff, 0x4c302),
  (0x68c5263346268a8e301a0a1808080808080ff, 0x80470009098200d0048145022208181930e801ec2004170500b02001a14781105283020b8280581000d0102440812128f022670147280ad2244044c501a0280240a00505002831e500572a02fd40056e80237409daa002d50128070140310a0181068500342401a10200141000508010600040c),
  (0x68c5263346268b0d301a0a1808080808080ff, 0x60aa36882001416d020a520a81c882a220a80320a012050048501194840062200c1a9150005c125320381d048090480242403a0300406acb023e82810080d049122011c1354111ba088fd007306829e4210fe00020b8280581000d08006800406830290800c410242081222806200101a080346701848042408160040915760063f0029e821e4980d360446e8121f820592042c9012807014030200141000508010600040c),
  (0x68c526334627098e301a0a1808080808080ff, 0x81220409082048400a0c00505080425008e00140b2003101420c020260d281081220302900481800a0c0401a114680082e0a0160100848102c1000d05ba00cd50206e812b3405e5180228c0a807014030200141000508010600040c),
  (0x68c5263346270b0b301a0a1808080808080ff, 0x1c1300),
  (0x68c5263346270d07301a0a1808080808080ff, 0x409102048440062005019c680b5e8015ba0087e08392603403100409147a0869d0223740959a02b24c0e807014030200141000508010600040c),
  (0x68c5263384670b15301a0a1808080808080ff, 0x1c8300),
  (0x68c5263384a68b15301a0a1808080808080ff, 0x10a0c2048808430042140210a0048240121201205010a0c20488040a4200313b0603d8141f41807a0a02807014030200141000508010600040c),
  (0x68c5263384a70b13301a0a1808080808080ff, 0x198161084914403804415010860024140090a04c130109120240c15604c3aa05100e0201090421800204caf40197204f24c05b2603d8141cd0a08bd0259260603406040a420031040908ab404f41807a0a02807014030200141000508010600040c),
  (0x68c52a1b15870b15301a0a1808080808080ff, 0x1e0280),
  (0x68c52a1b44a70c96301a0a1808080808080ff, 0x1e0280),
  (0x68c52a1b44a70d15301a0a1808080808080ff, 0x1e0280),
  (0x68c52a1b45270b15301a0a1808080808080ff, 0x1e0280),
  (0x68c52a1b46270a8e301a0a1808080808080ff, 0x1e820),
  (0x68c52a1b46270b0d301a0a1808080808080ff, 0x1e0280),
  (0x68c52a1b84a70b15301a0a1808080808080ff, 0x1e0280),
  (0x68c52a2b14c70c96301a0a1808080808080ff, 0x2e10021419101900601a401836c0e062560110ac00908904048a2544002aa00240c1008580502460612001e00050910060c6641209430048448202c002812800683b500770603b230110144200313702820844836a04ba501624605c00c000141000508010600040c),
  (0x68c52a2b14c70d15301a0a1808080808080ff, 0x31302),
  (0x68c52a2b15470b15301a0a1808080808080ff, 0x31302),
  (0x68c52a2b15868b15301a0a1808080808080ff, 0x31302),
  (0x68c52a2b15870b13301a0a1808080808080ff, 0x200d100078100312080b04003408042c024280402c782a07350839894101a0330f0158740a41a068006810085809050024280240c39d004de803b8301d8980880a2100189b814137204b8d01522605c00c000141000508010600040c),
  (0x68c52a2b24a70c96301a0a1808080808080ff, 0x28302),
  (0x68c52a2b24a70d15301a0a1808080808080ff, 0x28302),
  (0x68c52a2b25270b15301a0a1808080808080ff, 0x9222c809091007084021602c110040a8af04368a11a65088dd027a0140903a0109112403808042c0102a2010b0090a0200c94ca11800680160499002dc00146914284ce800c830058126400b348a1426741c00140320c0090a0048495ca01f6008db204760703d8a00481d040034390420408a4804700040aab94036c811cc0a4eb0067d0030f028568442240e825029040216401c2200e12001a0024242004a700211001882020a101442003108042c20288008151008584051040094b64088dd0240c82802c14098940120a004850048188006802044ab9023c8300e4140700302106810830200141000508010600040c),
  (0x68c52a2b26270a8e301a0a1808080808080ff, 0x2a302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23625000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x68c52a2b26270b0d301a0a1808080808080ff, 0x800c42010b16a094d260649a07969804b44200d0482f409c6064e503203020d558117b200f90a0738283a608930a0929922748192d6404401830160480203440a2609034260d002d0c0082e002c09000f0002034402162010b049111306809830409034040192001a0800c42010b4003408042c40094a2d08c84c400c830400948006800406b80108800c410105080a22001a040a26101440040685e8125e8210320c01a0900903004828400621008584051004828024140120600d0492550992264a013210060c202880080d791206ca90205812e84080120a140a90c031210d11700241201c165481aaa08ec15068b423a8341d2260a817000b025000d0b3a00e61506ca82345c11f0340185808200c8402168207408082809051040e80080d472184ce8051e82130b01185048102c0081228006810289840510081220080d0bd024bd04206418034120120600484802428d498099d02242605c00c000141000508010600040c),
  (0x68c52a2b44670c96301a0a1808080808080ff, 0x1311105016009030402168006800a0889640e110642151210a81a6c2113418802a0c0160900903001424080343e5007546033a301e4102080a210018808144dc0a0ba501654607c8300e4140700301106808830200141000508010600040c),
  (0x68c52a2b44670d15301a0a1808080808080ff, 0x241401206009030028240140a6e0c0770283c8300e4140700301106808830200141000508010600040c),
  (0x68c52a2b44a68c96301a0a1808080808080ff, 0x28302),
  (0x68c52a2b44a70d13301a0a1808080808080ff, 0x28302),
  (0x68c52a2b45268b15301a0a1808080808080ff, 0x21222088b0044520d340629b02e4102320818210b040216101440120503129004814401c21a481c210b0402160260c0090900d05006818101440120510070880306088a4670505cc80a800c4040891a484c222c008112800686e0c0770283c8300e4140700302106810830200141000508010600040c),
  (0x68c52a2b45270b13301a0a1808080808080ff, 0x2322209224400340102a010068024140090a3242c2064180341200d0180903002424080340204480204c6d2035ba009dd00752602b9301e4102080a2100189b81411ba04b8d01552607c8300e4140700302106810830200141000508010600040c),
  (0x68c52a2b46264b0e301a0a1808080808080ff, 0x1214009090048480141800a0a3cd0046e813ac3011014420031370282b340971a02cf0c0218605c00c000141000508010600040c),
  (0x68c52a2b46268a8e301a0a1808080808080ff, 0x2a302),
  (0x68c52a2b46268b0d301a0a1808080808080ff, 0x1c44e18148012122482a03f00407812401836a0e06ab0231d8118ac0c8040688042c048149088c0401a0020342121280068476105cc80ba83054f012a81c110060c199400cc24012090048486120640062220a9140e08803844018306650033090048240121218481b80108800c410105080a20048500242433a01670184102c0081228fc00a7a08752603b81419c98007e08242605c00c000141000508010600040c),
  (0x68c52a2b4627098e301a0a1808080808080ff, 0x900cc016050007800a1060c08566250702190938451f2018f840f23089918c033a0130f0158740a42a062150a0120a002828048185ba009dd0066a813aa30110144200313702823740971a02ae8c0114605c00c000141000508010600040c),
  (0x68c52a2b46270b0b301a0a1808080808080ff, 0x1a9301),
  (0x68c52a2b46270d07301a0a1808080808080ff, 0x241401206009030028240140a07e08352603b81418f410ae4c0142605c00c000141000508010600040c),
  (0x68c52a2b84a68b15301a0a1808080808080ff, 0x28302),
  (0x68c52a2b84a70b13301a0a1808080808080ff, 0x28302),
  (0x68c52a3314a70c96301a0a1808080808080ff, 0xd19050c03419228040c14c1d0560a83fa0a01505100850616a2488181983a0b128a021a83f00c110060c0850640062664505c2a0a1b3030ca814b1067c0809008e0542a02a0c08c3808a870054282015060c0828210a8a3488c4ac00252801291000a1404a48025204129200240c005090090519a301cc1a0c48c0840911c0380040a4195020ca809c00c000141000508010600040c),
  (0x68c52a3314a70d15301a0a1808080808080ff, 0x19102),
  (0x68c5321b14c70c96301a0a1808080808080ff, 0x1e85008047004a18010890800c4101422a141150a080142800a1240238020245000d0014096e0c0770282e9405d9180448c0940700a030200141000508010600040c),
  (0x68c5321b14c70d15301a0a1808080808080ff, 0x241401206009030028240140a6e80157480bfa001f5200bad004de803ea081f1140ee840770603b814127a04ba901540700a030200141000508010600040c),
  (0x68c5321b15868b15301a0a1808080808080ff, 0x1022a06e04a41a882004c0120504040c0102a9008b01905004851008e0885a0520300202c004814a40285201214058020206400622d9014bf002cf4011bc109bd0049f8024f4097320287e08140700a030200141000508010600040c),
  (0x68c5321b15870b13301a0a1808080808080ff, 0x31302),
  (0x68c5321b24a70c96301a0a1808080808080ff, 0x11a1510908b400d40742274e810c846000a0483281401c14024140050a080130330170380b4785068f0221f1020ac300f840c7422644890c846000a04a001a0f9401d5180e60d0654606a02c0040a420031040508b9404f41807a0a0140700a030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26775000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x68c5321b24a70d15301a0a1808080808080ff, 0x120a009030048180141200a05370603b8141f41807a0a0140700a030200141000508010600040c),
  (0x68c5321b25270b15301a0a1808080808080ff, 0x1a8300),
  (0x68c5321b26270a8e301a0a1808080808080ff, 0x1989400508500e0588c510058142188b8205800405403816231441102a00a85005814024140120632118003816801a8400c4840d11000d03080b1850186620e46288220540150a00b028048282004c6e44076220ab150558a828150a00b02808160800680120a080130414882004c005051e280be82815c082028428829111d8110c40b028520112240e8601d089ce0449201c1b811022448081a232a180154600aa2418405b885822060a034094721862f022b3405333040531806702a1a46080068231b0411224448a062360e721040c0340202a034094a8c0c44d402262280068020b8054e04082e080068781a0034a04414880aa2418405b885823381510305400c480484c1810605085662500298c1008e00340951e0456680a2981720a440691803004c18106050a42013201421418816224501122400d025658111d48183a183809800740a224500224481d0c01a4602010d0604183004c0a1482310c055182006240542800e12020b8362223c10900d2306e0440105c1a031048070400d410099128894c04520ea01e1c680b8024224480620583004c18106050a40224481d0c02a3131980b80909824a0c804c8082340150a08c4301a46048070680c42006250035023b04400d400b029a0310402640411a2006a10031204170311a240d024022a810344400d41009900202af414090522066a066129080189020b8034a04804c8480706c4444208d1000d0dc8808150a00b028048280240c05c42803848089120d230049522011c0082e00300d11224080434058140240c0411a03004c18106050850411a080130900e0d0188400c4a006a155810463608150932a0a0068120f61066054150541b9101c61608284280b0280601a0240c0080a8829112a303aac08781a0044d4022622801a84003401024408160801a8400340090300141800a0a20031100188202065c1802e050140700a030200141000508010600040c),
  (0x68c5321b26270b0d301a0a1808080808080ff, 0xa2e088160488c9106141400a0b0130500b0244648811154081a200282d000d030a0a0120a080130f2405f4140ac94117020841288e216081d02a3d043b0505e026000505b809800141680068434d03885820d10a59282400340020340d10a22448400342001a00101a14985d0032380980014160080d01604b8098001416800680b4c0f186830d3405c082610b240b025842c902c09100261e480be0288a0064104a2082415008e0028150040680b0240d06800a0b3892169b021008e0028150040680b0240d06871242f013000282d000d0592822e0410105c00682480068610b240b024400980080d11d82082430064180341201206009050800c4ce030c023800b0251e8214807002058010245000d06314481604880130081220080d11d82082430064180341201206004848024284006208081b52603293035c1802e050140700a030200141000508010600040c),
  (0x68c5321b44670c96301a0a1808080808080ff, 0x28302),
  (0x68c5321b44670d15301a0a1808080808080ff, 0x28302),
  (0x68c5321b44a68c96301a0a1808080808080ff, 0x44c9002e0805e481ca903e428156a02aa1410855105b8092bc0496d027546020482400a1215e086ad0220810a6ca04a80c11ca80b2a303f41807a0a0140700a030200141000508010600040c),
  (0x68c5321b44a70d13301a0a1808080808080ff, 0x120a009030048180141200a05352603e8300f414055204140700a030200141000508010600040c),
  (0x68c5321b45268b15301a0a1808080808080ff, 0x1a8300),
  (0x68c5321b45270b13301a0a1808080808080ff, 0x1a8300),
  (0x68c5321b46264b0e301a0a1808080808080ff, 0x48500242401212005060028296581179a00d56047a700003c042bc0495d025c680ad3408d6180430c0940700a030200141000508010600040c),
  (0x68c5321b46268a8e301a0a1808080808080ff, 0x408a80240a0080a880130d44a031889f54201402882020640062750300200d1000d00240a1002608291020206400627043000f0254781133a0835d007ca023658113ba0095f004ae812e5405eac00755002ab020a038050181068500342401a10200141000508010600040c),
  (0x68c5321b46268b0d301a0a1808080808080ff, 0x401a2001a00481401214100263a81804120a178038ac41c8251020206a09280401a009028024282090c660d0540580202064006247e0055c80a5f801b2c089dd004af8029e821d4980d56044ae812e64059498187e08140700a030200141000508010600040c),
  (0x68c5321b4627098e301a0a1808080808080ff, 0x2a302),
  (0x68c5321b46270b0b301a0a1808080808080ff, 0x1a1300),
  (0x68c5321b46270d07301a0a1808080808080ff, 0x48280240c012060050480281455a02d7a005e6802d74010fc106a4c063d0425740971a02d5204140700a030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26370000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x68c5321b84a68b15301a0a1808080808080ff, 0x181a2004c0040a883414804c833e002a14108351008148500a22003100303440098008151068290099067c0054282106a2010290a014440062042180210a0e7401f21409bd00409048024242bc109ad02540608e6405f41807a0a0140700a030200141000508010600040c),
  (0x68c5321b84a70b13301a0a1808080808080ff, 0x154810),
  (0x68c5322b14c68c96301a0a1808080808080ff, 0x580e03c150205c048958002141b39083603801030302112000781848c040183080a2309180003c0103030808295080dc80c004224200312001a002812ce0a0bb500770603b2301dc0a0ba50259a8091230200141000508010600040c),
  (0x68c5322b14c70d13301a0a1808080808080ff, 0x48280240c0120600504802814d8980ee0505726009130200141000508010600040c),
  (0x68c5322b15868b13301a0a1808080808080ff, 0xca2a6011c148050800685a044081150111060320a0683a4d02141306808a85200d1081150111060320a610192011c003406008135521859c808a3504503820625202b0c008868088830190522d0c3003120320a0204681d0c015860804700818180680c01026ce420a0031100688800c4001e0020160c0035480c0a404802046b908209e0610408d00d02900188010264bc10a448900d0519c0c1340850140584615148050800685a044081151548616720228d41350a08a07040c4a4056180110d0800c44898201a0a00c828048140241201a0a01023500312cf020a5e0853c0c29706101a050405802024410160204546c0e05226086810a0c485670307285819c051a402871830006815400c824064400c48202c14805030109710a472c0c20340a02c09000f03081c100312080b001608b99021c84100341401905009029480184f03082046806814800c40081325e0852264091224a400c0120900484802428ce0a0bb900770603b1301dc0a0880829d48129130200141000508010600040c),
  (0x68c5322b24670c96301a0a1808080808080ff, 0x1982200c055008e00c0b00050a0055401a016100e4642140c0425400c8c410a20132005540a860423508080720028506b2030ac30402380052c018160a24601122800c034674080d00b200312c07001a112330440180aa011c0014280155006805840390881c04414255a045001881940602a0a0070500a830800c40ca030605800a8300541400e0a0050a00284943a11159818561808d421000d0f0540853140210a8085480c0910ac42c2b0c1008e00c0b0512300cc030448a00300d068058200c817920b01c00684483402c881c022450220a12ad02202aa00ac30040192001a1e0a8102a0c016090090300142402414220c10090500481810105642302001a002812d5180ca8c0d106808830200141000508010600040c),
  (0x68c5322b24670d15301a0a1808080808080ff, 0x120a009030048180141200a051106808830200141000508010600040c),
  (0x68c5322b24a68c96301a0a1808080808080ff, 0x28302),
  (0x68c5322b24a70d13301a0a1808080808080ff, 0x28302),
  (0x68c5322b26264b0e301a0a1808080808080ff, 0x242801212009090028300141433a046b0c05c68130c30200141000508010600040c),
  (0x68c5322b26268a8e301a0a1808080808080ff, 0x2a302),
  (0x68c5322b26268b0d301a0a1808080808080ff, 0x71085700628e20a9ca0121860a040c0c05c120a43000505803055400c8400621022a328048618281030301704a801901486000a0b2003108115008160040915168440d050064140240a0090a2801900101a71034e50050240d0068280320a012050048500101a4a04a24038200720148600903401a0a00c828800c40240a0090a002035400c8dc0a0d80b00102c1000d0801c81022a38842b8031471054e50090c30502060602e090521800282c0182a204543881a728029602c00a4300481a2001a09409448070400e40290c01206880068500321001881c8220a428060099201480182aa0064400d4100188408a880068020488102c145a113090801a0a00c8280481401214184063526036130090981184a00c24106120200141000508010600040c),
  (0x68c5322b26270b0b301a0a1808080808080ff, 0x1a9301),
  (0x68c5322b44668c96301a0a1808080808080ff, 0x35700005025000d002a0a0170828d422ad20515981aa1810228901294839c0495e024e6813aa3019d180ee0504af04204814ab408a20c1040414f14094ea02ca8c0d106808830200141000508010600040c),
  (0x68c5322b44670d13301a0a1808080808080ff, 0x48280240c00a0513680ab95005c980552041106808830200141000508010600040c),
  (0x68c5322b45268b13301a0a1808080808080ff, 0x682a2003101b0a005812198d001905081150800c4080340090a004849dc8016ba00f7010738282b7401d4980c00342d0421083105c980ee0504090295c811101053c90252e80aa9303b41805a0a02106810830200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25335000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x68c5322b4626898e301a0a1808080808080ff, 0x1500e00341101a04800781d40c030a05400c4b380c300312040b0020489e2902544e0001e00401a1209c16031080189180a40c0424081608006835d00738282b7401d5180ee050440414f14090240a0050512e80bd5800eaa00556041746008a30200141000508010600040c),
  (0x68c5322b46268b0b301a0a1808080808080ff, 0x1a9301),
  (0x68c5322b84a68b13301a0a1808080808080ff, 0x28302),
  (0x68c5323314a68c96301a0a1808080808080ff, 0x28500142409490221c0910c0ca0444f0060187020c3110a840610244200c1810290800c4c246040034005025e428176a00e68c0730682e9409f4140448c08ca8106540400141000508010600040c),
  (0x68c5323314a70d13301a0a1808080808080ff, 0x9050048180240c00a0900502999301cc1a0fa0a01226046640800141000508010600040c),
  (0x68c5324b14c68b15301a0a1808080808080ff, 0x1a883980a2368601ce0800c8a25003211019008506e406002142a80190800c48bc10d0032100188408a8008150281a010a0c064140240a0090a0048499e0054f202f780073c0839a141e720050aa240680c012a810550180a200c828048144018322032010a0c408a80240a0090a004848800c4a006400d02a4062002428012120405833c0820340a4006202111010890cf40127a04b39012407012030200141000508010600040c),
  (0x68c5324b14c70b13301a0a1808080808080ff, 0x485002424042836683042220c60416900a8400341224c01306865a02b21053901800a0680888302141809050024284107402142810a0c0850601214009093340c3920e1008132003100485002424080b06685050018803406080b00090a3241c20102627a02fc0a07342828f4051e8818d4c0c8c91008506cd0608444180680c800c404222021122001a020212d8980244c0a407012030200141000508010600040c),
  (0x68c5324b24670b15301a0a1808080808080ff, 0x1a8300),
  (0x68c5324b24a68b15301a0a1808080808080ff, 0x1908c040183082a80290a00912200c0d012090048480102a480700e444c8d110464880320c013061682480482401212004aa2e9023b8111dc180ee05073028a800c4d018218006ad0031b8301900a8660d04c0510202129a8888d4455964124b6099a4884d045168228602889018801a0a00c8280481401214100262cb10204814b2c08a790173028a1b404400620204281029168300b414006d022407012030200141000508010600040c),
  (0x68c5324b24a70b13301a0a1808080808080ff, 0x2001a06481265224ee05046f042b150558c82244c10c05101350448070249210360c012068c8460192049201c0202122024a70130100990034060fc100120a004850900e00081327d00752602a9303b418004441810290800c4b414006d012407012030200141000508010600040c),
  (0x68c5324b44668b15301a0a1808080808080ff, 0x1a8300),
  (0x68c5324b44670b13301a0a1808080808080ff, 0x1a8300),
  (0x68c5324b44a68b13301a0a1808080808080ff, 0xa8444012050200d11a84980470180068248901816001a0301209004848100680081350032100188202125288a180a200d050064140240a0090a080130d7401f2140a7d007526020810a6d204a5d0155260768300b414006d022407012030200141000508010600040c),
  (0x68c5324b4625898e301a0a1808080808080ff, 0x2214011090088480141800a0a35d0052e80ad5408d5180228c0a407012030200141000508010600040c),
  (0x68c5324b46268b07301a0a1808080808080ff, 0xd7401),
  (0x68c5325314a68b15301a0a1808080808080ff, 0x19102),
  (0x68c5325314a70b13301a0a1808080808080ff, 0x5a20e180680888301a090380b060414a0064680c10300d01110640062670504cd041649110e98199a2008c91164911f41801102a146a0a04828012141810500204da0084a006419a082001a00482801214040488202c199301cc1a0a44c0b4070066c0033408020520cc811a00c000141000508010600040c),
  (0x68c5462b24c70c8e301a0a1808080808080ff, 0x2a042833808a050ac8460240382006a1000d0c84602a0521201c020606801a84003401089008444a9d00c8e846e4603e038183d08f48c028560042a80215080150a0804442020a0141155a08409030014188bc08d08c083a8101d40400141000508010600040c),
  (0x68c5462b24c70d0d301a0a1808080808080ff, 0x48280240c0120600504802814abc00f84c07c070240222ab410d1e046426041e40400141000508010600040c),
  (0x68c5462b25864b0e301a0a1808080808080ff, 0x2428012120050623b022ab409a218106f000368101b40400141000508010600040c),
  (0x68c5462b25868a8e301a0a1808080808080ff, 0x62202),
  (0x68c5462b25868b0d301a0a1808080808080ff, 0x402a0201114a4c02426041ec00024120090903d0401e40400141000508010600040c),
  (0x68c5462b25870b0b301a0a1808080808080ff, 0x1e1301),
  (0x68c5462b44c68c8e301a0a1808080808080ff, 0xa8481006810105018058052a1000d0042242003110060d848c0ce0a0e741017a803f8101dc880f88c07c0703b81412011100a08aad0420481400a0a45e045728139d400b9180508c083a8101d40400141000508010600040c),
  (0x68c5462b44c70d0b301a0a1808080808080ff, 0x1e1301),
  (0x68c5462b45464b0e301a0a1808080808080ff, 0x2428012120050523b022b3409ba180510c0b106801bc001014406d02036809880c000141000508010600040c),
  (0x68c5462b45468a8e301a0a1808080808080ff, 0x62202),
  (0x68c5462b45468b0d301a0a1808080808080ff, 0x2020a1014408082804848100688fc0097e005ad043e1301f01c095e084090291d811b8980484c0b106801ec002015007a0803c809880c000141000508010600040c),
  (0x68c5462b45470b0b301a0a1808080808080ff, 0x1e1301)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26550000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x68c5462b4586898e301a0a1808080808080ff, 0x101311a283381807010a21103062121001899c141ce8202dd0053e803f8101dc880f88c07c0703b8141101052e502409028014144ba02e760033a800f2300611810770003b0201d40800141000508010600040c),
  (0x68c5462b45868b0b301a0a1808080808080ff, 0x1e1301),
  (0x68c5462b84c64b0e301a0a1808080808080ff, 0x210c01085002411552082a90214430200141000508010600040c),
  (0x68c5462b84c68a8e301a0a1808080808080ff, 0x62202),
  (0x68c5462b84c68b0d301a0a1808080808080ff, 0x18680840c0c803444018301b0400d810202884006201b010210c1000d000a0b100a8040510800c4084300120500485002424401a220031040414084440422455e005ad043e1301f01c095e086ab0232130200141000508010600040c),
  (0x68c5462b84c70b0b301a0a1808080808080ff, 0x1e1301),
  (0x68c5463314c70c8e301a0a1808080808080ff, 0xa8404),
  (0x68c5463314c70d0d301a0a1808080808080ff, 0xa8404),
  (0x68c5463315864b0e301a0a1808080808080ff, 0x50302),
  (0x68c5463315868a8e301a0a1808080808080ff, 0x50302),
  (0x68c5463315868b0d301a0a1808080808080ff, 0x50302),
  (0x68c546331587098e301a0a1808080808080ff, 0x50302),
  (0x68c5463315870b0b301a0a1808080808080ff, 0x50302),
  (0x68c5463315870d07301a0a1808080808080ff, 0x50302),
  (0x68c5463324a70c8e301a0a1808080808080ff, 0x422128006820031040909e8281ec0a0d0ac00804440810a0141155a08409030014188bc088f50257280b4230200141000508010600040c),
  (0x68c5463324a70d0d301a0a1808080808080ff, 0x9360540b8002c0904a183c45032f01193c08cb4847c0702003c0048897a0a06001a1d81412011155a0868f0230930200141000508010600040c),
  (0x68c5463344670c8e301a0a1808080808080ff, 0x422128006808122100188058148006808122100188100680241401206333082b9441cc8a0d5e00772803e830154302220c12b4603e8281ec0a08050522f022b94050a4301008880504556820e5180508c09106808830200141000508010600040c),
  (0x68c5463344670d0d301a0a1808080808080ff, 0x157801),
  (0x68c5463344a68c8e301a0a1808080808080ff, 0x10884a001a00814840062081213e8103e42815ea00fa0c0794603e8281ec0a090088805045568210240a0050522f022b9409daa002d5012b46014230200141000508010600040c),
  (0x68c5463344a70d0b301a0a1808080808080ff, 0x1c9301),
  (0x68c5463345264b0e301a0a1808080808080ff, 0x4c302),
  (0x68c5463345268a8e301a0a1808080808080ff, 0x4e21380068081223c850212148ce820e64504bf002b74010d48401509024251dc10184188760c07b02825e8210240a0050523b02237409daa002d5012106810830200141000508010600040c),
  (0x68c5463345268b0d301a0a1808080808080ff, 0x15d801),
  (0x68c546334527098e301a0a1808080808080ff, 0x271098551200b0280481808034049580805410829080068580a64200d01256020150420a4040c0ca0444211034003404091020484cc8a097e0056e803083106d180f60504bd042014148ec08cd50206e812b3405e5180308c0a106810830200141000508010600040c),
  (0x68c5463345270b0b301a0a1808080808080ff, 0x189300),
  (0x68c5463345270d07301a0a1808080808080ff, 0x15e801),
  (0x68c546334626870d301a0a1808080808080ff, 0x48302),
  (0x68c546334627070b301a0a1808080808080ff, 0x48302),
  (0x68c5463384a64b0e301a0a1808080808080ff, 0x210c01085002411552082a90214430200141000508010600040c),
  (0x68c5463384a68a8e301a0a1808080808080ff, 0x4a302),
  (0x68c5463384a68b0d301a0a1808080808080ff, 0x40a4020428090280242850064200c1840c0c024288490c02416040910081480080d55e005ad043c9301f01c0800f0012225e828120150400340210a1d81412bc10d56046b26010930200141000508010600040c),
  (0x68c5463384a70b0b301a0a1808080808080ff, 0x1c9301),
  (0x68c546631585898e301a0a1808080808080ff, 0x50302),
  (0x68c5466315868b07301a0a1808080808080ff, 0x50302),
  (0x68c5466324a64b0e301a0a1808080808080ff, 0x24280121200909002830014145da008bd027986035c301040a4200313d0503d814155a04a6d016d86014430200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x68c5466324a68a8e301a0a1808080808080ff, 0x4a302),
  (0x68c5466324a68b0d301a0a1808080808080ff, 0x1e82819490808484880541000d0ec0a0d96046526010930200141000508010600040c),
  (0x68c5466324a70b0b301a0a1808080808080ff, 0x1c9301),
  (0x68c5466344664b0e301a0a1808080808080ff, 0x48500242400a0a4d60476700003c041bc048dd0253680ab3408e6180510c09106808830200141000508010600040c),
  (0x68c5466344668a8e301a0a1808080808080ff, 0x402a020111235814242909d441a058806948024251991412f410d96044bc8421f4201fa00f7040510609d8301ec0a09da0846e81233c090240a0050513a80bb5800daa004d6041106808830200141000508010600040c),
  (0x68c5466344668b0d301a0a1808080808080ff, 0x77801),
  (0x68c546634467098e301a0a1808080808080ff, 0x4a302),
  (0x68c5466344670b0b301a0a1808080808080ff, 0x189300),
  (0x68c5466344670d07301a0a1808080808080ff, 0x176801),
  (0x68c5466344a6898e301a0a1808080808080ff, 0x5d22051e80b8a305f4140cc222100688800c4ec0a0b08c1010214b94090240a0050512e80bb5800daa004d6041b4600c230200141000508010600040c),
  (0x68c5466344a68b0b301a0a1808080808080ff, 0x1c9301),
  (0x68c546634525898e301a0a1808080808080ff, 0x88500442400a0a4e60452e80ab5408e5180308c0a106810830200141000508010600040c),
  (0x68c5466345268b07301a0a1808080808080ff, 0xb7401),
  (0x68c546634625870b301a0a1808080808080ff, 0x48302),
  (0x68c5466346268707301a0a1808080808080ff, 0x48302),
  (0x68c5521b44670c8e301a0a1808080808080ff, 0x28302),
  (0x68c5521b44670d0d301a0a1808080808080ff, 0x28302),
  (0x68c5521b44a68c8e301a0a1808080808080ff, 0x157801),
  (0x68c5521b44a70d0b301a0a1808080808080ff, 0x1a1300),
  (0x68c5521b45264b0e301a0a1808080808080ff, 0x1a8300),
  (0x68c5521b45268a8e301a0a1808080808080ff, 0x1a8300),
  (0x68c5521b45268b0d301a0a1808080808080ff, 0x1a8300),
  (0x68c5521b45270b0b301a0a1808080808080ff, 0x29302),
  (0x68c5521b4626870d301a0a1808080808080ff, 0x157801),
  (0x68c5521b4627070b301a0a1808080808080ff, 0x1a1300),
  (0x68c5522b4626870b301a0a1808080808080ff, 0x1a9301)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst, b5.map Prod.fst, b6.map Prod.fst, b7.map Prod.fst, b8.map Prod.fst, b9.map Prod.fst]

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp hp
  rcases List.mem_cons.mp hl with rfl | hl; exact ok0 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok1 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok2 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok3 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok4 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok5 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok6 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok7 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok8 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok9 p hpl
  exact nomatch hl

set_option maxRecDepth 65536 in
private def certTree : SetTree := buildTreeAux 20 allReps

set_option maxRecDepth 65536 in
private theorem certTree_all : certTree.All Impossible :=
  buildTreeAux_all 20 allReps allReps_impossible

private def checkTuple (pA pD pY pZ : List Nat) : Bool :=
  certTree.mem (canonPack (pA ++ pD ++ pY ++ pZ)).2

private def isIsoEdgeMask (m : Nat) : Bool := (m &&& 6 == 6) || (m &&& 24 == 24)

private def checkYStep (kZ : Nat) (pA pD : List Nat) (r0 r1 r2 r3 r4 : Nat) (pY : List Nat) : Bool :=
  let y0 := countBit pY 0
  let y1 := countBit pY 1
  let y2 := countBit pY 2
  let y3 := countBit pY 3
  let y4 := countBit pY 4
  if !(y0 ≤ r0 && y1 ≤ r1 && y2 ≤ r2 && y3 ≤ r3 && y4 ≤ r4) then true
  else
    (genSubsets poolZ kZ (r0 - y0) (r1 - y1) (r2 - y2) (r3 - y3) (r4 - y4)).all fun pZ =>
      checkTuple pA pD pY pZ

private def checkK (kA : Nat) : Bool :=
  let kD := kA + 1
  let kY := 4 - kA
  let kZ := 4 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97) && !((pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112))) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !(decide (countBit pD 0 = 1)) then true
        else
        let a0 := countBit pA 0 + countBit pD 0
        let a1 := countBit pA 1 + countBit pD 1
        let a2 := countBit pA 2 + countBit pD 2
        let a3 := countBit pA 3 + countBit pD 3
        let a4 := countBit pA 4 + countBit pD 4
        if !(a0 ≤ 3 && a1 ≤ 4 && a2 ≤ 4 && a3 ≤ 4 && a4 ≤ 4) then true
        else
          let r0 := 3 - a0
          let r1 := 4 - a1
          let r2 := 4 - a2
          let r3 := 4 - a3
          let r4 := 4 - a4
          (chooseList poolY kY).all fun pY => checkYStep kZ pA pD r0 r1 r2 r3 r4 pY

private def checkKMod (kA n rem : Nat) : Bool :=
  let kD := kA + 1
  let kY := 4 - kA
  let kZ := 4 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97) && !((pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112))) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !(decide (countBit pD 0 = 1)) then true
        else
        let a0 := countBit pA 0 + countBit pD 0
        let a1 := countBit pA 1 + countBit pD 1
        let a2 := countBit pA 2 + countBit pD 2
        let a3 := countBit pA 3 + countBit pD 3
        let a4 := countBit pA 4 + countBit pD 4
        if !(a0 ≤ 3 && a1 ≤ 4 && a2 ≤ 4 && a3 ≤ 4 && a4 ≤ 4) then true
        else
          let r0 := 3 - a0
          let r1 := 4 - a1
          let r2 := 4 - a2
          let r3 := 4 - a3
          let r4 := 4 - a4
          (chooseList poolY kY).zipIdx.all fun x =>
            if x.2 % n == rem then checkYStep kZ pA pD r0 r1 r2 r3 r4 x.1 else true

private theorem all_of_mod {α : Type} (l : List α) (f : α → Bool) (n : Nat) (hn : 0 < n)
    (h : ∀ r < n, (l.zipIdx.all fun x => if x.2 % n == r then f x.1 else true) = true) :
    l.all f = true := by
  rw [List.all_eq_true]
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hmem : (l[i], i) ∈ l.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  have h1 := List.all_eq_true.mp (h (i % n) (Nat.mod_lt i hn)) (l[i], i) hmem
  simpa using h1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_0 : checkKMod 2 6 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_1 : checkKMod 2 6 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_2 : checkKMod 2 6 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_3 : checkKMod 2 6 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_4 : checkKMod 2 6 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_5 : checkKMod 2 6 5 = true := by decide +kernel

private theorem checkK_2 : checkK 2 = true := by
  unfold checkK
  dsimp only
  rw [List.all_eq_true]
  intro pA hpA
  split_ifs with hfA
  · rfl
  · rw [List.all_eq_true]
    intro pD hpD
    split_ifs with hfD hle
    · rfl
    · rfl
    · refine all_of_mod _ _ 6 (by omega) fun r hr => ?_
      have hk : checkKMod 2 6 r = true := by
        interval_cases r
        · exact checkK_2_0
        · exact checkK_2_1
        · exact checkK_2_2
        · exact checkK_2_3
        · exact checkK_2_4
        · exact checkK_2_5
      unfold checkKMod at hk
      dsimp only at hk
      have h1 := List.all_eq_true.mp hk pA hpA
      simp only [hfA] at h1
      have h2 := List.all_eq_true.mp h1 pD hpD
      simp only [hfD, hle] at h2
      exact h2

set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && !((pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112))) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (hfD : (decide (countBit pD 0 = 1)) = true)
    (hY : pY.Sublist poolY) (hlY : pY.length = 4 - kA)
    (hZ : pZ.Sublist poolZ) (hlZ : pZ.length = 4 - kA)
    (hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 3)
    (hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 4)
    (hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 4)
    (hd3 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = 4)
    (hd4 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = 4) :
    Impossible (canonPack (pA ++ pD ++ pY ++ pZ)).2 := by
  unfold checkK at hok
  dsimp only at hok
  have h1 := List.all_eq_true.mp hok pA (mem_chooseList hA hlA)
  simp only [hfA, Bool.not_true, Bool.false_eq_true, ite_false] at h1
  have h2 := List.all_eq_true.mp h1 pD (mem_chooseList hD hlD)
  simp only [hfD, Bool.not_true, Bool.false_eq_true, ite_false] at h2
  have hle1 : (countBit pA 0 + countBit pD 0 ≤ 3 &&
               countBit pA 1 + countBit pD 1 ≤ 4 &&
               countBit pA 2 + countBit pD 2 ≤ 4 &&
               countBit pA 3 + countBit pD 3 ≤ 4 &&
               countBit pA 4 + countBit pD 4 ≤ 4) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle1, Bool.not_true, Bool.false_eq_true, ite_false] at h2
  have h3 := List.all_eq_true.mp h2 pY (mem_chooseList hY hlY)
  unfold checkYStep at h3
  dsimp only at h3
  have hle2 : (countBit pY 0 ≤ 3 - (countBit pA 0 + countBit pD 0) &&
               countBit pY 1 ≤ 4 - (countBit pA 1 + countBit pD 1) &&
               countBit pY 2 ≤ 4 - (countBit pA 2 + countBit pD 2) &&
               countBit pY 3 ≤ 4 - (countBit pA 3 + countBit pD 3) &&
               countBit pY 4 ≤ 4 - (countBit pA 4 + countBit pD 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle2, Bool.not_true, Bool.false_eq_true, ite_false] at h3
  have hz_mem : pZ ∈ genSubsets poolZ (4 - kA)
      (3 - (countBit pA 0 + countBit pD 0) - countBit pY 0)
      (4 - (countBit pA 1 + countBit pD 1) - countBit pY 1)
      (4 - (countBit pA 2 + countBit pD 2) - countBit pY 2)
      (4 - (countBit pA 3 + countBit pD 3) - countBit pY 3)
      (4 - (countBit pA 4 + countBit pD 4) - countBit pY 4) :=
    mem_genSubsets hZ hlZ (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 := List.all_eq_true.mp h3 pZ hz_mem
  unfold checkTuple at h4
  exact SetTree.mem_all certTree_all h4

private lemma base12_in_target (k : Nat) (hk : k < 16) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base12, ofMask m ∈
      (insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 5}, {0, 6}, {1, 2}, {3, 4}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))) := by decide +kernel
  have hp_inv : ∀ j : Fin 16, ∀ x ∈ pMasks,
      permMaskFast (symInvFun j.val) x ∈ pMasks ∧
      permMaskFast (symFun j.val) (permMaskFast (symInvFun j.val) x) = x := by decide +kernel
  have hsing : ∀ x ∈ ([1, 2, 4, 8, 16, 32, 64] : List Nat), ∃ a : Fin 7, ofMask x = {a} := by decide +kernel
  have huniv : ofMask 127 = (univ : Finset (Fin 7)) := by decide +kernel
  intro m hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_cons.mp h1 with rfl | h1'
    · refine mem_image.mpr ⟨univ, mem_insert_self _ _, ?_⟩
      ext x; simp [huniv]
    · obtain ⟨a, ha⟩ := hsing m h1'
      refine mem_image.mpr ⟨{(symPerm k).symm a}, ?_, ?_⟩
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(symPerm k).symm a, mem_univ _, rfl⟩)))
      · rw [ha]; simp
  · have hpi := hp_inv ⟨k, hk⟩ m h2
    refine mem_image.mpr ⟨ofMask (permMaskFast (symInvFun k) m), ?_, ?_⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (hp_mem _ hpi.1)))
    · rw [← ofMask_permMask, ← permMaskFast_eq k hk, hpi.2]

private lemma base12_card_ne_three : ∀ m ∈ base12, (ofMask m).card ≠ 3 := by decide +kernel
private lemma base12_nodup : base12.Nodup := by decide +kernel
private lemma base12_lt : ∀ m ∈ base12, m < 128 := by decide +kernel
private lemma pools_card_three : ∀ m ∈ poolA ++ poolD ++ poolY ++ poolZ, (ofMask m).card = 3 ∧ m < 128 := by decide +kernel
private lemma pools_nodup : (poolA ++ poolD ++ poolY ++ poolZ).Nodup := by decide +kernel

private theorem solve_case
    {A D Y Z : Finset (Finset (Fin 7))}
    (hA : A ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7)))
    (hD : D ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3)
    (hY : Y ⊆ (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 5 p)
    (hZ : Z ⊆ (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 6 p)
    (hAD : D.card = A.card + 1)
    (hYcard : Y.card = 4 - A.card)
    (hZcard : Z.card = 4 - A.card)
    (hTcard : (A ∪ D ∪ Y ∪ Z).card = 9)
    (hdeg : ∀ a : Fin 7, (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => a ∈ p)).card +
      ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card = 5)
    (hsubP : ∀ t ∈ A ∪ D ∪ Y ∪ Z, (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 5}, {0, 6}, {1, 2}, {3, 4}} ∪ (A ∪ D ∪ Y ∪ Z)), ∃ i, L i = r))
    (hkA : checkK A.card = true)
    (hfilt : (!((filterPool poolA A).elem 97) && !(((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112))) = true)
    (hfiltD : (decide (countBit (filterPool poolD D) 0 = 1)) = true) : False := by
  have hA_pool : A ⊆ (poolA.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7))) = (poolA.map ofMask).toFinset := by decide +kernel
    rwa [← hEq]
  have hY_pool : Y ⊆ (poolY.map ofMask).toFinset := by
    have hEq : ((({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 5 p) = (poolY.map ofMask).toFinset := by decide +kernel
    rwa [← hEq]
  have hZ_pool : Z ⊆ (poolZ.map ofMask).toFinset := by
    have hEq : ((({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 6 p) = (poolZ.map ofMask).toFinset := by decide +kernel
    rwa [← hEq]
  have hD_pool : D ⊆ (poolD.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3).filter
        (fun t => (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) =
        (poolD.map ofMask).toFinset := by decide +kernel
    rw [← hEq]
    intro t ht
    refine mem_filter.mpr ⟨hD ht, hsubP t ?_⟩
    simp [ht]
  let pA := filterPool poolA A
  let pD := filterPool poolD D
  let pY := filterPool poolY Y
  let pZ := filterPool poolZ Z
  have hndA : poolA.Nodup := by decide +kernel
  have hndD : poolD.Nodup := by decide +kernel
  have hndY : poolY.Nodup := by decide +kernel
  have hndZ : poolZ.Nodup := by decide +kernel
  have hltA : ∀ m ∈ poolA, m < 128 := by decide +kernel
  have hltD : ∀ m ∈ poolD, m < 128 := by decide +kernel
  have hltY : ∀ m ∈ poolY, m < 128 := by decide +kernel
  have hltZ : ∀ m ∈ poolZ, m < 128 := by decide +kernel
  have hlA : pA.length = A.card := filterPool_length hndA hltA hA_pool
  have hlD : pD.length = D.card := filterPool_length hndD hltD hD_pool
  have hlY : pY.length = Y.card := filterPool_length hndY hltY hY_pool
  have hlZ : pZ.length = Z.card := filterPool_length hndZ hltZ hZ_pool
  have hdisj_AD : Disjoint A D := Finset.disjoint_left.mpr fun t htA htD => by
    have h5A : ∀ s ∈ (poolA.map ofMask).toFinset, (5 : Fin 7) ∈ s := by decide +kernel
    have h5D : ∀ s ∈ (poolD.map ofMask).toFinset, (5 : Fin 7) ∉ s := by decide +kernel
    exact h5D t (hD_pool htD) (h5A t (hA_pool htA))
  have hdisj_AY : Disjoint A Y := Finset.disjoint_left.mpr fun t htA htY => by
    have h6A : ∀ s ∈ (poolA.map ofMask).toFinset, (6 : Fin 7) ∈ s := by decide +kernel
    have h6Y : ∀ s ∈ (poolY.map ofMask).toFinset, (6 : Fin 7) ∉ s := by decide +kernel
    exact h6Y t (hY_pool htY) (h6A t (hA_pool htA))
  have hdisj_AZ : Disjoint A Z := Finset.disjoint_left.mpr fun t htA htZ => by
    have h5A : ∀ s ∈ (poolA.map ofMask).toFinset, (5 : Fin 7) ∈ s := by decide +kernel
    have h5Z : ∀ s ∈ (poolZ.map ofMask).toFinset, (5 : Fin 7) ∉ s := by decide +kernel
    exact h5Z t (hZ_pool htZ) (h5A t (hA_pool htA))
  have hdisj_DY : Disjoint D Y := Finset.disjoint_left.mpr fun t htD htY => by
    have h5D : ∀ s ∈ (poolD.map ofMask).toFinset, (5 : Fin 7) ∉ s := by decide +kernel
    have h5Y : ∀ s ∈ (poolY.map ofMask).toFinset, (5 : Fin 7) ∈ s := by decide +kernel
    exact h5D t (hD_pool htD) (h5Y t (hY_pool htY))
  have hdisj_DZ : Disjoint D Z := Finset.disjoint_left.mpr fun t htD htZ => by
    have h6D : ∀ s ∈ (poolD.map ofMask).toFinset, (6 : Fin 7) ∉ s := by decide +kernel
    have h6Z : ∀ s ∈ (poolZ.map ofMask).toFinset, (6 : Fin 7) ∈ s := by decide +kernel
    exact h6D t (hD_pool htD) (h6Z t (hZ_pool htZ))
  have hdisj_YZ : Disjoint Y Z := Finset.disjoint_left.mpr fun t htY htZ => by
    have h5Y : ∀ s ∈ (poolY.map ofMask).toFinset, (5 : Fin 7) ∈ s := by decide +kernel
    have h5Z : ∀ s ∈ (poolZ.map ofMask).toFinset, (5 : Fin 7) ∉ s := by decide +kernel
    exact h5Z t (hZ_pool htZ) (h5Y t (hY_pool htY))
  have hdeg_split (a : Fin 7) :
      countBit pA a.val + countBit pD a.val + countBit pY a.val + countBit pZ a.val =
        ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card := by
    rw [filterPool_countBit hndA hltA hA_pool a, filterPool_countBit hndD hltD hD_pool a,
        filterPool_countBit hndY hltY hY_pool a, filterPool_countBit hndZ hltZ hZ_pool a]
    have h1 : Disjoint (A ∪ D) Y := Finset.disjoint_union_left.mpr ⟨hdisj_AY, hdisj_DY⟩
    have h2 : Disjoint (A ∪ D ∪ Y) Z := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_AZ, hdisj_DZ⟩, hdisj_YZ⟩
    rw [filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h2),
        filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h1),
        filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_AD)]
  have hPdeg0 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg1 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg2 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg3 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg4 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 3 := by
    have h1 := hdeg 0; rw [hPdeg0] at h1
    have h2 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0
    omega
  have hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 4 := by
    have h1 := hdeg 1; rw [hPdeg1] at h1
    have h2 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (1 : Fin 7) ∈ t)).card := hdeg_split 1
    omega
  have hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 4 := by
    have h1 := hdeg 2; rw [hPdeg2] at h1
    have h2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (2 : Fin 7) ∈ t)).card := hdeg_split 2
    omega
  have hd3 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = 4 := by
    have h1 := hdeg 3; rw [hPdeg3] at h1
    have h2 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (3 : Fin 7) ∈ t)).card := hdeg_split 3
    omega
  have hd4 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = 4 := by
    have h1 := hdeg 4; rw [hPdeg4] at h1
    have h2 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (4 : Fin 7) ∈ t)).card := hdeg_split 4
    omega
  have hlD' : pD.length = A.card + 1 := by omega
  have hlY' : pY.length = 4 - A.card := by omega
  have hlZ' : pZ.length = 4 - A.card := by omega
  have himp := checkK_sound hkA (filterPool_sublist poolA A) hlA hfilt
    (filterPool_sublist poolD D) hlD' hfiltD (filterPool_sublist poolY Y) hlY'
    (filterPool_sublist poolZ Z) hlZ' hd0 hd1 hd2 hd3 hd4
  obtain ⟨k, hk, _, hpack⟩ := canonPack_spec (pA ++ pD ++ pY ++ pZ)
  rw [hpack] at himp
  let ts := pA ++ pD ++ pY ++ pZ
  have hts_sub : ts.Sublist (poolA ++ poolD ++ poolY ++ poolZ) :=
    ((filterPool_sublist poolA A).append (filterPool_sublist poolD D)).append
      (filterPool_sublist poolY Y) |>.append (filterPool_sublist poolZ Z)
  have hts_nd : ts.Nodup := pools_nodup.sublist hts_sub
  have hts_len : ts.length = 9 := by
    have hTsum : (A ∪ D ∪ Y ∪ Z).card = A.card + D.card + Y.card + Z.card := by
      have h1 : Disjoint (A ∪ D) Y := Finset.disjoint_union_left.mpr ⟨hdisj_AY, hdisj_DY⟩
      have h2 : Disjoint (A ∪ D ∪ Y) Z := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_AZ, hdisj_DZ⟩, hdisj_YZ⟩
      rw [card_union_of_disjoint h2, card_union_of_disjoint h1, card_union_of_disjoint hdisj_AD]
    simp only [ts, List.length_append]
    omega
  let ms := base12 ++ permMasks k ts
  have hms_len : ms.length = 21 := by
    simp only [ms, List.length_append, permMasks, length_sortNat, List.length_map, hts_len]
    have hb12 : base12.length = 12 := by decide
    omega
  have hms_lt : ∀ m ∈ ms, m < 128 := by
    intro m hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact base12_lt m h1
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_sortNat.mp h2)
      rw [permMaskBit_eq k hk x (pools_card_three x (hts_sub.subset hx)).2, permMaskFast_eq k hk x]
      exact permMask_lt (symPerm k) x
  have hts_mem_T : ∀ x ∈ ts, ofMask x ∈ A ∪ D ∪ Y ∪ Z := by
    intro x hx
    simp only [ts, List.mem_append] at hx
    rcases hx with ((h1 | h2) | h3) | h4
    · have : ofMask x ∈ A := by rw [← filterPool_toFinset A hA_pool]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, h1, rfl⟩)
      simp [this]
    · have : ofMask x ∈ D := by rw [← filterPool_toFinset D hD_pool]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, h2, rfl⟩)
      simp [this]
    · have : ofMask x ∈ Y := by rw [← filterPool_toFinset Y hY_pool]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, h3, rfl⟩)
      simp [this]
    · have : ofMask x ∈ Z := by rw [← filterPool_toFinset Z hZ_pool]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, h4, rfl⟩)
      simp [this]
  have hms_nd : ms.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨base12_nodup, nodup_sortNat ?_, ?_⟩
    · apply List.Nodup.map_on _ hts_nd
      intro x hx y hy heq
      rw [permMaskBit_eq k hk x (pools_card_three x (hts_sub.subset hx)).2, permMaskBit_eq k hk y (pools_card_three y (hts_sub.subset hy)).2, permMaskFast_eq k hk x, permMaskFast_eq k hk y] at heq
      have h1 := ofMask_permMask (symPerm k) x
      have h2 := ofMask_permMask (symPerm k) y
      rw [heq] at h1
      have h3 : ofMask x = ofMask y := Finset.map_injective (symPerm k).toEmbedding (h1.symm.trans h2)
      exact ofMask_lt_inj (pools_card_three x (hts_sub.subset hx)).2 (pools_card_three y (hts_sub.subset hy)).2 h3
    · intro a ha b hb heq
      subst heq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_sortNat.mp hb)
      rw [permMaskBit_eq k hk x (pools_card_three x (hts_sub.subset hx)).2, permMaskFast_eq k hk x] at ha
      have hc : (ofMask (permMask (symPerm k) x)).card = 3 := by
        rw [ofMask_permMask, card_map]
        exact (pools_card_three x (hts_sub.subset hx)).1
      exact base12_card_ne_three _ ha hc
  obtain ⟨G, L, tri, apart, hall, hcov⟩ := hex
  apply transport_impossible tri apart hall hcov (symPerm k) (p := pack21 ms)
  · intro i
    rw [rows_pack21 hms_len hms_lt i]
    have hmem_ms := List.getElem_mem (l := ms) (n := i.val) (by omega)
    rcases List.mem_append.mp hmem_ms with h1 | h2
    · exact base12_in_target k hk (A ∪ D ∪ Y ∪ Z) _ h1
    · obtain ⟨x, hx, heq⟩ := List.mem_map.mp (mem_sortNat.mp h2)
      rw [← heq, permMaskBit_eq k hk x (pools_card_three x (hts_sub.subset hx)).2, permMaskFast_eq k hk x, ofMask_permMask]
      refine mem_image.mpr ⟨ofMask x, ?_, rfl⟩
      exact mem_insert_of_mem (mem_union_right _ (hts_mem_T x hx))
  · intro i j hij
    rw [rows_pack21 hms_len hms_lt i, rows_pack21 hms_len hms_lt j] at hij
    have heq := ofMask_lt_inj (hms_lt _ (List.getElem_mem _)) (hms_lt _ (List.getElem_mem _)) hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hms_nd).mp heq)
  · exact himp


private lemma elem_filterPool_A {A : Finset (Finset (Fin 7))} (m : Nat) (hm : m ∈ poolA) :
    (filterPool poolA A).elem m = true ↔ ofMask m ∈ A := by
  constructor
  · intro h
    have hmem := List.mem_of_elem_eq_true h
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  · intro h
    exact List.elem_eq_true_of_mem (List.mem_filter.mpr ⟨hm, decide_eq_true h⟩)


private lemma countP_isoEdge (D : Finset (Finset (Fin 7))) (hsub : D ⊆ (poolD.map ofMask).toFinset) :
    (filterPool poolD D).countP isIsoEdgeMask =
      (D.filter (fun t => ({1,2} : Finset (Fin 7)) ⊆ t ∨ ({3,4} : Finset (Fin 7)) ⊆ t)).card := by
  have hnd : poolD.Nodup := by decide +kernel
  have hlt : ∀ m ∈ poolD, m < 128 := by decide +kernel
  have heq_pred : ∀ m ∈ poolD, isIsoEdgeMask m = decide (({1,2} : Finset (Fin 7)) ⊆ ofMask m ∨ ({3,4} : Finset (Fin 7)) ⊆ ofMask m) := by decide +kernel
  have hmap_nd : ((filterPool poolD D).map ofMask).Nodup := by
    apply List.Nodup.map_on _ (filterPool_nodup hnd D)
    intro x hx y hy heq
    exact ofMask_lt_inj (hlt x (List.mem_of_mem_filter hx)) (hlt y (List.mem_of_mem_filter hy)) heq
  have hfilt_nd : (((filterPool poolD D).filter isIsoEdgeMask).map ofMask).Nodup :=
    hmap_nd.sublist (List.Sublist.map _ List.filter_sublist)
  have hset : (((filterPool poolD D).filter isIsoEdgeMask).map ofMask).toFinset =
      D.filter (fun t => ({1,2} : Finset (Fin 7)) ⊆ t ∨ ({3,4} : Finset (Fin 7)) ⊆ t) := by
    ext t
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, filterPool, decide_eq_true_eq, mem_filter]
    constructor
    · rintro ⟨m, ⟨⟨hmP, hmD⟩, hiso⟩, rfl⟩
      rw [heq_pred m hmP, decide_eq_true_eq] at hiso
      exact ⟨hmD, hiso⟩
    · rintro ⟨htD, hiso⟩
      obtain ⟨m, hmP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub htD))
      refine ⟨m, ⟨⟨hmP, htD⟩, ?_⟩, rfl⟩
      rw [heq_pred m hmP, decide_eq_true_eq]; exact hiso
  rw [← hset, List.toFinset_card_of_nodup hfilt_nd, List.length_map, List.countP_eq_length_filter]

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex hA2 hnp hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h100 : ofMask 100 = ({2,5,6} : Finset (Fin 7)) := by decide +kernel
  have h104 : ofMask 104 = ({3,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => hbr.1 (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hfp : (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hnp (Or.inl ⟨h98 ▸ (elem_filterPool_A 98 (by decide)).mp ha, h100 ▸ (elem_filterPool_A 100 (by decide)).mp hb⟩)
      · exact hnp (Or.inr ⟨h104 ▸ (elem_filterPool_A 104 (by decide)).mp ha, h112 ▸ (elem_filterPool_A 112 (by decide)).mp hb⟩)
  have hfilt : (!((filterPool poolA A).elem 97) && !(((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112))) = true := by rw [hf0, hfp]; rfl
  have hD_pool : D ⊆ (poolD.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3).filter (fun t => (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) = (poolD.map ofMask).toFinset := by decide +kernel
    rw [← hEq]; intro t ht; exact mem_filter.mpr ⟨hD ht, hsubP t (by simp [ht])⟩
  have hc0 := filterPool_countBit (by decide +kernel) (by decide +kernel) hD_pool 0
  have hfiltD : (decide (countBit (filterPool poolD D) 0 = 1)) = true := by
    simp only [decide_eq_true_eq]
    change countBit (filterPool poolD D) (0 : Fin 7).val = 1; rw [hc0]; exact hbr.2
  exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt hfiltD

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 :=
  R38Unit21Proof.solve_all
