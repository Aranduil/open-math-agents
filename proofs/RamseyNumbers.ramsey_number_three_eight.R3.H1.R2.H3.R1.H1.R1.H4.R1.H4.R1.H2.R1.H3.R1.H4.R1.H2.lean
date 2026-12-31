import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H1.lean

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
private def pMasks : List Nat := [3, 5, 10, 20]
private def base12 : List Nat := [127, 1, 2, 4, 8, 16, 32, 64] ++ pMasks
private def poolA : List Nat := [97, 98, 100, 104, 112]
private def poolD : List Nat := [19, 13, 25, 14, 22, 26, 28]
private def poolY : List Nat := [35, 37, 41, 49, 38, 42, 50, 44, 52, 56]
private def poolZ : List Nat := [67, 69, 73, 81, 70, 74, 82, 76, 84, 88]

private def symFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 2, 1, 4, 3, 5, 6]
  | 2 => ![0, 1, 2, 3, 4, 6, 5]
  | 3 => ![0, 2, 1, 4, 3, 6, 5]
  | _ => id

private def symInvFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 2, 1, 4, 3, 5, 6]
  | 2 => ![0, 1, 2, 3, 4, 6, 5]
  | 3 => ![0, 2, 1, 4, 3, 6, 5]
  | _ => id

private def symPerm (k : Nat) : Equiv.Perm (Fin 7) :=
  match k with
  | 0 => ⟨symFun 0, symInvFun 0, by decide, by decide⟩
  | 1 => ⟨symFun 1, symInvFun 1, by decide, by decide⟩
  | 2 => ⟨symFun 2, symInvFun 2, by decide, by decide⟩
  | 3 => ⟨symFun 3, symInvFun 3, by decide, by decide⟩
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

private lemma permMaskFast_eq (k : Nat) (hk : k < 4) (m : Nat) :
    permMaskFast (symFun k) m = permMask (symPerm k) m := by
  have hfn : ∀ a : Fin 7, symFun k a = symPerm k a := by
    have h : ∀ j : Fin 4, ∀ a : Fin 7, symFun j.val a = symPerm j.val a := by decide +kernel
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

private def permMasks (k : Nat) (ts : List Nat) : List Nat :=
  sortNat (ts.map (permMaskFast (symFun k)))

private def canonPack (ts : List Nat) : Nat × Nat :=
  let cands := (List.range 4).map fun k => (k, pack21 (base12 ++ permMasks k ts))
  cands.foldl (fun best cur => if cur.2 < best.2 then cur else best) (0, pack21 (base12 ++ permMasks 0 ts))

private lemma canonPack_spec (ts : List Nat) :
    ∃ k < 4, (canonPack ts).1 = k ∧ (canonPack ts).2 = pack21 (base12 ++ permMasks k ts) := by
  have hfold : ∀ (l : List (Nat × Nat)) (acc : Nat × Nat),
      (∀ x ∈ l, ∃ k < 4, x.1 = k ∧ x.2 = pack21 (base12 ++ permMasks k ts)) →
      (∃ k < 4, acc.1 = k ∧ acc.2 = pack21 (base12 ++ permMasks k ts)) →
      ∃ k < 4, (l.foldl (fun best cur => if cur.2 < best.2 then cur else best) acc).1 = k ∧
        (l.foldl (fun best cur => if cur.2 < best.2 then cur else best) acc).2 = pack21 (base12 ++ permMasks k ts) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih
      · intro y hy; exact hl y (List.mem_cons_of_mem x hy)
      · split
        · exact hl x List.mem_cons_self
        · exact hacc
  apply hfold
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact ⟨k, List.mem_range.mp hk, rfl, rfl⟩
  · exact ⟨0, by omega, rfl, rfl⟩

-- Certified Unit21 proofs
private def b0 : List (Nat × Nat) := [
  (0x68c5862c370d0e1a2828283808080808080ff, 0xe820),
  (0x68c58634370d0e192828283808080808080ff, 0xe820),
  (0x68c58634570c4e1a2828283808080808080ff, 0x981240734401b82469247e0901dc041d0a82f341021292189404c02225002498028980444a0049140320150c00382400a120044c8068300051280068540262801240341801c12005091802888f8216209100a06140098400c2c4a083c0c00604182008c081443c06006061030302004140010500041400106),
  (0x68c58634570c8e192828283808080808080ff, 0x28121005488080c9d80c18da08c3d04718880f03001810608023020510f0180074120c0c20606040321201d1000e8200503001032004140010500041400106),
  (0x68c58634570d0d192828283808080808080ff, 0x14ca0a2049853092954c0fe81038a410781800c08304011810288780c00c0c20606040312201a8800d4100484801032004140010500041400106),
  (0x68c5864c370d0e162828283808080808080ff, 0xe820),
  (0x68c5864c568c8e1a2828283808080808080ff, 0xf820),
  (0x68c5864c570c8e162828283808080808080ff, 0xf820),
  (0x68c5864c570d0d162828283808080808080ff, 0xf820),
  (0x68c5864c668c4e1a2828283808080808080ff, 0x38c00509000a240030c600c16410308814403418c024258020805030200921004904023366803b150199a08ac5414194400ca08004140010500041400106),
  (0x68c5864c668c8e192828283808080808080ff, 0x4c9067009096008210851028160801840886002032042290401242009208046770104190480321201d1000e8200503001032004140010500041400106),
  (0x68c5864c670c4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c5864c670d0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c5864c670d0e132828283808080808080ff, 0xe820),
  (0x68c58654568c4e1a2828283808080808080ff, 0x2e40260382400a122c26154330b60182600c273110488145c8449f028038141035c138d061d085026283060e080143000a1200144bc0104a0444a0049042288205054009240062500148080c40884804a26010188211440340c00e060044c8205040283000a1800144805031a00c050222287416a860616b03600a2022122800a55021201e08007031c0a095620201c1247a800028480030cee020972800b8405a0480d0208681010194400ca08004140010500041400106),
  (0x68c58654568c8e192828283808080808080ff, 0x188249400522812102816011090c4124a00290101921f043274112c981800c32b2405a0480d0208681010190480321201d1000e8200503001032004140010500041400106),
  (0x68c58654570c4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c58654570d0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c58654570d0e132828283808080808080ff, 0xe820),
  (0x68c58654668c4e192828283808080808080ff, 0xf820),
  (0x68c58654968c4e162828283808080808080ff, 0x1f0080),
  (0x68c58664368c4e1a2828283808080808080ff, 0x5e0402c0c00e06001448080c580484c022250024a5682140092c022200144a9c28204062271a081894b00889400923130c9aa82380a81d048022051000c3111119ce0412b181a22232801258044448706a62831882c03060c05038010188a82440030c01c126011400c4a580444a0049189864d5411c0540c022874120088144038240018608a221a02800071800186222233008a02ae09d5a004ad04000a25000d0954045001481848404062064110c186128149804504a05260114300888901440502c032088082c8800c4020317d0204ac606955042318980cc484511000718002891898648814520058a0049340502001a0007180018608026006830038240140c00a0c08c2662288808146032088068300340c00e060044c800a254403295a042ad023008a00c82201a0600703002264005121004c2554105f0423060c2a09100a0c0028600030c00a1201018811090d018068082340408194400ca08004140010500041400106),
  (0x68c58664368c8e192828283808080808080ff, 0xa002902816011091400520203243e086568226b210a49091a484a54030d018068082340408190480321201d1000e8200503001032004140010500041400106),
  (0x68c58664370c4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c58664370d0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c58664370d0e132828283808080808080ff, 0xe820),
  (0x68c58664564c4e1a2828283808080808080ff, 0x32a08),
  (0x68c58664568c8d192828283808080808080ff, 0x1f8009e02c0500249803042048c3430cb006102070859303183061a484ab20440c8240160643e08460430109a40740c2102934083140582a00493006084091949413081c256404980308593033c9010320900581800a22fc800fe020400619792003cd00619010634100312201a8800d4100484801032004140010500041400106),
  (0x68c58664570c4d162828283808080808080ff, 0x129090018887505c5240628302981803021801c1850024be0810f0608600c10084c840131f840138b04fa9007e090031e0808451300612510a0800c4600c25c0209568098a4040709101290900188c018401b8201290900188c018400186012908080c4800c4600c2040a202050586122502264801625106003704c02220291400706008070010990090c000618024240252101018980288024300121200144806819ab400c5208152808014440180c004140010500041400106),
  (0x68c58664570c8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c58664570c8e132828283808080808080ff, 0x32a08),
  (0x68c58664570d0d132828283808080808080ff, 0x3504)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26415000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x68c58664664c4e192828283808080808080ff, 0x200310801841008c80068601141902486521206092030488cb4046521207c9001c9400c4b00884c06092030488100c804062660a06c1200650180321201d1000e8200503001032004140010500041400106),
  (0x68c58664668c4d192828283808080808080ff, 0x1f8081dd2006c1200658103041818206032880194100312201a8800d4100484801032004140010500041400106),
  (0x68c58664670c4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c58664670c4e132828283808080808080ff, 0x233080051200d81645416c0424304180140c5002498a209ec041f8840c3e0879a0809150dd82040cb020608180143200c86006c084013002830002890c1030405241008c628816c12000061801122004140010500041400106),
  (0x68c58664670d0c932828283808080808080ff, 0x2a120845201212100189ec04108046080a4b60900304181820600d4100622400718002890080c80061801122004140010500041400106),
  (0x68c58664964c4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c58664968c4d162828283808080808080ff, 0x2d2475004200d840064898028950012c022200d032250671005200c91300512a00258044401c180084c80681802430001860090901209808848c0242601112a00a0800c4a80485400498028801b0204826022120080c5b241106504032088014440180c004140010500041400106),
  (0x68c58664968c8c962828283808080808080ff, 0xd820),
  (0x68c58664968c8e132828283808080808080ff, 0xc2212001c6005031a040cc828854144000a25d0180c8282006c08014452a808b8108601212a012150012628820c08480061801122004140010500041400106),
  (0x68c58664970d0b132828283808080808080ff, 0x180484c02221401490018950090a800930051180285a008c40062540242a0024c0144600a101218009091fc001fc200fe0207d8083b84111810900c43003604038220051100a0300061801122004140010500041400106),
  (0x68c58664a68c4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c58664a68c4e132828283808080808080ff, 0x1a320b1045000a1900b09193048c5b00682820389401b6000d824600a2500148184840514200c860101880360402830b012850014ac04a1400521144400a0c005030553031820658084a80124918a501418304291a0a080d82488228300612800a40c2422006130051398482c51405022658084920888800c4a00493005101904401b0202031001448080c408848628816412032082190404065100328200061801122004140010500041400106),
  (0x68c5868c368b0e1a2828283808080808080ff, 0xe808),
  (0x68c5868c370b0e162828283808080808080ff, 0x1d0200180c004140010500041400106),
  (0x68c5868c370d0e0e2828283808080808080ff, 0xe820),
  (0x68c5868c564b0e1a2828283808080808080ff, 0x10741301a0c002c90006195420201c12005093988820806400a121a04880d0900884c740a0300511d02800405815c9087a824f0604dc08546a82dc0c0c64424e8104600c25c880aa84040030c10051040a201e809e10126c482325412a841123033740825c8808644240361201119039032a84040f408014180050c00061802818c7a0062501000a240fc0007c1003d0406141030a02004140010500041400106),
  (0x68c5868c568a8e1a2828283808080808080ff, 0xa002900f0400581801c0c20061022182800a408860014180050c0028482ba21f80418c08884014410282fc0409e2800f040584440c22086110106141030a02004140010500041400106),
  (0x68c5868c57098e1a2828283808080808080ff, 0x10b28a0341804038256414a0484094500111900e090100e00404cc7a00625041a8600543020028903f000050600143007c1003d0406141030a02004140010500041400106),
  (0x68c5868c570a8e162828283808080808080ff, 0x614040180c004140010500041400106),
  (0x68c5868c570b0d162828283808080808080ff, 0x614040180c004140010500041400106),
  (0x68c5868c570c8e0e2828283808080808080ff, 0xb908c1b088028180242603e1025e8032e421c7a007b1003d80818c44007a1003b0801e82030a0801c060c280800a240140c004140010500041400106),
  (0x68c5868c570d0d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c5868c662b0e1a2828283808080808080ff, 0x9150d01a0c00d03000a2401c0c95811e510201d4049440c4cc8283a0881c4440113201a0c0380c928818d010c014180050c002849974008ba083a04081d41068022004140010500041400106),
  (0x68c5868c664b0e192828283808080808080ff, 0x2c2045400928204c30060820118200a2fc040f701061e8221ea09074063a040b3c8000321201d1000e8200503001032004140010500041400106),
  (0x68c5868c668a4e1a2828283808080808080ff, 0x82a0a001a00142408046080288d14049004c18581300512880a000a2202029695043008a09004c18581300512880a000a220202900a0c00286002818f6800ebc0065e0422f8219f800cee00477403f8081044247b0104770423aa09004140010500041400106),
  (0x68c5868c668a8e192828283808080808080ff, 0x1005104023131019cd0411dd00fe0207b80823aa09c2220611043088080321201d1000e8200503001032004140010500041400106),
  (0x68c5868c668b0d192828283808080808080ff, 0x100510412601903002c1804430080288201189440ce6820822180080b1de001df000e51203f0103dc0410f504e790001b4100312201a8800d4100484801032004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26865000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x68c5868c67094e1a2828283808080808080ff, 0x10051509265c02440e822600c104126006830038240140c64103280124d410400a1208028820119fc001fa080fd020408491ec0411b504e25041a860054302004140010500041400106),
  (0x68c5868c67098e192828283808080808080ff, 0x3a03292025944046a180350411280180321201d1000e8200503001032004140010500041400106),
  (0x68c5868c670a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c5868c670b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c5868c670b0e132828283808080808080ff, 0x19340595811a45435a8a1031824b4009510849a0610d010cb401165102128818e1102002890c6c00626040e8200740803a0200061801122004140010500041400106),
  (0x68c5868c670c4e0e2828283808080808080ff, 0x200a2800680201c180288e41040629264520322110110986808604e220c81040343001c0600a0c280124200a2080465b0102d8004e4102c8a0219008800a240140c004140010500041400106),
  (0x68c5868c670c8e0d2828283808080808080ff, 0x3a08),
  (0x68c5868c670d0c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c5868c670d0d0d2828283808080808080ff, 0x70091002c918028400a22ba9009d6805e430237a01d7010aba085e2603f0181681c07d020409091ec04117c108d6824e2606f4300681826290400061801212004140010500041400106),
  (0x68c5868c964b0e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c5868c96898e1a2828283808080808080ff, 0x1005174120380a08d050270091611032360263b0133d10100e09002848955051889104aa2100188200a2e8240032c2000e3001424191110c448a2e8238d05007a086b4104560c668242300310ca82224c278044401784001c61802880a070011190050c0c00c468a0828029734104110c00a252020260ae08c64424d050418891310431a0a046822218a81001448058180223200a18002888070480030c064060c888800e3000512001860c448a2e8222b8230720c032030070480281800a1200a0c01f0400f808004140010500041400106),
  (0x68c5868c968a8e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c5868c968b0d162828283808080808080ff, 0x116813a802154004b008880444c00e0c0241301903002132002890084c8080b02b92119091006c200360580484c02225401410018950090a800930051180308800c4a8041006c2003244c0144a800960111008898088480443048a0cf2c80aab10543a82855834642440d40c01b82032060070600213201218000c30048499641107c1003e020014440180c004140010500041400106),
  (0x68c5868c968c8e0e2828283808080808080ff, 0x3da003cd04132091604130080c80a05806412082a801109020a8800b0908028b02119d0180c0242540242a00a150012720820c8848006180380c104c6540242a00a150012720820c88481c86003b08064120088c807018028300018600a063d8082e410207c1003e02000a240140c004140010500041400106),
  (0x68c5868c97098e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c5868c970d0b0e2828283808080808080ff, 0x300908800c4c5a020ab08ff08000ec2001e086011130088804860024247f0007d808399411bc0405e00081f0400f8080051100a03000a240140c004140010500041400106),
  (0x68c5868ca62b0e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c5868ca6894e1a2828283808080808080ff, 0xca08),
  (0x68c5868ca6898e192828283808080808080ff, 0x500148110c140052020261a4c0e5704161012b0811000c32d240590480c8208641010190180321201d1000e8200503001032004140010500041400106),
  (0x68c5868ca68a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c5868ca68b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c5868ca68b0e132828283808080808080ff, 0xe808),
  (0x68c5868ca68c4e0e2828283808080808080ff, 0xc8060241112800a408848c8060241110110900406248e8280f0800701803c10341445002480384820a8893211cba08002e08028180018659880807018d0504f60209b2800d8404e41023201164120320821904040651003282000a240140c004140010500041400106),
  (0x68c5868ca68c8e0d2828283808080808080ff, 0x3a08),
  (0x68c5868ca7094e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c5868ca70d0b0d2828283808080808080ff, 0x1900c04822200a489802880604c024247b01063382227a09682825b6003f010190480c820864101019060018320051100a0300061801212004140010500041400106),
  (0x68c5868cc62b0d162828283808080808080ff, 0x6a3040090c1562422b92100d84701412550462b8236a30465102006818024240018665d000d1404e8102ca2081a0088014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23850000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x68c5868cc6494e1a2828283808080808080ff, 0x16e0033b10100e0900284832a20600c220031188098e81023a181b005100286008064f88408de804128893341174082550822a8091f1081ba801d50109802880884c740821d8808654040380c74090730127e800674303aa1011a0489880980486204032500148c9404e8102aa10402058aa8090681221950100d0300144401c0c0089900a0c002860005120140c020192a0520800c400a180402628012544212195082a641400a2489d057648000288be8403762009b5001b0c09d020554202001867f0007d8203f4081021247b01071280832a08004140010500041400106),
  (0x68c5868cc6498e192828283808080808080ff, 0x33a00),
  (0x68c5868cc64a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c5868cc64b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c5868cc64b0e132828283808080808080ff, 0xe9100),
  (0x68c5868cc64c4e0e2828283808080808080ff, 0xec100),
  (0x68c5868cc688ce1a2828283808080808080ff, 0xa1800509000a259040cc22820ca8080144464703e222000e0900284864122a0049400342340a11a0480178100703000a249044c01c120050900061832a020051150014a9c0c372210b9048310602001a07a2101910900e090044640030c32091711103008a133411014180050c005031ed001de800eec006770023ba01fc040822123d80823b8211950431050188208c4102004140010500041400106),
  (0x68c5868cc6898d192828283808080808080ff, 0x1e480820918200a2100510402637c003bb001bd800cee00728901f808104430770104770421ea09cf2005e4800f34000312201a8800d4100484801032004140010500041400106),
  (0x68c5868cc68a4d162828283808080808080ff, 0x1be001),
  (0x68c5868cc68a8c962828283808080808080ff, 0x3ba01),
  (0x68c5868cc68a8e132828283808080808080ff, 0x398092c4504a002900b0900286408848ca2040064300360402830ca2040064300360408860600a25408492881800512fe000fe08079a0823ba01fc040f70104574437a2009d5003844086541184440c22086110100061801122004140010500041400106),
  (0x68c5868cc68b0d132828283808080808080ff, 0x3504),
  (0x68c5868cc68c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c5868cc68c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c5868cc68c8d0d2828283808080808080ff, 0x9044c0203200288a800a569012720810320900484864122a88096b80840144402c0c0109900144b008a0c024c72081300510c82440243006412030132760220644499a08b904137c003bb001bd800cee00477403f8081044247b0106f240079a00c32020c68200061801212004140010500041400106),
  (0x68c5868cc708ce162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c5868cc7094d162828283808080808080ff, 0x1fc001),
  (0x68c5868cc7098c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c5868cc7098e132828283808080808080ff, 0x2748229440c195080c884bf8003dc401fc040f701073c8011e410708810ca8200061801122004140010500041400106),
  (0x68c5868cc70b0b132828283808080808080ff, 0x2790229006594408601c438460116a0ae3300064182ac094b94215421070882269032900659040c601c438460116a0ae3300064182ac094b942144212c0222500149c220994404185097f0007b8803f8081ee020e7900239020e1102ca20800c43003604038220051100a0300061801122004140010500041400106),
  (0x68c5868cc70c4b0e2828283808080808080ff, 0xba08ed80048b505f6080082a0840144c0184fe000fe0207368016c0403250139040b22820640220051100a03000a240140c004140010500041400106),
  (0x68c5868cc70c8b0d2828283808080808080ff, 0x9ca08a99417d8801ec040c62200c682063404018320051100a0300061801212004140010500041400106),
  (0x68c5868cc70d098e2828283808080808080ff, 0x1fc001),
  (0x68c58694368b0e192828283808080808080ff, 0xe808),
  (0x68c58694370d0e0d2828283808080808080ff, 0x3a08),
  (0x68c58694564b0e192828283808080808080ff, 0xea0952c432aa50515c12eb90031c821a840474082340c09500480321201d1000e8200503001032004140010500041400106),
  (0x68c58694568a4e1a2828283808080808080ff, 0x7a0185500986192370a8200d063d2042d0304185820044c8068300143000a12042288a960658a08a2041040a08b140458a08014180050c000a2402818fe000fe0207b80832b820001865508098028800a220442451010a88025a1404004140010500041400106),
  (0x68c58694568a8e192828283808080808080ff, 0x380490b24243b82193a08c3d04475413790032c981800c32b2404a8824c2220611043088080321201d1000e8200503001032004140010500041400106),
  (0x68c58694568b0d192828283808080808080ff, 0xaa125c02480320600581800b2400511040a2154a0b8049070092032060058314009208141080293ba0037d001fc040f70104006195d2002ed006890101b4100312201a8800d4100484801032004140010500041400106),
  (0x68c5869457094e1a2828283808080808080ff, 0x54202),
  (0x68c5869457098e192828283808080808080ff, 0x43440202640034000618200a4081417d0207d80832b411d7200350c00a86040321201d1000e8200503001032004140010500041400106),
  (0x68c58694570a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c58694570b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25605000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x68c58694570b0e132828283808080808080ff, 0x2a81201018c0038c0088c80581800a22016060088c801444200a4a40190802902031950212a2109601210205101028200289601113b808202c241dc10f700463c822593032c90997884350809542102a1090c6411c22080e8200740803a0200061801122004140010500041400106),
  (0x68c58694570c4e0e2828283808080808080ff, 0x140092a00296a101169208e4104a60283d2402980a0c0184c02486a1202980a0c01848006850024a800a5a84045a482390412001a14c0507a480601140070181028210052400342980a0d0308681812a1090616103090c01d8400d0c0044640380c0403800a0c00061802818fe000fd0407e8103ab40095a087b010000a240140c004140010500041400106),
  (0x68c58694570c8e0d2828283808080808080ff, 0x3a08),
  (0x68c58694570d0c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c58694570d0d0d2828283808080808080ff, 0x1aa400),
  (0x68c58694668a4e192828283808080808080ff, 0x2e141580304ba40418442601243f01022b8250d506ae2010658080fa00079080c2090610180321201d1000e8200503001032004140010500041400106),
  (0x68c5869467094e192828283808080808080ff, 0x458867508400152400a91000c31508490f4116a180150c08658080f21007c100c2090610180321201d1000e8200503001032004140010500041400106),
  (0x68c58694670c4e0d2828283808080808080ff, 0x3a08),
  (0x68c58694670d0c8d2828283808080808080ff, 0x42620602c03c04929018c0142024247b01041d440308241840600e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c5869496894e1a2828283808080808080ff, 0xca08),
  (0x68c5869496898e192828283808080808080ff, 0x100520c448980309500900502c0101304111810298044304003404014810092f6020ccd044190180321201d1000e8200503001032004140010500041400106),
  (0x68c58694968a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c58694968b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c58694968b0e132828283808080808080ff, 0xe808),
  (0x68c58694968c4e0e2828283808080808080ff, 0x30051040148088480203140034020124c01847208204024b52109a9404a80097f000766803f1081d8a40ad5407d80833341158a82ed1401e8a01f40800651003282000a240140c004140010500041400106),
  (0x68c58694968c8e0d2828283808080808080ff, 0x3a08),
  (0x68c5869497094e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c58694970d0b0d2828283808080808080ff, 0x82926ea10814d04001704530127341040c09804848c02422003135080951240a890160111250860a682000b822980939a08339411d42080201c3f8003ec041fc2007e020019060018320051100a0300061801212004140010500041400106),
  (0x68c58694a6894e192828283808080808080ff, 0xca08),
  (0x68c58694a68c4e0d2828283808080808080ff, 0x3a08),
  (0x68c58694c64c4e0d2828283808080808080ff, 0x3a08),
  (0x68c58694c688ce192828283808080808080ff, 0x200a4c024860114148248a88240502c601303008a008848192061668080581800512be800dec00677003b34011dd00fc120764901f8081f60208ee08666823ba400620a0310411882040321201d1000e8200503001032004140010500041400106),
  (0x68c58694c6894d192828283808080808080ff, 0xca08),
  (0x68c58694c68a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c58694c68a4e132828283808080808080ff, 0x110c1c4140c2282006c08014451a808aa10815084b0088944050a20093844100061801122004140010500041400106),
  (0x68c58694c68b0c932828283808080808080ff, 0x5f8004a842430c1818606384089510485e2100751000288b40849542102a10c384413288200ea088a00c00d4100622400718002890080c80061801122004140010500041400106),
  (0x68c58694c68c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c58694c68c4d0d2828283808080808080ff, 0x5d2027208254480aa202432c040109900b03019045ba400d120200583002e0402430065100328200061801212004140010500041400106),
  (0x68c58694c68c8c8d2828283808080808080ff, 0x56c041c8208a40240641200e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c58694c7094c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c58694c7094e132828283808080808080ff, 0xc02422003135080980444aa108010908a8425fc001fc200fe0207b8083ba4009d2083844100061801122004140010500041400106),
  (0x68c58694c70c4b0d2828283808080808080ff, 0xba420289243904839a08351208942183904839a08339411d42080201c3f8003f8401fc040ee9003d8080018320051100a0300061801212004140010500041400106),
  (0x68c58694c70d098d2828283808080808080ff, 0x1fc001),
  (0x68c58695168a4e0e2828283808080808080ff, 0xa99055488680a063b8202fc1016e1808ae82700920a950518091040288b8607f8081ee020bc060000a240140c004140010500041400106),
  (0x68c58695168a8e0d2828283808080808080ff, 0x3a08)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22725000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x68c58695168b0c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c58695168b0d0d2828283808080808080ff, 0xda08),
  (0x68c5869517094e0e2828283808080808080ff, 0x30b20042b1601142001a1a8440d4220010920084850f4118780cbf0407b80823a9216e081882230602440380c00b8200a060006185c30354a82ead00256821f8100fc0403c060000a240140c004140010500041400106),
  (0x68c5869517098e0d2828283808080808080ff, 0x3a08),
  (0x68c58695170b0b0d2828283808080808080ff, 0x21c834602480c8188cc09610231742430dc115328294cc0c2151010a822c981eb90001b024aa505fc0807e020045110f0180194900c048819060018320051100a0300061801212004140010500041400106),
  (0x68c58695170d070d2828283808080808080ff, 0x1fc001),
  (0x68c586a4368a4e1a2828283808080808080ff, 0x18048440062510240a8225d4040c82822514130088944050a2009340601a0208d0102004140010500041400106),
  (0x68c586a4368a8e192828283808080808080ff, 0x94504),
  (0x68c586a4368b0d192828283808080808080ff, 0x208a0e824000b030db4000da08680c0340411a02040312201a8800d4100484801032004140010500041400106),
  (0x68c586a437094e1a2828283808080808080ff, 0x54302),
  (0x68c586a437098e192828283808080808080ff, 0x140092a00296590152ca0a50142200617d0207988838e440f6020eb9001a860054302680c0340411a02040321201d1000e8200503001032004140010500041400106),
  (0x68c586a4370a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c586a4370b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c586a4370b0e132828283808080808080ff, 0x126808a004900643003604208a0680c0340411a02040e8200740803a0200061801122004140010500041400106),
  (0x68c586a4370c4e0e2828283808080808080ff, 0x6a4032800a4220980140c6a5013008880030cbb1008ae824ec40656303054244ad04300889a180cb740015048a550412a808c82825002481d044208a0d8a40e04133a090190504c02486012102092580444a0049010189a028004a42020312003100144420888a0049601112568216e010e8048240512001a1ee0010141800a060014440380cfe000fd0207d8082d01806808234040800a240140c004140010500041400106),
  (0x68c586a4370c8e0d2828283808080808080ff, 0x3a08),
  (0x68c586a4370d0c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c586a4370d0d0d2828283808080808080ff, 0x214920480b2f8140a49c175c0116d200b29046b8080190600160c00b810090c001444ae820d7800dbc0065f003ec04117c10e2904041110d0180680823404080061801212004140010500041400106),
  (0x68c586a4568a8d192828283808080808080ff, 0x30a08),
  (0x68c586a45708ce1a2828283808080808080ff, 0x30a08),
  (0x68c586a457098d192828283808080808080ff, 0x30a08),
  (0x68c586a4570a4d162828283808080808080ff, 0x30a08),
  (0x68c586a4570a8c962828283808080808080ff, 0x30a08),
  (0x68c586a4570a8e132828283808080808080ff, 0x30a08),
  (0x68c586a4570b0d132828283808080808080ff, 0x3504),
  (0x68c586a4570c4d0e2828283808080808080ff, 0x30a08),
  (0x68c586a4570c8c8e2828283808080808080ff, 0x30a08),
  (0x68c586a4570c8d0d2828283808080808080ff, 0x30a08),
  (0x68c586a4668a4d192828283808080808080ff, 0xc022251004980288045440160c0221804114020888c02600291328810468822e222001d143008a180444600a25101406101802c0c00d090028881109004052fd000fe0204754120312201a8800d4100484801032004140010500041400106),
  (0x68c586a46708ce192828283808080808080ff, 0x2a4400512c820661141042525400921045000548800a259040cc2282500248201192b411b5808350c00a8604c414062082310408610180321201d1000e8200503001032004140010500041400106),
  (0x68c586a467094d192828283808080808080ff, 0x12b411c02225b4008da4043080c016064ad047008896d002369010c20300581801a12fe000fb4007e8103ec041c5208350c00a86040312201a8800d4100484801032004140010500041400106),
  (0x68c586a4670a4c962828283808080808080ff, 0x31808),
  (0x68c586a4670a4e132828283808080808080ff, 0x100e1c4140950180c2c2003605080e0600c13464101fa014c060e22200cb0206161003312c022202a1818028944042a00494102480581801b0295410001c6254061804442006130060b00888400c2600c10402318a6079040c0710903511000e300331207109021190634414c0608318980cc4800e30080704aa8291cc0e4c425c4440a200960111288085000d005430710500207101008c10450001448610191250da2021006c080144402c0c0198902a18000a2408070e20a04a80c061018028300140c0c68200061801122004140010500041400106),
  (0x68c586a4670b0c932828283808080808080ff, 0x228890c0142185840c428803604c01821840600a8632881031a208a20c7c420441140222921840600a861288181008cfe000fb8007e8103ec04118d0400d4100622400718002890080c80061801122004140010500041400106),
  (0x68c586a4670c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22545000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x68c586a4670c4d0d2828283808080808080ff, 0x6101804a4202031601112ca4058a44098b04a49c16da4000160c00b810090c2d202408858481a224013180284e430201212310489a06043080c005116b80855d043af001b7800cbe007d80822f821681826290400061801212004140010500041400106),
  (0x68c586a4670c8c8d2828283808080808080ff, 0x16e021d880cb514148c64a623234a406118c8ca86498c41062092340c12d60218c4401840600e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c586a4968a4d162828283808080808080ff, 0x82c8200313880898044401a060014498028816c13e202200bc080681803c2001e0800144b008880904c00d84006c098028808848020292a602328a00d4500ca20835040aa8101540408a009150048014440180c004140010500041400106),
  (0x68c586a4968a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c586a4968a8e132828283808080808080ff, 0xc018400d810028884111150082a80096110100061801122004140010500041400106),
  (0x68c586a4968b0d132828283808080808080ff, 0x3504),
  (0x68c586a4968c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c586a4968c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c586a4968c8d0d2828283808080808080ff, 0x60130005818018320109940034100189804c0016060060c804265000d04006202218011091ec041b7010eb80825d04151202e824030061002c1801702012180028884111150082a80096190100061801212004140010500041400106),
  (0x68c586a49708ce162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c586a497094d162828283808080808080ff, 0x1fc001),
  (0x68c586a497098c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c586a497098e132828283808080808080ff, 0x20124c0184a8009006c0a55041d018046a828be807f0103ec04117c1089e8240061801122004140010500041400106),
  (0x68c586a4970b0b132828283808080808080ff, 0x1fc001),
  (0x68c586a4970c4b0e2828283808080808080ff, 0x1fc001),
  (0x68c586a4970c8b0d2828283808080808080ff, 0x38981801448130a4ae404076100310c0100e139411d72007b010718880018320051100a0300061801212004140010500041400106),
  (0x68c586a4970d098e2828283808080808080ff, 0x20124c0184a800900ac0a59041d01804da80fe0207d80822f821cca0889e82526a0a024320018600848800a240140c004140010500041400106),
  (0x68c586a4a68b0c932828283808080808080ff, 0x16e200c820200d4100622400718002890080c80061801122004140010500041400106),
  (0x68c586a4a68c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c586a4a68c4d0d2828283808080808080ff, 0x3b48075c04202132016064ba0845f0436d200365000822832090190410c820200583002e0402430065100328200061801212004140010500041400106),
  (0x68c586a4a68c8c8d2828283808080808080ff, 0x1882494b0125641064120320821904040641200e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c586a4a7094c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c586a4a7094e132828283808080808080ff, 0x1db00340092221413006080446402c0c104504610c00506144212600c22134344114044282600c100b03000a253b0211dc10bf4004036052a820e80c02654105f403f8081f60208be0844f41390480c82086410100061801122004140010500041400106),
  (0x68c586a4a70c4b0d2828283808080808080ff, 0x4b600a980840c0324d28283b4800586003f000149130061180308208a0104442ba087da0037d00197c008be807f0103ec0418ce0889e825a0a096d800c824064104320808018320051100a0300061801212004140010500041400106),
  (0x68c586a4a70d098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c586a4c708cc962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c586a4c708ce132828283808080808080ff, 0x32808),
  (0x68c586a4c7094d132828283808080808080ff, 0x3504),
  (0x68c586a4c7098c932828283808080808080ff, 0x1fc001),
  (0x68c586a4c70a4b132828283808080808080ff, 0x180484c02225102410018944050a20093006137401144012600c23006084114020888fe000f71007f0103dc041ce20880c43003604038220051100a0300061801122004140010500041400106),
  (0x68c586a4c70c498e2828283808080808080ff, 0x2e4031802894c050c8a020390901c84404a48c022250014980288202a20252403908818064b980800511082282980a0c61801045030070180309000d0630a0218612a0520308301840c0125301c84978210a6028007090c84443180c00511540940100e0c614000b09244132a0424c014433181601110080c5fc001f7000fe4007f0103ec041dca0031840b22820024320018600848800a240140c004140010500041400106),
  (0x68c586a4c70c898d2828283808080808080ff, 0x31a08),
  (0x68c586a51708ce0e2828283808080808080ff, 0x723811104c02a180100e1000d010444601212800a4841841841140034041110100a2fd00080e03188180100a22c019310920a824403b0801a1800e030100e0028300018600a063f8003cd041c6a20e75007f0103dc400ee02031050188208c4102185100c282000a240140c004140010500041400106),
  (0x68c586a517094d0e2828283808080808080ff, 0x1fc001),
  (0x68c586a517098c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25155000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x68c586a517098d0d2828283808080808080ff, 0x10fc01bc8011e48081d80802132016060c208b5c800c4304c520800583002e0402430185100c28200061801212004140010500041400106),
  (0x68c586a5170a4b0e2828283808080808080ff, 0x15c010600a220031180308c0144a2009601211001880405211046082220b802544050a2009300610056042208c1044404028bf8003cd041c6a20e75007f01038d411ee20057010061410308220051100a03000a240140c004140010500041400106),
  (0x68c586a5170a8b0d2828283808080808080ff, 0x308180844840805108823005244c0184185400ee807f01030dc11622825e60030888184410c22020c282061044018320051100a0300061801212004140010500041400106),
  (0x68c586a5170b098e2828283808080808080ff, 0xb540601c300158108222020144c01c0600c2168c0d1684ac034806a18300700108c82088808051560049a428144212c0222300510100e1fc001fd000fb4007f0103cc441c2a207b01075a800d2102c2a080c288061410024320018600848800a240140c004140010500041400106),
  (0x68c586a5170c870d2828283808080808080ff, 0x1fc001),
  (0x68c586a52708ce0d2828283808080808080ff, 0x3a08),
  (0x68c586a527094c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c586a527094d0d2828283808080808080ff, 0x19a400),
  (0x68c586a527098c8d2828283808080808080ff, 0x1fc001),
  (0x68c586a5270a4b0d2828283808080808080ff, 0x32820),
  (0x68c586a5270b098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c586a5270c470d2828283808080808080ff, 0x1fc001),
  (0x68c586c437094e162828283808080808080ff, 0x54302),
  (0x68c586c4370d0b0d2828283808080808080ff, 0x43046601210205194009210058340300a028404a42a00295c404eaa40645b03002892ba0815c841ed00137c00fb0106d282292705c3106946c0c0524590504b4c086a104250060d01806808234040819060018320051100a0300061801212004140010500041400106),
  (0x68c586c457094d162828283808080808080ff, 0x54202),
  (0x68c586c457098c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c586c457098e132828283808080808080ff, 0x304189282181fa0166c20a36114150c00281874c10d4084b088189410c60831001c600503000512040387341060ca1ba04240051100b030150c095904d420230418a800a4d41040038c001448100e0c01420140c250432500a0502420202605e82750820d43002a184150c080061801122004140010500041400106),
  (0x68c586c4570b0b132828283808080808080ff, 0x1821458440caa104601210205055420255a10801c6000a2528030fe000fb1007e2102af401fa040fb01075c8012c810d420800c43003604038220051100a0300061801122004140010500041400106),
  (0x68c586c4570c4b0e2828283808080808080ff, 0x50024a001a16401205826500149ec202b390159a80fc42042f603741031a491db0008052440885855a80bd040c0703001704001861d0c0d46a0a04a4202031300513f8003f4081d5a006a1042d808054a020051100a03000a240140c004140010500041400106),
  (0x68c586c4570c8b0d2828283808080808080ff, 0x1ac400),
  (0x68c586c4570d098e2828283808080808080ff, 0x3f4021018c00511040a20409498048455a02a8d4146f403a8480fa040fb01045f04217a09d6a006a104250060024320018600848800a240140c004140010500041400106),
  (0x68c586c4670c4b0d2828283808080808080ff, 0x1882459040ca09241c604cd302400512c02220101895d042ae421b4a08ce50448e60786305a2981f44c0320e0845b03b4c08258c12d8020d0304d42085b010250060018320051100a0300061801212004140010500041400106),
  (0x68c586c4670d098d2828283808080808080ff, 0x84880061801212004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
  rcases hp with hp | h7
  swap; exact ok7 p h7
  rcases hp with hp | h6
  swap; exact ok6 p h6
  rcases hp with hp | h5
  swap; exact ok5 p h5
  rcases hp with hp | h4
  swap; exact ok4 p h4
  rcases hp with hp | h3
  swap; exact ok3 p h3
  rcases hp with hp | h2
  swap; exact ok2 p h2
  rcases hp with hp | h1
  swap; exact ok1 p h1
  exact ok0 p hp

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
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(pA.elem 97 && ((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) then true
    else
      (chooseList poolD kD).all fun pD =>
        let a0 := countBit pA 0 + countBit pD 0
        let a1 := countBit pA 1 + countBit pD 1
        let a2 := countBit pA 2 + countBit pD 2
        let a3 := countBit pA 3 + countBit pD 3
        let a4 := countBit pA 4 + countBit pD 4
        if !(a0 ≤ 3 && a1 ≤ 3 && a2 ≤ 3 && a3 ≤ 4 && a4 ≤ 4) then true
        else
          let r0 := 3 - a0
          let r1 := 3 - a1
          let r2 := 3 - a2
          let r3 := 4 - a3
          let r4 := 4 - a4
          (chooseList poolY kY).all fun pY => checkYStep kZ pA pD r0 r1 r2 r3 r4 pY

private def checkKMod (kA n rem : Nat) : Bool :=
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(pA.elem 97 && ((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) then true
    else
      (chooseList poolD kD).all fun pD =>
        let a0 := countBit pA 0 + countBit pD 0
        let a1 := countBit pA 1 + countBit pD 1
        let a2 := countBit pA 2 + countBit pD 2
        let a3 := countBit pA 3 + countBit pD 3
        let a4 := countBit pA 4 + countBit pD 4
        if !(a0 ≤ 3 && a1 ≤ 3 && a2 ≤ 3 && a3 ≤ 4 && a4 ≤ 4) then true
        else
          let r0 := 3 - a0
          let r1 := 3 - a1
          let r2 := 3 - a2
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
private theorem checkK_3_0 : checkKMod 3 2 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_3_1 : checkKMod 3 2 1 = true := by decide +kernel

private theorem checkK_3 : checkK 3 = true := by
  unfold checkK
  dsimp only
  rw [List.all_eq_true]
  intro pA hpA
  split_ifs with hfA
  · rfl
  · rw [List.all_eq_true]
    intro pD hpD
    split_ifs with hle
    · rfl
    · refine all_of_mod _ _ 2 (by omega) fun r hr => ?_
      have hk : checkKMod 3 2 r = true := by
        interval_cases r
        · exact checkK_3_0
        · exact checkK_3_1
      unfold checkKMod at hk
      dsimp only at hk
      have h1 := List.all_eq_true.mp hk pA hpA
      simp only [hfA] at h1
      have h2 := List.all_eq_true.mp h1 pD hpD
      simp only [hle] at h2
      exact h2

set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (pA.elem 97 && ((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA - 1) (_hfD : (true) = true)
    (hY : pY.Sublist poolY) (hlY : pY.length = 5 - kA)
    (hZ : pZ.Sublist poolZ) (hlZ : pZ.length = 5 - kA)
    (hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 3)
    (hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 3)
    (hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 3)
    (hd3 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = 4)
    (hd4 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = 4) :
    Impossible (canonPack (pA ++ pD ++ pY ++ pZ)).2 := by
  unfold checkK at hok
  dsimp only at hok
  have h1 := List.all_eq_true.mp hok pA (mem_chooseList hA hlA)
  simp only [hfA, Bool.not_true, Bool.false_eq_true, ite_false] at h1
  have h2 := List.all_eq_true.mp h1 pD (mem_chooseList hD hlD)
  have hle1 : (countBit pA 0 + countBit pD 0 ≤ 3 &&
               countBit pA 1 + countBit pD 1 ≤ 3 &&
               countBit pA 2 + countBit pD 2 ≤ 3 &&
               countBit pA 3 + countBit pD 3 ≤ 4 &&
               countBit pA 4 + countBit pD 4 ≤ 4) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle1, Bool.not_true, Bool.false_eq_true, ite_false] at h2
  have h3 := List.all_eq_true.mp h2 pY (mem_chooseList hY hlY)
  unfold checkYStep at h3
  dsimp only at h3
  have hle2 : (countBit pY 0 ≤ 3 - (countBit pA 0 + countBit pD 0) &&
               countBit pY 1 ≤ 3 - (countBit pA 1 + countBit pD 1) &&
               countBit pY 2 ≤ 3 - (countBit pA 2 + countBit pD 2) &&
               countBit pY 3 ≤ 4 - (countBit pA 3 + countBit pD 3) &&
               countBit pY 4 ≤ 4 - (countBit pA 4 + countBit pD 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle2, Bool.not_true, Bool.false_eq_true, ite_false] at h3
  have hz_mem : pZ ∈ genSubsets poolZ (5 - kA)
      (3 - (countBit pA 0 + countBit pD 0) - countBit pY 0)
      (3 - (countBit pA 1 + countBit pD 1) - countBit pY 1)
      (3 - (countBit pA 2 + countBit pD 2) - countBit pY 2)
      (4 - (countBit pA 3 + countBit pD 3) - countBit pY 3)
      (4 - (countBit pA 4 + countBit pD 4) - countBit pY 4) :=
    mem_genSubsets hZ hlZ (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 := List.all_eq_true.mp h3 pZ hz_mem
  unfold checkTuple at h4
  exact SetTree.mem_all certTree_all h4

private lemma base12_in_target (k : Nat) (hk : k < 4) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base12, ofMask m ∈
      (insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {1, 3}, {2, 4}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))) := by decide +kernel
  have hp_inv : ∀ j : Fin 4, ∀ x ∈ pMasks,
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
    (hAD : A.card = D.card + 1)
    (hYcard : Y.card = 5 - A.card)
    (hZcard : Z.card = 5 - A.card)
    (hTcard : (A ∪ D ∪ Y ∪ Z).card = 9)
    (hdeg : ∀ a : Fin 7, (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => a ∈ p)).card +
      ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card = 5)
    (hsubP : ∀ t ∈ A ∪ D ∪ Y ∪ Z, (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {1, 3}, {2, 4}} ∪ (A ∪ D ∪ Y ∪ Z)), ∃ i, L i = r))
    (hkA : checkK A.card = true)
    (hfilt : ((filterPool poolA A).elem 97 && (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112))) = true)
    (hfiltD : (true) = true) : False := by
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
        (fun t => (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) =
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
  have hPdeg0 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg1 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg2 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg3 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg4 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 3 := by
    have h1 := hdeg 0; rw [hPdeg0] at h1
    have h2 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0
    omega
  have hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 3 := by
    have h1 := hdeg 1; rw [hPdeg1] at h1
    have h2 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (1 : Fin 7) ∈ t)).card := hdeg_split 1
    omega
  have hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 3 := by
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
  have hlD' : pD.length = A.card - 1 := by omega
  have hlY' : pY.length = 5 - A.card := by omega
  have hlZ' : pZ.length = 5 - A.card := by omega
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
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp (mem_sortNat.mp h2)
      rw [permMaskFast_eq k hk x]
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
      rw [permMaskFast_eq k hk x, permMaskFast_eq k hk y] at heq
      have h1 := ofMask_permMask (symPerm k) x
      have h2 := ofMask_permMask (symPerm k) y
      rw [heq] at h1
      have h3 : ofMask x = ofMask y := Finset.map_injective (symPerm k).toEmbedding (h1.symm.trans h2)
      exact ofMask_lt_inj (pools_card_three x (hts_sub.subset hx)).2 (pools_card_three y (hts_sub.subset hy)).2 h3
    · intro a ha b hb heq
      subst heq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_sortNat.mp hb)
      rw [permMaskFast_eq k hk x] at ha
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
      rw [← heq, permMaskFast_eq k hk x, ofMask_permMask]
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex _ hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h100 : ofMask 100 = ({2,5,6} : Finset (Fin 7)) := by decide +kernel
  have h104 : ofMask 104 = ({3,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = true := (elem_filterPool_A 97 (by decide)).mpr (h97.symm ▸ hbr.2.1)
  have hf1324 : (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112)) = true := by
    rcases hbr.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [(elem_filterPool_A 98 (by decide)).mpr (h98.symm ▸ ha), (elem_filterPool_A 104 (by decide)).mpr (h104.symm ▸ hb)]; rfl
    · rw [(elem_filterPool_A 100 (by decide)).mpr (h100.symm ▸ ha), (elem_filterPool_A 112 (by decide)).mpr (h112.symm ▸ hb)]; simp
  have hfilt : ((filterPool poolA A).elem 97 && (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112))) = true := by
    rw [hf0, hf1324]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hbr.1]; exact checkK_3) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 :=
  R38Unit21Proof.solve_all
