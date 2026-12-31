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
  (0x68c9862c370c8e1a2828283808080808080ff, 0x30302),
  (0x68c98634370c4e1a2828283808080808080ff, 0x704800a22016063c021000a258a05098a82c202c280124094500403800a0c005031ce0404545016428806818f00846c051f38101151400ea0847c10a9a824a824404a4822051300921a81278a018300a604124a001a0005129022675020c1d440440a207504055c0c20925000d000289481133b0107cc048a602840034005030005120111900e091884446014c0a99180288a101c0c4a0891b048088c80681801c0c088594202c018065000d00141800d060aa6060494c0601900a0c0a824454703c504842038020925000d000289025113d01820494c0140c180533e01211d410c504842038020925000d000289481133b01060ea0853504d3030262a0b54303c35045c1c031406003824014183402cc00e308f82153504b10888a8244440a2601244ad042980a1c02500750403a08841148038246805980a0611f042a6a0960451150488e068000a220252411028980490f00c05002610030a3a8081d0a219a8203e410180658a01811c4242521022165080b00751000d03000a2402c0c0111900a0c00286000a2200a123c0c00602182008c080c23c0a006060830302004140010500041400106),
  (0x68c98634370c8e192828283808080808080ff, 0x53504fd02061e822f03001808608023020308f0280074120c0c10606040321201d1000e8200503001032004140010500041400106),
  (0x68c98634370d0d192828283808080808080ff, 0x59442b00908a0284208a40522800b033450194009278042300908a0284208a401606006848a2646c02480242402914005819000d000d0900288809090400c2781800c04304011810184781400c0c10606040312201a8800d4100484801032004140010500041400106),
  (0x68c98634570c8d192828283808080808080ff, 0x149022c002c280130120a40a45004829010191e06000f12068140340821a040430308181810390401c0480312201a8800d4100484801032004140010500041400106),
  (0x68c9864c368c8e1a2828283808080808080ff, 0xf820),
  (0x68c9864c370c8e162828283808080808080ff, 0xf820),
  (0x68c9864c370d0d162828283808080808080ff, 0xf820),
  (0x68c9864c570c8d162828283808080808080ff, 0xf820),
  (0x68c9864c664c4e1a2828283808080808080ff, 0x312809c0424c02824c4060c1c2021148034180038c005090014450f8210018666a02189404e02126014126203018245195058da025802080503020092100490402327680333411004140010500041400106),
  (0x68c9864c668c8d192828283808080808080ff, 0x102c1006849091499040c681c0340c201904802c0c680c2780063e8103dc081ec104c59416c6820c8a08220d1580208401242009208046770105390100312201a8800d4100484801032004140010500041400106),
  (0x68c9864c670c4d162828283808080808080ff, 0x17c10825130148886c0228822601292088144c02480038c040e0920098c0282852420328605d02626a139924280e0c0038301348497208256822d8020d0a19681840442900706001b080018608868860c30401c4081c10c0c4a00988221a21830c00dc13000b1004c4081c1029140082c830312b60080201c0e860630702200e20084c8a2a1ae43036250104d21007060e0212c002c300a0920098c02482205101018806818221a21838200dc1020708038300109900d030048600030c012125802084012420092080465b0100014440180c004140010500041400106),
  (0x68c9864c670c8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c9864c670c8e132828283808080808080ff, 0x948844a406600160291880484cc002c300a0920098400c2b004100a0604012420092080461c4c0c0061801122004140010500041400106),
  (0x68c9864c670d0d132828283808080808080ff, 0x3504),
  (0x68c98654368c4e1a2828283808080808080ff, 0x30504),
  (0x68c98654368c8e192828283808080808080ff, 0x30504),
  (0x68c98654370c4e162828283808080808080ff, 0x30504),
  (0x68c98654370d0c962828283808080808080ff, 0x30504),
  (0x68c98654370d0e132828283808080808080ff, 0xe820),
  (0x68c98654564c4e1a2828283808080808080ff, 0x881448888c06091000c32a0425f80810442603050a800a45024240064200320080c400512a004962d0200226400512a00493e02141f2400c12406091550c0f2541146212a81090088c80061803824a201900a0c0050314d0a000f8100e488058180030c005112222329a04400512220510354100683144032014180050c00284802818a0049030488409200030c102424a504252808d4a004a504340a01a0410d0202004140010500041400106),
  (0x68c98654568c8d192828283808080808080ff, 0x98a08),
  (0x68c98654570c4d162828283808080808080ff, 0x12a410),
  (0x68c98654570c8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98654570c8e132828283808080808080ff, 0x2894805818400c242452012d20090986d022574100bd08492c26d08a04d5100406311514182888c004c114289091880fa200203223e0844ea0a0d5020160600d8480909801432028a20201c214c2792a08d70101b40895d0402f42132a821b409006e0403612011190bd015a0480450a21144603150818888808e005430012130028640514401119010190100e02f821281212ca8244ba0bae80038981fb80065e803ec04100c86006c080506000512d72004b104040908d0280681043408080061801122004140010500041400106),
  (0x68c98654570d0d132828283808080808080ff, 0x3504)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26550000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x68c98654664c4e192828283808080808080ff, 0x136486801240c1240609131280a80124c02821820600b03000a25fa0019da00881243f01032b4111d282ee9002748080321201d1000e8200503001032004140010500041400106),
  (0x68c98654668c4d192828283808080808080ff, 0x12c91c811401904402c0c00d09022120080c4cc24018206032880194100312201a8800d4100484801032004140010500041400106),
  (0x68c98654670c4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98654670c4e132828283808080808080ff, 0x480b2c5404340e03601099040ca0049316c018a604d0308d80480842cac21458a018d80483c4214d2a09f02806250450024b601080d50460141346412801258a8086818462806210160210b2c5018628061a0700210b208dc0300a0bf01032e411011190ed01472a0bba4009d2081c460c1d4100c03200c86006c098048404a48046260300c809299080b04047002a180100e004a48020317e02051f04286e0918e8203f8001f84002f080111900b0300321801b026250450024b60109b0090f4048b1280b60121b0084084520806480360400a22f8041340c0bf01038e409c54044202c01d4100c0320038c140d092009833822074110ae0979848120450601240129218909140092100c9012920100e000718042320422911889a0ea0807411639104e26069004c02031006c098941140092100c9001c600360486e0907e103121829802484c4d5443202a182408a01038248026012922980848ec09f814003a8800446486e0907e1000b03001445ae401dd2006a904360808c02820028925a82442165c0218054300201c0080c58ea000751003e091151400c032c5404581412c082402c0c011197a8047548218a03000c86006c08118980c032028320842c805e11200c4a0049202380150c0080700111900b0300321801b0238981c41132401894009280068001c6080184513134802602a1208018520450f81400c741115140119840198900b0300321801b02c541058044800e31aa410a00496c10118050400512f6020994c0d89410040626012423e085a0610440a226c1183f081200994c042a405103a8201a848c0aa00111903f0800581800a2227c10a5a82400e30c4a08d7200d14c0fa1503ba400d52087c0a0189501b0404100c9001448c2546c4a40081c4012530e320a55904902280842c80321898c0ca60216c1010058180051238851814510881449004c6642283a881894800514422051040e0920098400c2158198201c1890c1b00900710902a1800a0c80ea20664229c4c0f990805530262520110288207049004c0203113e08589481ec04117c10994c0d8941001b0238a82e4a827150400370201b090a90cc044659280c0601962a0200321801b02002896c101280124c028208046439064201180d42426c11806c081f840440a2b00c16a90819d040c4a2030c528129208814520450a00293009200a284400c24802603544088144513132a98122a280207049004c020310cd440211481008ca00494ad0451f043ba400d52087c0a0360808c02820038c00a06000a240283047c02e00262101600d504011190350901a844440a260144300a08207100143200c86006c082011802830002890c1030108c800a220462603a823d8083e8441f4060ea91027482055302d8208001448207049004c200614811401c4240846400d81001448100e000a22020310ca28120098328840312c01292088144c024890228300b03e0501b0084601410466100321801b020038c0c10304090802818080460812400061801122004140010500041400106),
  (0x68c98654670d0c932828283808080808080ff, 0xa9425d820803a088211481008c4a40600a848036040fc2023911d188481d4400fc200804625203001445d4281d8202300a0ac0284400c202430630120d6045420a2a00496c101046144c0282100c908124040908633031820600d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98654964c4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c98654968c4d162828283808080808080ff, 0x2408a030182200e2081211001901009266500006c0812098088480203133090060a203050406504032088014440180c004140010500041400106),
  (0x68c98654968c8c962828283808080808080ff, 0xd820),
  (0x68c98654968c8e132828283808080808080ff, 0xb2431720a28e80cd35410701420761048114180484051440502c022120144a4040642d9019c4c0cb26061b213064120088c8058183041232c82995411914118a808a80090064300360402830182880c14100061801122004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26505000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x68c98654970d0b132828283808080808080ff, 0x43608f4011998a104c50906684d1d412337002698183d4110911150090080493c0e01e260255303531849c4c0c603041009218209289437708228670994218040248409098c840c6410134c0c1ea0884888a80480c10484090810092b80c07e020419060305101828200c43003604038220051100a0300061801122004140010500041400106),
  (0x68c98664364c4e1a2828283808080808080ff, 0xc1604006400a0c0100c8040628e89046541340111dc0219002c28016180504228a02006108a22033a0a4854d2a981854c4c066240071800289054c8c1f4405c1040522c00d060044640a44c04a2200288a880640c144a00290088c8068300340c00e06574082801240341801a06007032ba0418e0495350411028b4011054122601247381043f043ce0412e012035410182480625260124300908070480884ca201900d0600381955022c7024d0024a001a006258061a411028b40111ce0410bc11830510a8244c024804a2200e090100c800a220442601018981541400529002c28016180504228a02006108a22033a0a553030522c05c88c2a62603312060a2001c6000a241532307d100251101109800a22ae88057408001444007180028915048980490007182a0913009201288800a2204426020190080c40341801c1200a060050600030caa81100d030b01480030c2a0913009218048586052d0048300a21804848888c1144400288b9c0831f02140064200320080c5f8081ee040c3e0874011010184080c168a022800a40945000289002c9012888153232a091030493b8043200585002c300a0845140400c21144408a2202030810182242a6f3810433a0a553030522c05c88c2a62603312060a2001c6000a241532307d10025110110980030c00511574402ba04000a220038c001448006185412260124001c60a8244c024804a2200288811098080640203100d060070480281800a120050c3b80825c102004140010500041400106),
  (0x68c98664368c8d192828283808080808080ff, 0x4b092b40c0b401200030c1004c08026020308101829ba00ccd0462ea000312201a8800d4100484801032004140010500041400106),
  (0x68c98664370c4d162828283808080808080ff, 0x2521541113c0481a00c0d44102c5824a6a0a56303a3411cab043510203070800d84000c32ac20556022a601130092153413080e0d0060006c2000618101824006430053340120501441045800e0c0100e14009230b848084c800a24d53002a9814202c340121400921045800e0c0100e00071800d84000c3020304c0288a60302a2120a02894682383c11cab04351020307080018655840aac0445530200d81025130148894c060a6011300920080c495304a2019312821a0418d03025440c0aa0ceac205288301830645848806e0803830010990090c00061802424183880c1c20411600383001099001c6000a25520a2d00240822c0148a1000d001c18150489a0681a0048a00490822c0148a1000d001c18001c63e4102a5a092b181814d2009490440a2601243a2822101c1000d0101496801228012550504681845301802f046d0340029a4012922980c0440a260124750c05aa60000718a0049541412980c0c0248ab08160113000a2513505f4022d0024b40090202920038c080a49528185530207c11601130128980a4440028906d417c0500a9a09d4440010189a060400718d0048006c20048480030c080c168022004860024240028900d030014440180c004140010500041400106),
  (0x68c98664370c8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98664370c8e132828283808080808080ff, 0x212232801240190c00d8100a0c30ca132a030681a0340c0805060aa8201145004428b40180aa820a02a85404481d8400c45002426014512800a40c4240038c00a06290065a00486012468103340090c0248280a110030b401114005260121010193dc0036a0120761000b03001445ee001b500903b0800581801b020028968103000a25080b0b01486802200360400a22a0049300a084052410182080c26aa00354020aa8082a8821544080061801122004140010500041400106),
  (0x68c98664370d0d132828283808080808080ff, 0x3504),
  (0x68c98664570c8d132828283808080808080ff, 0x3504),
  (0x68c98664664c4d192828283808080808080ff, 0xf12001a8800d4100484801032004140010500041400106),
  (0x68c98664670c4d132828283808080808080ff, 0x3504),
  (0x68c98664670c8c932828283808080808080ff, 0x1290492ac11f00416c12008670602a18084520402334012015d0507a800028881e840304181820600d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98664964c4d162828283808080808080ff, 0x1f0080),
  (0x68c98664968c8d132828283808080808080ff, 0x3504),
  (0x68c98664970c8b132828283808080808080ff, 0x1f0080),
  (0x68c98664a64c4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26460000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x68c98664a64c4e132828283808080808080ff, 0xb320ba2808a00290674141b6000190c00d8100b0300446400a220cc529102898049144032d00240c229007c10037082298983154088144c02480038c006c0801444400c2fc04096641400e30c4a08b01096e900360821e0280d8202300a091d412a6a080ca86914c4c886a6ba80860124006c080144432c081820c29a82060818005120fc10806c0800a24400c24006444114100190400c2882281660946083059504625206c021080185a0088d002450014980490c024204426461093c05000c55022051300b018050433822d002821e8254d4100c3480ca86914c4c00e30178230dc12c41141804900051200d81020190014440884c02031022130014440806402031034503e8103a00889b0098d884e748219a404535042222936082020292d8202780a0180504304180038c00a06000a240283000a1908026044160a890ddd0404e904004464aa80c06d800064300360402830002896c1013c0501a009060141080a482092010484068820340880061801122004140010500041400106),
  (0x68c98664a68c4d132828283808080808080ff, 0x3504),
  (0x68c98664a68c8c932828283808080808080ff, 0x964460c80c005114510922ca20950a5d820804c28840525b0404f0140300a081a218888a000d8404c28b40120c02821014904064840130104900824214cc0caea00571021820c00d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98664a70c4b132828283808080808080ff, 0xaca024a2061510300c0320038c461092a03083041808242080a4bf000ac4a08228c1300a0980510ba808a88510ca2800a2840a44c8c212441112a214407340031a4441110094851b40522051300a0a98044ba808a885146109298045a0048194500145080c691104440252411028980505a0088a88516801204116010192182060350900a288440a2d004844111180504202920824804121180580c0248a603006d417c0500c02484006453010819424104846014453008b40110aaa09fc04080c43003604038220051100a0300061801122004140010500041400106),
  (0x68c9868c364b0e1a2828283808080808080ff, 0x34c908044c80286008064340b01e041388501840c04204c00a062801258408860144300a0860244200a2080c17e02051d4120f8083c08103f0001f0400f410004140010500041400106),
  (0x68c9868c368a8e1a2828283808080808080ff, 0x5501406160400a22c540445141041504200a28006800288800a254005200e0600f08007808044501858162a021d0481544108a282151410c00c54005201e1000b030038180445004430022123150114005218581411242001a18a0483003150014800a25ce041aa02802218062a0860062a0029022180088a0044448ba08d510438c822a8a207410155120288a20300a42a288151410d0444888881055000288800e30200a200289000c30602440341801c1200a06002848028301054100288b0511114504a0049082a0801445828888a28203c0c280124028300140c03c091111100f820822480c048802848200a2080c1040611d1400a8a08004140010500041400106),
  (0x68c9868c37098e1a2828283808080808080ff, 0x180098020260201c3981832b41155818aaa883089112b031fa04080144801444d428000899001c600144400512c004c300908150c003418040383009090019008070020266ac046568232b031fa040b50a01081181018410051350c00a86040fc00014180050c01f0400f410004140010500041400106),
  (0x68c9868c370a8e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c9868c370b0d162828283808080808080ff, 0x128980c84804038032062d0045c4280c2060610221805102b12506509032063884055048470501340c0800a24177010ab848c9410626083108c0ba829d0c0e900c568012940190c844a500c5840480642402e180190a050142c20602ae0852b412956090ab848201c308091080b00640c0aa0cca02840c848400640c4c2064064318a03a18189a84fd80808c88806a060aa0cc00e30300a400d84000c3060244101841005100d0302ac1a301220640c0084c8068180243000186009090626040f82007a0803b040014440180c004140010500041400106),
  (0x68c9868c370c8e0e2828283808080808080ff, 0x256034225300380c0140c5a008b2a01a0030cfe000fb80079a0838f04057c00fc0a0580510c02821809108028820305f4081f6020aba0850f4138f800c7a0003e020e82040f4200761003d04000a240140c004140010500041400106),
  (0x68c9868c370d0d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c9868c564a8e1a2828283808080808080ff, 0xd404),
  (0x68c9868c570a8d162828283808080808080ff, 0xe410),
  (0x68c9868c570c8d0e2828283808080808080ff, 0x1c8400140c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26190000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x68c9868c662a8e1a2828283808080808080ff, 0x802881a248680828224800e0900164800a2200186300a2002848200a20804643d04575402b2a098ba083a2801d040468022004140010500041400106),
  (0x68c9868c664a4e1a2828283808080808080ff, 0x1040920804600a0601109944042a20094ee005770032f401005114bc0845f0431f401f8140aea807f0103ec0411dc10c3d045654120d504004140010500041400106),
  (0x68c9868c664a8e192828283808080808080ff, 0x802898051161022001867c0a0575403f8081ee020c3d045654121e505cf2004790101aa080321201d1000e8200503001032004140010500041400106),
  (0x68c9868c664b0d192828283808080808080ff, 0x80184080640202c041260401441008c4c40600686003424400c20403201016020930200a20804626203001445fc001e6820c7d007f0103dc0410160c0ae4861e8220312201a8800d4100484801032004140010500041400106),
  (0x68c9868c668a8d192828283808080808080ff, 0xb060058180886001606022180088a0044440b286ff0007f0403f8081ee020ba2801514100312201a8800d4100484801032004140010500041400106),
  (0x68c9868c6708ce1a2828283808080808080ff, 0x200a260144300920c82446412260144300a08207100030c020a220032002848200a2080467f0007e8403f4081f6020aca825a860054302004140010500041400106),
  (0x68c9868c67098d192828283808080808080ff, 0x1c818690226a180350821280180312201a8800d4100484801032004140010500041400106),
  (0x68c9868c670a4d162828283808080808080ff, 0x200a210541080288201196c04018d800c6820014440180c004140010500041400106),
  (0x68c9868c670a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c9868c670a8e132828283808080808080ff, 0x40144103881005104023167402b2a0918d800c4c080061801122004140010500041400106),
  (0x68c9868c670b0d132828283808080808080ff, 0x3504),
  (0x68c9868c670c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c9868c670c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c9868c670c8d0d2828283808080808080ff, 0x75301fa040fc4207d8082b1a0938981bd2801e86000e420072080390100061801212004140010500041400106),
  (0x68c9868c96498e1a2828283808080808080ff, 0x200a2e80441a0488622452b821c3504c354171f0011341318a8100144857046a6a09040b1300a22a01214005228029382808120e008162601213108339c0820404c340910ca8080226400a2200289000c30644251b41107a0800d0622e82231122002890ae08c1e8200341800a120050c0190191741118891001448570460f4100640600d06005030014240141803f0001f0400f404004140010500041400106),
  (0x68c9868c964a8e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c9868c964b0d162828283808080808080ff, 0x15709158929c8c0c64a08600626a104610140130c00806406b84350821805116a1029d0814aa08f009191641315c11fa02165604a743032a109006c200061832122ea10008028ba8101d40406a10103f000068180242407c1003d010014440180c004140010500041400106),
  (0x68c9868c968a8d162828283808080808080ff, 0x207a2457046a8a02192811801884150460062400641c8c0dd0501d028060144130d0e089215009018509140148600640071851e40a27824f06060934800d84000c30d424772480192c01c8c0d8049081e89192811a090980490c0288300310ae08d51404888882a384018190036100030ce8044540301d048154500aa2081514118051060062400640802880681803c2001e080111119a41206064190910084c88aa1bec04123a82ba0902a8a01544102a2821801880784003c1001a06011110110c008848745002a2820014440180c004140010500041400106),
  (0x68c9868c968c8d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c9868c97098d162828283808080808080ff, 0x7f0004550660383001099479044642452b82100d84236824f06061a613fc1000c940800a258440c7c101000c320ea0a2b82301a067f00063c823075050ab068ae08c64a082a8338a3060c848806e08038300109900d030048600030c012125e0202f00040fc0007c1003d010014440180c004140010500041400106),
  (0x68c9868c970c8b0e2828283808080808080ff, 0x10c1180f44060121080289001900c460342917402201f0106412201c0c604130443180f44040064031182d88400161210051604233a011002b0845d049e0c0ff0400f8202001867f0004f0045cd04157c00fb01055d04378080bc00103d0801d8400f4040051100a03000a240140c004140010500041400106),
  (0x68c9868ca62a8e162828283808080808080ff, 0x114410),
  (0x68c9868ca62b0d162828283808080808080ff, 0x300a2180490800c804031300a2000a2410484100512b68051b412a8a02345011a0088014440180c004140010500041400106),
  (0x68c9868ca6494e1a2828283808080808080ff, 0x50c002848200a2340914848cc070480340c0160648c84e208a1f0281b218182511000619ee001df000eec0075d0033b401621402ba80420921f8081f6020c6504232808e4a005250431090188410c4202004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26325000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x68c9868ca6498e192828283808080808080ff, 0x584088d0244c028810544041243f0103dc0418ba08879414d26079e4008f208479012f22007910207602032090190180321201d1000e8200503001032004140010500041400106),
  (0x68c9868ca64a4e162828283808080808080ff, 0x1be001),
  (0x68c9868ca64b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c9868ca64b0e132828283808080808080ff, 0x12288f91014204c033180158c00ec08105441801888018404058ef000ef8005805100143200c86006c080506000512601410846084014410490fc040f701051d4139e4008f2081a44080061801122004140010500041400106),
  (0x68c9868ca64c4e0e2828283808080808080ff, 0x18051010490fc040fb01055d0428ba09cda0046d041c9400e42023608119008800a240140c004140010500041400106),
  (0x68c9868ca688ce1a2828283808080808080ff, 0x15d052a28164023228a0940052188190442c32011914504a002900a0c00061802818361813a08091111110450022290014484014435905188190442c320118e82028a282222222208a14005202229001448401440283000a1800509002848200a20824804121041504200a2020a200288808284200a2400647f0007d8403f4081044247b0105d1400a8a08004140010500041400106),
  (0x68c9868ca6898d192828283808080808080ff, 0xae0613490954d040a8c3068242300310221812d0191045001606022180124a40404c55c10a3a824e26066930354510251031d040401a12005110320302ca1ae8a00545040cd400662400312201a8800d4100484801032004140010500041400106),
  (0x68c9868ca68a4d162828283808080808080ff, 0x454200289041210080a420a8240064011508080a4800c80028904121040145fc001fa040fb080011091ec040745002a2820014440180c004140010500041400106),
  (0x68c9868ca68a8c962828283808080808080ff, 0x114410),
  (0x68c9868ca68a8e132828283808080808080ff, 0x114410),
  (0x68c9868ca68b0d132828283808080808080ff, 0x3504),
  (0x68c9868ca68c4d0e2828283808080808080ff, 0xaca00),
  (0x68c9868ca68c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c9868ca68c8d0d2828283808080808080ff, 0x56d00fd0207e210208848f6020fa48022c82116404745002a28200061801212004140010500041400106),
  (0x68c9868ca708ce162828283808080808080ff, 0x1fc001),
  (0x68c9868ca7094d162828283808080808080ff, 0x11a410),
  (0x68c9868ca7098c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c9868ca7098e132828283808080808080ff, 0x2ca2006430036040807001418658826288181550d38981b0090800a24043480403800a0c000a24c024202026778007740233a411df000c7d007f0103dc041cf2004790400061801122004140010500041400106),
  (0x68c9868ca70b0b132828283808080808080ff, 0x4b5048ee084415059008cc20446100601903184048400641003084014410484a80c800144bb80235c41170501082a0aa0308ab821f80c0de4400190a096a091dc10e32103f8003f8081ee02080c43003604038220051100a0300061801122004140010500041400106),
  (0x68c9868ca70c4b0e2828283808080808080ff, 0x200a2601442ba807f0102ae821b6020292808c9404640220051100a03000a240140c004140010500041400106),
  (0x68c9868ca70c8b0d2828283808080808080ff, 0x1f9001),
  (0x68c9868ca70d098e2828283808080808080ff, 0x1a00c98049020aa000b0904423020908200a2400640301600521802b02040380320c0cc6049104c721017f0007f0103cd0419ca08812123d8080e4a00192820c940949410024320018600848800a240140c004140010500041400106),
  (0x68c9868cc648ce1a2828283808080808080ff, 0xd504),
  (0x68c9868cc6498d192828283808080808080ff, 0x54618064120068600342529122621843408600343149412b08094510601904800a220160c0ae486a6822d4a09349819a04881c8180312201a8800d4100484801032004140010500041400106),
  (0x68c9868cc64a4d162828283808080808080ff, 0xb201164022180510800c815419824130070600340c01218040260080a4800c8100517f00056b403ec04158d04bd2803a8401d4080ea020039410014440180c004140010500041400106),
  (0x68c9868cc64a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c9868cc64a8e132828283808080808080ff, 0xd504),
  (0x68c9868cc64b0d132828283808080808080ff, 0x3504),
  (0x68c9868cc64c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c9868cc68a8d132828283808080808080ff, 0x3504),
  (0x68c9868cc708cd162828283808080808080ff, 0x1078801212000c30c82459008860144200322d0045900886014401050900190200a2978108be087f8002bb801e81402e6807d80823b82158d04fe0200014440180c004140010500041400106),
  (0x68c9868cc7098d132828283808080808080ff, 0x3504),
  (0x68c9868cc70a8b132828283808080808080ff, 0x2c28440e40c60141082a084230568022c8044300a22d0045900886014408028bf8003d028006a822ea807b8082b2a09fc04000c43003604038220051100a0300061801122004140010500041400106),
  (0x68c9868cc70c898e2828283808080808080ff, 0x10051640223dc002ee801e6820abe005dc202ae82143a82a1c435cc600e2302330c0640243f8003ec041fc04019840818860024320018600848800a240140c004140010500041400106),
  (0x68c98694364b0e192828283808080808080ff, 0x4d1234204c00b031805103012410052040612801240030cc200c2a2093f20033b40197a00fe02061e823395003ca801e041062a080321201d1000e8200503001032004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25380000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x68c98694368a4e1a2828283808080808080ff, 0x31504),
  (0x68c98694368a8e192828283808080808080ff, 0x584802c0c01606022180110917d001d7800dbc0066e8032f401fa040811143d8083274119aa801d540062a080321201d1000e8200503001032004140010500041400106),
  (0x68c98694368b0d192828283808080808080ff, 0x32504),
  (0x68c9869437094e1a2828283808080808080ff, 0x31504),
  (0x68c9869437098e192828283808080808080ff, 0x1d018090521005210030808098a480cf8840cbd00420305f4081f6020cad0475d001ae4006a180150c0862a080321201d1000e8200503001032004140010500041400106),
  (0x68c98694370a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c98694370b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98694370b0e132828283808080808080ff, 0x31104),
  (0x68c98694370c4e0e2828283808080808080ff, 0xd180603a0880948400a22a00291d041180490c02420602901018bd8082ae82151d04eae003568012b41055c041d040800a240140c004140010500041400106),
  (0x68c98694370c8e0d2828283808080808080ff, 0x3a08),
  (0x68c98694370d0c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98694370d0d0d2828283808080808080ff, 0x32504),
  (0x68c98694564a4e1a2828283808080808080ff, 0x699050089900d0600286068124a202100a062880240030c94a02750803a8101d404006a82340a01a0410d0202004140010500041400106),
  (0x68c98694564a8e192828283808080808080ff, 0x12f401),
  (0x68c98694564b0d192828283808080808080ff, 0x15424b8401895a801ac480006192a40434092750803a8101d404068140340821a04040312201a8800d4100484801032004140010500041400106),
  (0x68c98694568a8d192828283808080808080ff, 0x98a08),
  (0x68c986945708ce1a2828283808080808080ff, 0x54302),
  (0x68c9869457098d192828283808080808080ff, 0xd09002889490180404c04829638143d8082ab82187a08eba0001c830ae820d72004a9041a86005430268140340821a04040312201a8800d4100484801032004140010500041400106),
  (0x68c98694570a4d162828283808080808080ff, 0x6b06039412541414c06001b82086280211440030c5082651010a548080e41254e041ae08463410201a22a98198c68533413621a03589098d41553c020ca1210c502158341c82422484060194a9012880252a0a001b8200e0c0042640030c1005200d032548412a410ea100750203a8080d028068104340808014440180c004140010500041400106),
  (0x68c98694570a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98694570a8e132828283808080808080ff, 0x2f405011191a60941c83065504a81094b10101aa083b42119e10240920188600143204038011143d808231b0018c820064300360402830002896b900258820d0280681043408080061801122004140010500041400106),
  (0x68c98694570b0d132828283808080808080ff, 0x3504),
  (0x68c98694570c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c98694570c8c8e2828283808080808080ff, 0x12f401),
  (0x68c98694570c8d0d2828283808080808080ff, 0x12e400),
  (0x68c98694664a4e192828283808080808080ff, 0x3084253a4043c48203544000e3000512001861a049188424b8804196020c2090610180321201d1000e8200503001032004140010500041400106),
  (0x68c98694668a4d192828283808080808080ff, 0x8a8401a12022a100288808a8802c180443018648e880a030824016060068480144408848020297e0204648180312201a8800d4100484801032004140010500041400106),
  (0x68c986946708ce192828283808080808080ff, 0x1a608c00a24201a220061080290da04409052fe000fb40065e803f408135c10a4a83580484041426a120300923d80832b41132981db5001a860054302196020c2090610180321201d1000e8200503001032004140010500041400106),
  (0x68c9869467094d192828283808080808080ff, 0x684801444308240824c0402300342400a22184120412628214540092020a624013080184442820018608068b00130200a495208350c00a86043240c62120310821884040312201a8800d4100484801032004140010500041400106),
  (0x68c98694670a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98694670a4e132828283808080808080ff, 0x18c8200a0c3208198044c8204911024808aa0045440198932213488124045440198902119018064080700141800a063988838e4412a9818c4c0861140103824802651010b5c8030f411c7208ee900180504200a44318ca0238180581000d0081c1240130150c004544a202150024a08125aac005d6006c920180504308241005200a060044642bc2101f0400b0300144493a09108516410311889a0c0320111900a0c1011c1440c060160400341001918044c8204911024808a89cc441c7220954c0c62604308a010851040e092009944042d7200e3904774800c02820804600a0c00503000a2218c8200a0c00503000a22184060014480061801122004140010500041400106),
  (0x68c98694670b0c932828283808080808080ff, 0x1420a2a00496101212009804058c206061024128818c028210052040e228414590444ca2406410338850044292c206061024128818c02820804600d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98694670c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98694670c4d0d2828283808080808080ff, 0x3da003ec041e68204a90400061801212004140010500041400106),
  (0x68c98694670c8c8d2828283808080808080ff, 0x4064c002c500248c8248c028232091009493dc003f4081f6020db900169008308241840600e8200644400b24005110080c80061801212004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26370000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x68c98694964a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c98694964b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98694964b0e132828283808080808080ff, 0x186808005110201930809150090a80091a4413a8401d4080ea0200c54100061801122004140010500041400106),
  (0x68c98694964c4e0e2828283808080808080ff, 0x4a1093a05001138801d84300a20401480223201c0600a0c0006186c1200203140034020124200a401c0600a06006861ee001f8840ecc2055f0033b401fa040fb01055d04333411d5c006ad00000a240140c004140010500041400106),
  (0x68c986949688ce1a2828283808080808080ff, 0xaaa09601212a2030ea2040341855504b00909510187510201a0c0050c002848c8a08a22225401419140401c0c008990050c000a258005801a0c322820a8a040051264501340848028480030c621817b0016da00b6d00501a0c322822a01815005019c90628120028600030c01c124b5014014458a808a80092aa82580484a880c04430000c30110905450201a0c00e032da00b2d4050051162a02191411500c0880291401480828404144681093009200144408848020a230090955412c43025440600a0c00286002818fe000fc82066e803f4081f6020ccd0466aa0031504004140010500041400106),
  (0x68c9869496898d192828283808080808080ff, 0x33500),
  (0x68c98694968a4d162828283808080808080ff, 0x784114750261e813e4822cae083468082b82344f0480f040110c00405219091000c32440c8088600202960113064a040340c1909100d030048600030c012122a608153011d42006a1010c9412a8101540408a009150048014440180c004140010500041400106),
  (0x68c98694968a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98694968a8e132828283808080808080ff, 0x751021044654020aa00258a80800c86006c0805060aaa0938981b0090800a25ee001df000ed90066e80237501fa040811143d8083364113aa800c54100061801122004140010500041400106),
  (0x68c98694968b0d132828283808080808080ff, 0x3504),
  (0x68c98694968c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c98694968c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98694968c8d0d2828283808080808080ff, 0x46c04d590092e8200109908921002c18017020121853410d4910888888a8021200320110902088c005117b0106a010550012932022b2083a2401d1080689010c94100061801212004140010500041400106),
  (0x68c986949708ce162828283808080808080ff, 0x1fc001),
  (0x68c9869497094d162828283808080808080ff, 0x3284a500c8325025082600dc12540c00383050832250860a84241009210052730181420c8942182a1090201c3f8003fa001fc040a56826f48017a02001a064a908254821d4200ea04075010064a08c424062104310808014440180c004140010500041400106),
  (0x68c9869497098c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c9869497098e132828283808080808080ff, 0x10d20080980807001418080293a0501d020200d8100288800a25ee00197a00ee8085570423b8211da108fd0045f803f8081f60208be08674823ae800d72000c54100061801122004140010500041400106),
  (0x68c98694970b0b132828283808080808080ff, 0x641808029020b20005120641808029020125fc001fc040f50803a8101d404018a8200c43003604038220051100a0300061801122004140010500041400106),
  (0x68c98694970c4b0e2828283808080808080ff, 0x1fc001),
  (0x68c98694970c8b0d2828283808080808080ff, 0x200a400b06005c0a58840a6820e8900744201a2404018320051100a0300061801212004140010500041400106),
  (0x68c98694970d098e2828283808080808080ff, 0xd28060320c00560400a2288029140148b4844c024860121012120100e1ec04117c10ce50454b413ad80056c040c941064a04024320018600848800a240140c004140010500041400106),
  (0x68c98694a64c4e0d2828283808080808080ff, 0x3a08),
  (0x68c98694a688ce192828283808080808080ff, 0x92a8988228300a206084802c24044304003402092071981196020c4608650183282419406022180006180884888228010512001a010490100527b4006fa003f20819ba00fd0207d8083334119aa801d540062a080321201d1000e8200503001032004140010500041400106),
  (0x68c98694a6894d192828283808080808080ff, 0xca08),
  (0x68c98694a68a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98694a68a4e132828283808080808080ff, 0x31504),
  (0x68c98694a68b0c932828283808080808080ff, 0x31504),
  (0x68c98694a68c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98694a68c4d0d2828283808080808080ff, 0x32404),
  (0x68c98694a68c8c8d2828283808080808080ff, 0xc82494b0121928800144b11031365003b2804d101159040325040641200e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98694a7094c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98694a7094e132828283808080808080ff, 0x31504),
  (0x68c98694a70c4b0d2828283808080808080ff, 0x3d8082080700203173410270820018320051100a0300061801212004140010500041400106),
  (0x68c98694a70d098d2828283808080808080ff, 0x32504),
  (0x68c98694c64b0c932828283808080808080ff, 0x15092a2090d2049d42006a10465020328081140184a00c00d4100622400718002890080c80061801122004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25155000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x68c98694c64c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98694c64c4d0d2828283808080808080ff, 0x6c120689040304880061801212004140010500041400106),
  (0x68c98694c688cd192828283808080808080ff, 0xba808621810cb02064818231a08802c1106084034408848020a24003404014990088c800c4bc0845f0422f1219ba00cbd007f0103ec0411dc10ccd0464ea000312201a8800d4100484801032004140010500041400106),
  (0x68c98694c68a4d132828283808080808080ff, 0x3504),
  (0x68c98694c68a8c932828283808080808080ff, 0x17e001),
  (0x68c98694c708cc962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98694c708ce132828283808080808080ff, 0x30090800a2408070020a17b010565413ba4009d20866a003340209a808328821944080061801122004140010500041400106),
  (0x68c98694c7094d132828283808080808080ff, 0x3504),
  (0x68c98694c7098c932828283808080808080ff, 0x1fc001),
  (0x68c98694c70a4b132828283808080808080ff, 0x169024060190402628802590088601444e901288084c02822006101014820524200a4fe000fe0207a8401d4080ea02000c43003604038220051100a0300061801122004140010500041400106),
  (0x68c98694c70c498e2828283808080808080ff, 0x7a421c802400ac080144540052601243009080949006142020317b010563413b9800dca004e5040cc2080e422060192e6020cc204024320018600848800a240140c004140010500041400106),
  (0x68c98694c70c898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98695168a4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c98695168a8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98695168a8d0d2828283808080808080ff, 0x7b01079a082a9a09ec9004990424c808d8a004c5040c04880061801212004140010500041400106),
  (0x68c986951708ce0e2828283808080808080ff, 0x1fc001),
  (0x68c9869517094d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c9869517098c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c9869517098d0d2828283808080808080ff, 0xf6020f341061e822a5a09952080c04880061801212004140010500041400106),
  (0x68c98695170a4b0e2828283808080808080ff, 0x6a521a2048088230603403018408544161489805105c303ae00103148957010329201809100e0610a7100c032180c128c435a8606f03800158437080b021180ca12110464a1092b0045c4280a20601700895701030122601441e90840703144090a2021011508080a5440c02e011300a2040148100a201a12000c33f8003cd0415dc00fe0205750435c0400051100a03000a240140c004140010500041400106),
  (0x68c98695170a8b0d2828283808080808080ff, 0x3d8083cd0415d410a8e8246541032304962080ca48060244018320051100a0300061801212004140010500041400106),
  (0x68c98695170b098e2828283808080808080ff, 0x2a603019030c02886014123682456a0aad8089421850024824304100a28c019036030190c00290c0640c002888108c8400c208051029188100e184048fc0408c841064044024320018600848800a240140c004140010500041400106),
  (0x68c98695170c870d2828283808080808080ff, 0x1fc001),
  (0x68c986a4368a8d192828283808080808080ff, 0xa8808),
  (0x68c986a43708ce1a2828283808080808080ff, 0x54102),
  (0x68c986a437098d192828283808080808080ff, 0xa08510121900581801a18a0831350820a860940092c004c14050841110400c207206024148801840404cfe000fd080420305f4081f6020b50c00a86040312201a8800d4100484801032004140010500041400106),
  (0x68c986a4370a4d162828283808080808080ff, 0x154102d4044332507501104e813e6420539041c141144090a2028510048194240a06499248c512419228a01c180824962503251031280989b0098ba04c6942626a13f804282513008a8401c1808249625032501318044c05e2000fc00038318048c0720944d4165704144012022a2479040209240944c0442c55040b00898045440720901014a2892004052022a20328481c8240a0642b181b00a238848114490280a1030188080a40454406509039048140c85630360144340d032281a0e412a2021140508180c40a06402029282121a06080340c625a082e18008a8846833e6420539041c141144090a2028510049a06080370401c1800d03004860024246818155040b001300e510022a100d030170c180098200616c422626a0b1e41018d04510108a02840405240064006c20036041018400d84082280048480030c080c1082220014440180c004140010500041400106),
  (0x68c986a4370a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c986a4370a8e132828283808080808080ff, 0x251430188600fb008a28255040b001312a0301104c00bc2044130007180761055020928a1802c0c002891a6c04574425930306a82213434188600223201606411243e0503145102ac82d44c0fa860114504aa081520288d7042d51057050415141280124e0a08a004900a0c0050300190c00d810822800360420888080c204060b55000d0302554102aa0200061801122004140010500041400106),
  (0x68c986a4370b0d132828283808080808080ff, 0x3504),
  (0x68c986a4370c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c986a4370c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c986a4370c8d0d2828283808080808080ff, 0xf5201fa040fc4207d80820e420072080390100061801212004140010500041400106),
  (0x68c986a4570a8d132828283808080808080ff, 0x3504)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26190000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x68c986a46708cd192828283808080808080ff, 0x1e40d0482900b03003431410a26a104150c12800a580058220c110030841140169250824c002c90110b002c0c104440109300061861383d4048110608801841008c32981829143500a1a805005228010510082852b41100d0900288861018d43002a18103c4801e8200312201a8800d4100484801032004140010500041400106),
  (0x68c986a4670a4d132828283808080808080ff, 0x3504),
  (0x68c986a4670a8c932828283808080808080ff, 0x301313009200e0c43080c020a9030190014440c4240781125103180484602626012401c1886101800a220621201054928818c0242050290111400888831a080728800d4100622400718002890080c80061801122004140010500041400106),
  (0x68c986a4968a8d132828283808080808080ff, 0x3504),
  (0x68c986a49708cd162828283808080808080ff, 0x2d091300921804840383004038038488110b00a4501d40984161000a2550090080495e8045c141154180220c1029142a012150012220c2282120883041009240064622183110a0121a440064029142510a00071894418006c2153412175056e10180f04020b085c3038f202451410114a4800c8080491106101ca056a025bd008b00923500c1a8050040380291402ce0654502002890c2848c434608a5260124200320148a1288500038c4a20c228a0803c10082c2282120114a40e0620403820032034c271a4122a28108423000a2430a126e101806c20b8606a9a09fc100740a00006186a83139092859c0ce42475e40002d2400e0c00426456122601243009081f04444184a804800648800a24100921084600706020b08800c80442c0201c1410900b860504240201c0148a017505020a1010510ac244c024805228010930100e056122601240291400849808070020a201050806e0803830010990090c000618024240121800909000a240340c00d841106084114010092104444e9047f8003dc041fc040479040014440180c004140010500041400106),
  (0x68c986a497098d132828283808080808080ff, 0x3504),
  (0x68c986a4970a8b132828283808080808080ff, 0x20ca1ac024806218419434180c8f8a00ac0183828208038808070aa28055060228a21145040742841121020b0810582082c120032000a24400c2e7020c790449b087040c4200e200b060100e0005122006120032020b0830a12110466a2023448180051207418300a218050454182110462aa824aa6067920387a02e8903000a240e83060144300a08a83042208c55504954c0cf24065930306a8213610e0818950090200e200b060100e0800c800289041610614242208c08049200320100e00051220061041610088a0044442a981950608201242208c3c901964c0d55413f8200e81400c2848441480e818aa0c04514400888914504d4404082280201242088894418451413a05000d504601441e480ce26062983300289041610614242208c1044454020bf8003dc041fc04000c43003604038220051100a0300061801122004140010500041400106),
  (0x68c986a4970c898e2828283808080808080ff, 0x2d211300921804840c4241044454020a800a400a223f0109ba0879a0831945113a829c8c0c100e1b9011cca08abe007d80822f821d6c007e020018860024320018600848800a240140c004140010500041400106),
  (0x68c986a4a68a8c932828283808080808080ff, 0x114410),
  (0x68c986a4a708cc962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c986a4a708ce132828283808080808080ff, 0x80700403801051008284d51050111900b031c141054504a004900643003604104900141806c0cd28a180d03215819a55415c14114009215c11ee9000a8a080223201606041240050619a410002897f0007f400220888fc040f7010755000c4302554102aa0200061801122004140010500041400106),
  (0x68c986a4a7094d132828283808080808080ff, 0x3504),
  (0x68c986a4a7098c932828283808080808080ff, 0x1fc001),
  (0x68c986a4a70a4b132828283808080808080ff, 0xc7024a0032080184047488c21808829298061c42402a981c494340583045a1370504550602a8821145108a282510142a03098044c6012101151008a841019211046010148f2047ba0202e81171090180490553032e8812821210019002c300028900b06007c20c0282110466a2042a0308c4212c80466a2020209098e0490160c11684f50091ba00870504550602a88211451011052451412880a150184d44040412104114020888fd000ca903228a0988848a603015140a2882408070002890291323084879023504240ee08788480c02482a981d1010bf8003f8081ee02080c43003604038220051100a0300061801122004140010500041400106),
  (0x68c986a4a70c498e2828283808080808080ff, 0x1f88009c50025210070c0056040984c088460412101c848800c80423219088972019fc001fc800f31104dc8424670360144082221c8500c0282fc040aa682436a0bec0407250003908949410024320018600848800a240140c004140010500041400106),
  (0x68c986a4a70c898d2828283808080808080ff, 0x1f9001),
  (0x68c986a4c708cd132828283808080808080ff, 0x3504)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26730000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x68c986a51708cd0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x68c986a5170a898e2828283808080808080ff, 0x23e8051b422a5a0946d04919c0caca045a42206d0903940a089081ac23fc1007e0201e1400308220158108222020144f0280185100c282018860024320018600848800a240140c004140010500041400106),
  (0x68c986a52708cc8e2828283808080808080ff, 0x11f401),
  (0x68c986a52708cd0d2828283808080808080ff, 0x47d007b8083cd04187a08c690400061801212004140010500041400106),
  (0x68c986a5270a498e2828283808080808080ff, 0x1690901806544090400645101430013012184184120ca08b62111445026014461443280b040e504072121116083584ab981054418300a0861048100a446d0886f01580491445025042451020a88085440120051128686405219405820de0286d41573020a88305cc02300a091b422a0848a204151010a8802402b02dc8022a60318050489a1919a822a20602096002b08090512e602041140208883d410fe40071a822bb801fc0408ee08773000024320018600848800a240140c004140010500041400106),
  (0x68c986a5270a898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c986c43708ce162828283808080808080ff, 0x54102),
  (0x68c986c437094d162828283808080808080ff, 0x54302),
  (0x68c986c437098c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c986c437098e132828283808080808080ff, 0xaa8206a180150c080061801122004140010500041400106),
  (0x68c986c4370b0b132828283808080808080ff, 0x3c014a20898b401154141292225280a0b40115a004a50140204a4080c204060a5a822ab82115e10c4d416a2606ac8200640c001c6000a25280305920680144a50061c4240280a10c541180484a6a0956404610123580812c8105640800c43003604038220051100a0300061801122004140010500041400106),
  (0x68c986c4370c4b0e2828283808080808080ff, 0x3026905412260124750c04a824493a093a211644a218050528090080c120032009490ab80836011300920080c5d4241e61207d0806d8040305225440c340c100386054122c89064a00c007030017040018600d093f8003f108157c00fd02055d0436c0400051100a03000a240140c004140010500041400106),
  (0x68c986c4370c8b0d2828283808080808080ff, 0x750a0440161f1081f602083b0802ce0aae8209620870482250060018320051100a0300061801212004140010500041400106),
  (0x68c986c4370d098e2828283808080808080ff, 0xc2984e1443752821ac01057c008be08759001ac040681812b208250060024320018600848800a240140c004140010500041400106),
  (0x68c986c457098d132828283808080808080ff, 0x3504),
  (0x68c986c4570a8b132828283808080808080ff, 0x12c410),
  (0x68c986c4570c898e2828283808080808080ff, 0x6e4206810434080818860024320018600848800a240140c004140010500041400106),
  (0x68c986c467098c932828283808080808080ff, 0x6606028189804840404c619118af084aaa0a1550d0a686d0cc0f5102002a18015093aa083288111440cb50105a804128610543084a00600d4100622400718002890080c80061801122004140010500041400106),
  (0x68c986c4670a4b132828283808080808080ff, 0x84640038c00144a50121440c0200e210030820119f028132981aca827d8401c4240d44106a2042d80411250d34c11d11112580249284806509021190d3047444449600924a12008a880ca1204232011542880842bc210038c00144a500616c040b600800c43003604038220051100a0300061801122004140010500041400106),
  (0x68c986c4670c498e2828283808080808080ff, 0xc603001444204a4030a1100308080c4224a208a420802c020710200b0080465b010250060024320018600848800a240140c004140010500041400106),
  (0x68c986c4670c898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d1862c364b0e1a2828283808080808080ff, 0x30302),
  (0x70d1862c368a8e1a2828283808080808080ff, 0x30302),
  (0x70d1862c37098e1a2828283808080808080ff, 0x30302),
  (0x70d1862c370a8e162828283808080808080ff, 0x30302),
  (0x70d1862c370b0d162828283808080808080ff, 0x30302),
  (0x70d18634362b0e1a2828283808080808080ff, 0x24324a110b2a4060120288209243010c080c1502530080b008062b04a2122a0a9028858293ac0a052030020924101821004609b8264d4133190593c045604081c4240382400a1201113290085480220028963c0451e8220ea1097c00c3e0874f001a740053a0803a8206060830302004140010500041400106),
  (0x70d18634364b0e192828283808080808080ff, 0x100c804058e6820c3e0851e823ae800d72000c0c10606040321201d1000e8200503001032004140010500041400106),
  (0x70d18634368a4e1a2828283808080808080ff, 0x221801109086619300a6011d22111403010c10046210249408980454418e82219864c029804748844500c043040118840925022603884808aa0045440028914051020304007181004600144820308800d062028022120080a4038245130c80a0c10ec22aa60900a1202212188084c40120051163c0861f043af001d5c004ae0806060830302004140010500041400106),
  (0x70d18634368a8e192828283808080808080ff, 0x161200b030088a008848e68208c0c10606040321201d1000e8200503001032004140010500041400106),
  (0x70d18634368b0d192828283808080808080ff, 0x5540634104a800c52e808280a10320600889802c0c00d09022120080b1cd04006d040c0c10606040312201a8800d4100484801032004140010500041400106),
  (0x70d1863437094e1a2828283808080808080ff, 0x54302),
  (0x70d1863437098e192828283808080808080ff, 0x74300),
  (0x70d18634370a4e162828283808080808080ff, 0x1cc040),
  (0x70d18634370b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26280000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x70d18634370b0e132828283808080808080ff, 0x42a28310181880a0002890064302214410182a2c22a382431014149845b0c22140513c818209544c4050140513100c0a4448071090111308018471505b8c0200144aa220864a8944058390c22a22095102468282110a49488180051200d8100288980124110a2080c10802331d0018e040c70080c0430606040e8200740803a0200061801122004140010500041400106),
  (0x70d18634370c4e0e2828283808080808080ff, 0x31504),
  (0x70d18634370c8e0d2828283808080808080ff, 0x3a08),
  (0x70d18634370d0c8e2828283808080808080ff, 0x31504),
  (0x70d18634370d0d0d2828283808080808080ff, 0x6060801212004140010500041400106),
  (0x70d1864c364b0e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d1864c36898e1a2828283808080808080ff, 0x4330c8a41cf1e0800382400a12150c11c018000a2250029180148110c00a25201c12005090a860850142080c238030001444a005230029010133560432b821d7800eac045568220c80c00899000c300704800a22016060ac0cf5e0030ea09d5808aad044190180283000a1800a0631f0005430207c1003e02060a0830502004140010500041400106),
  (0x70d1864c368a8e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d1864c368b0d162828283808080808080ff, 0x291c43c01403070884450006c2000e300030c0202c400382111400c8180038c0084c83b4131b821280a1424232800c5088a000d84000c300426404058400684be00466e00021320018646c0976c803ce041d3208c368263680b13505d924050018812098cc149721083c040bc01403070884450006c20006184d309844500c84882bc120dc0826d048c1c21001a05014470048006c2000618021320640c0084c8006180425202226010162e1143500a418384032848036100030c0109903206237043b6401e7020e990461b41313505d9240422222800c450142700600802489a6126005218384006c2000618021320640c46e08611110501428d81283206000e3020092010994003836c803ce041d3208c3682626a0b40062044300221201ae10021320640c42228049c323212206e0400ac4a111400c81801099006c2126a0b8f80000d8138020840124f04808d03181113003830090640443046818c110c004058d3408e99046350470b82306a0649a04e3604a0c81801c1824d415e02045d2092c892006c214d82226e1126d0496c414b2608593020d89280e0c0f06061b505c8246c2e08d22a1af01025360889b8441b8104da091838400e0c0036100030c0640c3c1201c012030490100490c044840124101840ab068c84881a818037040640c00e0c00426402430001860090901f0403050401a060c1408014440180c004140010500041400106),
  (0x70d1864c368c8e0e2828283808080808080ff, 0x60a040140c004140010500041400106),
  (0x70d1864c37098e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d1864c370d0b0e2828283808080808080ff, 0x60a040140c004140010500041400106),
  (0x70d1864c56498e1a2828283808080808080ff, 0x128880c84401a0c0050c0100c80404cc78207701043b20a5418401a0c1502304012432a0855a08936414b9208022322a18240038008099ce04146a829c8c0fe410032a027000915061004464e009000a1803d04056066300982a18200d060028600f41006582380240401240030c18109040631c0120e00122a18403d0406042402232014180050c000618028184224650028860424e0090781043c0808a04840907080070400380a04858f040020264560346042516a09c48182ad0441e8200283000a1800d0621704632a020051100144a131463070201a0c0050c02114400a22700410c0848050302009208141040a200506002818005110320331f0018f4002a18103f0001f0400f404004140010500041400106),
  (0x70d1864c564a8e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d1864c564b0d162828283808080808080ff, 0x3a10103d010014440180c004140010500041400106),
  (0x70d1864c568a8d162828283808080808080ff, 0x2750060f0240303246208be0902475050109914543460424457053a380391401c8900e4410322826c3205c0084e0012c3202462822800c458a020cf048c1c0840b04200920028914090a11141000e0110d1081610042640030cc10526001c1184b2502421838142228108908e0082084510c084a001c02009208141040a200681803c2001e08011110078400444404424022180014440180c004140010500041400106),
  (0x70d1864c568c8d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x70d1864c57098d162828283808080808080ff, 0x1ce041781043c080b100c133025281210291400b0900242404529400380205100885802c240111601d0a030212012120201c3100a00404c0121800909000a240340cf40407a0100a86040fc0007c1003d010014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26100000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x70d1864c570c8b0e2828283808080808080ff, 0x243480c43003ac280a4892611a11584102c204063040b04a9611a20920310c2ac2080406406218158513100a0121a40621801d61422b08a96110149124c234623081018c70048080249e0404d108c7004820034040125040a400b825c0c0f18881e8002281245a008a2e20a1750506c280311422c249040a4062186201422e20b680222812400ac08a04841750506c286201401f0800f440c403005c4341886002b080018600e063621126452278101780282d0044e058018ac003e02040b084e52123292d3a0848e60ae00900621800e06002e0820092001860c084840b042009208141040a23d0101e80401898103d0801d8400f4040051100a03000a240140c004140010500041400106),
  (0x70d1864c66298e1a2828283808080808080ff, 0x8046380209c0024038244a2062510300286001424d5808aad0463f003ab02195c10add0061f042b3411cbc0065d003d0101e8040004140010500041400106),
  (0x70d1864c662a8e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d1864c662b0d162828283808080808080ff, 0x40e10006180ca1870041080248401241008cf7000eb80455c8231f801db200fd02061f042b6411f40407a0100014440180c004140010500041400106),
  (0x70d1864c66494e1a2828283808080808080ff, 0x100c81038400899150c2001444e008201a0c100308401242009208046778007e2103b30818fc00aed007e810204242ee02080a0c002860b3411cdc0066d0023704054302004140010500041400106),
  (0x70d1864c66498e192828283808080808080ff, 0x9e404d0809150c12c20251c80407602032090190180321201d1000e8200503001032004140010500041400106),
  (0x70d1864c664a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d1864c664b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d1864c664b0e132828283808080808080ff, 0x400c20202c040230401240425204032040231c0104c00525002900288bbc003f10818fc00af9007e8103dc0410141846e0856c82271303cf4006790000061801122004140010500041400106),
  (0x70d1864c664c4e0e2828283808080808080ff, 0x102c1080248401241008c5da00acd047c8101e404018b800c541000a240140c004140010500041400106),
  (0x70d1864c6688ce1a2828283808080808080ff, 0x231019400623a380040231c0104c00525002900288bba003bb001d9a00fc820766102b74015aa80fd0204110c004142ee02080a0c002860b34111aa82e6e0023704054302004140010500041400106),
  (0x70d1864c66898d192828283808080808080ff, 0x4a20678400a390100312201a8800d4100484801032004140010500041400106),
  (0x70d1864c668a4d162828283808080808080ff, 0x4622cc22280080a5000e004430088688042645150d2cd041d1c01c8a006450209a4200e0c00681802430a0051080248401241008c8cc10466021c8100e404052009190048014440180c004140010500041400106),
  (0x70d1864c668a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d1864c668a8e132828283808080808080ff, 0x9440c00289080248c8285088a0183c0380301400a46005219f004dd0056e8031ba01ba8809d54046ea0275301fa040822180088a1dc0410141846e0856c8221ba091aa829c4c0c0061801122004140010500041400106),
  (0x70d1864c668b0d132828283808080808080ff, 0x3504),
  (0x70d1864c668c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x70d1864c668c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d1864c668c8d0d2828283808080808080ff, 0x8046380209c002400a22012182cd0473d0011c82018b800c4c080061801212004140010500041400106),
  (0x70d1864c6708ce162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d1864c67094d162828283808080808080ff, 0x290863100c188050081c2022160100e00424880070088688a8611f208101a0603284820708038300109900d030048600030c012123802084012420092080467f0007e8103e8080f4020150c08014440180c004140010500041400106),
  (0x70d1864c67098c962828283808080808080ff, 0x1ea000),
  (0x70d1864c67098e132828283808080808080ff, 0xa0c00503000a228a4065a008a3f00317a01b5810cae087d00407530187c1085e824e2607e8080f4020150c200061801122004140010500041400106),
  (0x70d1864c670b0b132828283808080808080ff, 0x640c080248401241008cfe000fd0204e2607e8080f402000c43003604038220051100a0300061801122004140010500041400106),
  (0x70d1864c670c4b0e2828283808080808080ff, 0x1cc040),
  (0x70d1864c670c8b0d2828283808080808080ff, 0x81c2080248401241008cf40407a01022d0400ec20062180c5c0062604018320051100a0300061801212004140010500041400106),
  (0x70d1864c670d098e2828283808080808080ff, 0x224a210049040230ae6032e8210ba8285c434e46060c83019d807a020009091e804018b800c4c2062a08024320018600848800a240140c004140010500041400106),
  (0x70d18654362b0e162828283808080808080ff, 0x30504),
  (0x70d1865436894e1a2828283808080808080ff, 0xca08),
  (0x70d1865436898e192828283808080808080ff, 0x30504),
  (0x70d18654368a4e162828283808080808080ff, 0x30504),
  (0x70d18654368b0c962828283808080808080ff, 0x30504),
  (0x70d18654368b0e132828283808080808080ff, 0xe808),
  (0x70d18654368c4e0e2828283808080808080ff, 0x30504),
  (0x70d18654368c8e0d2828283808080808080ff, 0x3a08)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24930000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x70d1865437094e162828283808080808080ff, 0x30504),
  (0x70d18654370d0b0d2828283808080808080ff, 0x30504),
  (0x70d18654562a8e162828283808080808080ff, 0xa4410),
  (0x70d18654562b0d162828283808080808080ff, 0xd40120222600e0c003610e050445419b200c80706004058fa004dd40266b013188228583283284806e08220a43a304520180211450f8410ed01970c0c08898235450109928114000618a044487c20b5080be8013750099ac0487680cb86071882202226400380100c40444c80070020188211442049000186081210080b0c0092022260229080782020484084511d182344141f4009ba804cd602690181080a224051040a08205100340c08144688283440602560d6c181a9106006e08038300109900d030048600030c012127f00079c0831f8018ed00fd02061f0421da09ee020162808014440180c004140010500041400106),
  (0x70d1865456494e1a2828283808080808080ff, 0x54202),
  (0x70d1865456498e192828283808080808080ff, 0x1f4081f8840fb01054e8222e505d72002b90415c8085430207602032090190180321201d1000e8200503001032004140010500041400106),
  (0x70d18654564a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18654564b0c962828283808080808080ff, 0x1ee001),
  (0x70d18654564b0e132828283808080808080ff, 0xc34043814418012550882840525002882114401b020051103b02005060007181024208121020504005125720235084040908102822a109524413dc003b60115b208ef8007e8103ec041d72002b90400061801122004140010500041400106),
  (0x70d18654564c4e0e2828283808080808080ff, 0x2b10952413452a4b301a528124530480182480c1222b10952413452a4b301a528124530480182480c1220403201018be0302a045040068420292d220b0992584c8695884a982400c1240609100a060044654c140d9808acd0477600313a09d5a006cc0462c0654c14001d8403051006860108a24006842029229044a04500442603048821144800d08405245208807610a04500442600d0c0050600281859a08c7a084a049056212a48268a54966034a50248a6090281140182480c1224006853050366022b3411dd800c4e82756801080a4a2011020192a8405080a4065a000ec20094900c14401a18020190044640c1220140c02213001445440420141800a060014440380c00b82005c0820510017041024800a0600061810282102422ad04000a240140c004140010500041400106),
  (0x70d186545688ce1a2828283808080808080ff, 0x54302),
  (0x70d1865456898d192828283808080808080ff, 0x774007e810220484f8840f70104a86040312201a8800d4100484801032004140010500041400106),
  (0x70d18654568a4d162828283808080808080ff, 0xb2c1203830a0051151c09c8a00e444072208191410b1411ce041c7220ad90441ce800e65001b8200dc0847140743025022831014008aa0306181105200dc0800a258e4415b208c62822801445421201c1801151003604747001105800dc10070600213200186032848c8a0858a020482601014833c120454202029001448211448e45104826100308194241cb03200e2011510042640030c065090320c812098800d00cf0480f0401cc240370401b81688211c0308a044447209970c0e904911882200289042288b1411ce041c7220c6e086001c004542200e204668019424a00c462028024130084b001b0800c9120034080389000e0020293806111c8265c3032c501040a2000a2410282200e2006c09001a004052d1048040a0a101900ec12d1208520922310440464c0641900dc10042640030c06509024130b1411ce0418dc1080f042001c1088a0134199d0c09408a0c4050022a2006488080a410288d10422811111c8271882205a227381071c8831b82120ba28101484d0666170572280391101c8820645040cf0489a0cc084b0019220202910071044161a20c01360981014880388220b0d1060040a2020505ce0418dc10c0038211140220b008141011508080a4a0444ee0010cd41060c19088a08007046208ae8207543038c5047780079c08258a0801b8200e0c004264024300018600909168830a04440845100909008a8804542081444003800c2c4c4444065090241900706140062f8044ac2265e0118542128445028111020511000e001212000c30b1411ce04162021022180080a40884858a0cb101084032401c18012120084c800a240405204826422280032440454480070022180211442049000186040a0840908024300121200144806819fc001fa040f70100014440180c004140010500041400106),
  (0x70d18654568a8c962828283808080808080ff, 0xa4410),
  (0x70d18654568a8e132828283808080808080ff, 0xa4410),
  (0x70d18654568b0d132828283808080808080ff, 0x3504),
  (0x70d18654568c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x70d18654568c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25560000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x70d18654568c8d0d2828283808080808080ff, 0x3b2005040a407f0000cc8b4412158202ac0410320900426402c0c0059200288b4c04118a2018a0c550c0898c1b51303a6182462822b0405800b032382999410b1411400a2076020060c8b141158202c00585002880486002424f8041b44209801240160c00b8108124002e042048408144040a0b4c800a6410689012990100061801212004140010500041400106),
  (0x70d186545708ce162828283808080808080ff, 0x54302),
  (0x70d1865457094d162828283808080808080ff, 0x54202),
  (0x70d1865457098c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d1865457098e132828283808080808080ff, 0x65a0258012455b0000d8100144a8014420484081417d0207d80820283087c1085e8275c800ae4102a184150c080061801122004140010500041400106),
  (0x70d18654570b0b132828283808080808080ff, 0xd42104a10c350901e8601a84106a10462014310061f41010641848d09421144e0182c32060cd41318091a84105220603284b50809400a26a10410030808e900c830064280321225704388060002890812112c612d4202c40286200c3e8203f1081b9840954c0c190600051210242040a202050436a0995c10e32103f8003f4081f602080c43003604038220051100a0300061801122004140010500041400106),
  (0x70d18654570c4b0e2828283808080808080ff, 0x1cc040),
  (0x70d18654570c8b0d2828283808080808080ff, 0x1a2411ac02013382d422082114403e08a005100583002e042049000b810812102051010282d62006b010158820018320051100a0300061801212004140010500041400106),
  (0x70d18654570d098e2828283808080808080ff, 0x862c10a29b14a208245003b8801b809400a200e1815282209140e01846804c109d0c100e0a04442812121463609141048881084610030946a0a9510d00511254c26d404800a2287c028ad4163f0034e82187c10c8d4162a21b7210339181dd8406ac601880302b980856c24ac605328a120061084232e420752302a10a148e414a048433b0019c822a10c1408a003d04c402800ac08100e00c83006c06002888108c80a462c40300320c0100e00486002424005848409082048408141040a202f412024320018600848800a240140c004140010500041400106),
  (0x70d18654662a4e162828283808080808080ff, 0x1cc040),
  (0x70d18654662b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18654662b0e132828283808080808080ff, 0x88426010160421643040c1024812460a901800190c00d8100a0c000a25080a2240516b804400a254808247308b329001d421be001f8840dd4016e220bcc240034247b010657042693032a486840e20028640190c00d8100a0c000a243040c38a82b002496880820490080467d8007e8103b64005a20803a8200061801122004140010500041400106),
  (0x70d1865466494e192828283808080808080ff, 0x348923001486081802c0c00a92000c30100c804248e6820c3e085568223a505dd2002e9010a86040321201d1000e8200503001032004140010500041400106),
  (0x70d18654664c4e0d2828283808080808080ff, 0x3a08),
  (0x70d18654668a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18654668a4e132828283808080808080ff, 0x88600442401154000a2401b0200511022120080a4088486202100b030036058a8205228819044860818007180140c001448050611ba018dc1086e8240061801122004140010500041400106),
  (0x70d18654668b0c932828283808080808080ff, 0x1dc0410202c738101688200ea081820600d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18654668c4c8e2828283808080808080ff, 0x31404),
  (0x70d18654668c4d0d2828283808080808080ff, 0xd1608a2011689043440614c2400442428114298481a20304cb048678241904408848020312cd40566822307041820600583002e0402430065100328200061801212004140010500041400106),
  (0x70d18654668c8c8d2828283808080808080ff, 0x7701079c082b3411259818c544239040315040641200e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d1865467094c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d1865467094e132828283808080808080ff, 0x8cc230024b2d013f1081a005165203680144c0092221410812402011816b092ad80006c0805060690320038c00288a2d8132b42138a829ac08e6680b31505d42085a408860818005128fc00c5e8061f04217a092a184150c080061801122004140010500041400106),
  (0x70d18654670c4b0d2828283808080808080ff, 0x1cc040),
  (0x70d18654670d098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d1865496494e162828283808080808080ff, 0x141800a060014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22995000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def b15 : List (Nat × Nat) := [
  (0x70d18654968b0b132828283808080808080ff, 0x11c61294212c00587d040456a0a59303f8840134c0dc0a080ca12844503402406082410092780c0580637110600c81884450632081e0300a0450200e2632081e0300401c40738403903019425088a00a709c8d417688238c8085220c7c4200aa6078c8204a109281110451301029880070024d08058600b1447104694150845130a044468021040a60126840a0648007001016056a0a593035220c7c42009a607088a0780c00320600286410092da208d0460b190100c81800a19291031e0300d00820804915084b19010a4418c003801094940888401c42a109291031e0300d0082180c1040248608258c84008049081213e8102305101828200c43003604038220051100a0300061801122004140010500041400106),
  (0x70d18654968c4b0e2828283808080808080ff, 0x17303958062ac031a01050888868041100711a0024a0444044245101083f40295c110bd8085dc056a822f0180108460812121411944042044240101882e60615b0300b81084230409081009202031028133a8101d4040182820c1048194100c8220051100a03000a240140c004140010500041400106),
  (0x70d18654968c8b0d2828283808080808080ff, 0xe820),
  (0x70d18664362a8e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18664362b0d162828283808080808080ff, 0x80260042640030c023a4301542901800ca120222602018a63142935052a384341441a0a09a08a011c50001448411606470872108006c2000618a440c6004903284a1624a64708ac0816002c1c8420208b052048006c2000618021323210c399044cac13330258989285d4144ac1a335040650946c41626a0aa440c6004903284a1624b800b072108115c2408e90a4050520245201804ae12208b000d84000c3249030a409001099000c323604b374010da82ccd01626a0ba7400d320800144a4b413480223210c520180100c4080620202c095865480300383020061011131480902029201c18006c2000618a40186824152018020925000e000289011130100c51b8210ba82a90240203041018412f0480d0302ac1a9a12201b82290060070600213201a060090c0006180242497c00c3e084014440180c004140010500041400106),
  (0x70d1866436494e1a2828283808080808080ff, 0x54302),
  (0x70d1866436498e192828283808080808080ff, 0x3e8103f1081ee020a9d044b26065430207602032090190180321201d1000e8200503001032004140010500041400106),
  (0x70d18664364a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18664364b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18664364b0e132828283808080808080ff, 0xca86a65412a3404d0112d3400621092a20446421800d810028881d8100e4185200c001c600503000512d300849a022b2200e42102c8821644080061801122004140010500041400106),
  (0x70d18664364c4e0e2828283808080808080ff, 0x80260076100380c01d8400a0c00061802818d104868824007610034300111900e030050600030c1004c040610203055c100ae02017040800a240140c004140010500041400106),
  (0x70d18664368a4d162828283808080808080ff, 0xcb80845921088a01834100f04000a243388208d4100dc08032440904c002890ba04c08a887430262028010148042642009800186190849a82805014262028310048a028850142080c20101482030402132080c208026060d11000e01004c0802602030810182183820c183006e0803830010990090c000618024240121800909000a240340cf7000eb80455c823be001db200fd02056c8220886095c107b0100014440180c004140010500041400106),
  (0x70d18664368a8c962828283808080808080ff, 0x1ee001),
  (0x70d18664368a8e132828283808080808080ff, 0x15461294504c5030134526a2105400a211444422282001c094504620a16281821114140062280a108a222001c010184080c17f0007dc003f4081044307b0107550012a820a88814aa0200061801122004140010500041400106),
  (0x70d18664368b0d132828283808080808080ff, 0x3504),
  (0x70d18664368c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18664368c8d0d2828283808080808080ff, 0x1a6809c20242048c844440ae064568339e02195c048ae824058198e820cb090259411a2604a341918b800084c802c18024305440c2ac04c626042048c14e0c964c0c21549088a006412002c90048480213201606002888425101028c0028900b0300144431608010990090c000a24200980160600288862c1002132012180014484013010182080c22cd0440061801212004140010500041400106),
  (0x70d186643708ce162828283808080808080ff, 0x54102),
  (0x70d1866437094d162828283808080808080ff, 0x54302),
  (0x70d1866437098c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d1866437098e132828283808080808080ff, 0x3e820200512e40210088c801444f43005500c620180150c00404c040387b0104050610f821d72002b9043550012a820d5008150c080061801122004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26055000 in
private theorem ok15 : ∀ p ∈ b15.map Prod.fst, Impossible p :=
  of_valid b15 (by decide +kernel)

private def b16 : List (Nat × Nat) := [
  (0x70d18664370b0b132828283808080808080ff, 0x1c8420e42080641829006390084804c410246100b2390044a40181004c03206000e30040580650902551008e900444c648a1025510084a4402c82298983d4109a6828d51107a88241510a0284110a493504c9222041160a4018964042b144400a25cc1419445001016041160400c210149040608203092b82196410620183580812c8105640800c43003604038220051100a0300061801122004140010500041400106),
  (0x70d18664370c4b0e2828283808080808080ff, 0x1cc040),
  (0x70d18664370c8b0d2828283808080808080ff, 0x14224c78a08145d0016c900c1329441845048b18880612482a0910311100c0980c450062280201c0080c80e8300b3828c5c0062c1003e0800b06005c082ca4b8424d8b1063848086260454122ea120f30906474132e82000289458c1251060a1248c2126b84808a82440634418a887509079848323a099741000144a2c60928830509245502806292020098080c1550281c2501541202a0911a20cb8848b942459741000144a2c6098c04494418384808626043120c0b982810190100e0e1208aa0505502120814821288081464a2222a8109540a0d40442202c0425102ba09072062e50464d412173050b2928c54422c41820098944440390317282217305931068822c02ca4a315108b106080260203041018491d0480144a2c6098803007610059c1418860018320051100a0300061801212004140010500041400106),
  (0x70d18664370d098e2828283808080808080ff, 0x534320d80c5ca08994c2526a0ac414d428a6b414080c2985014200511294c244b61272303d64006201801906008070024306b01006261031302183810c541259040024320018600848800a240140c004140010500041400106),
  (0x70d18664562a8d162828283808080808080ff, 0x90c004849860a0522067e0203980898604478104420289e0110c4504222c1211242c809b080a232126211240211442009800186081233d808227505780417c1204e2c1258703045240c7820a04914806080070291061e0110c0258620a2211211e01040816418381180960a0491480600452404228860431000e0012120090c0048600242480070040a20205040051204031009090100c404450022220090c0048480051201a06162808014440180c004140010500041400106),
  (0x70d186645648ce1a2828283808080808080ff, 0xd504),
  (0x70d1866456498d192828283808080808080ff, 0x29d047e81021018c1810c08026020511f10802a1810c68201c8180312201a8800d4100484801032004140010500041400106),
  (0x70d18664564a4d162828283808080808080ff, 0x7b80041ca04302181004c0014484091810288a0051628090e8410061620482600e0c00426408064020297b01055c8222b50595c10006489528180e122fe000ab904452a1b15a0395c1042e08d16a0ba6811d3208806c22634135430383509c5284aa14058a0240018605a0cc604301018c01e0804228803610080640018603848840918102883a1047d800588024a044cdb400cde004148880e502f6020bd0101880840340cfe0008c08615c8222b50514b06cae0801c2440370401c180084c8068180243000186009091e8400f40803a101039410014440180c004140010500041400106),
  (0x70d18664564a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18664564a8e132828283808080808080ff, 0xd504),
  (0x70d18664564b0d132828283808080808080ff, 0x3504),
  (0x70d18664564c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x70d18664568a8d132828283808080808080ff, 0x3504),
  (0x70d186645708cd162828283808080808080ff, 0x54302),
  (0x70d1866457098d132828283808080808080ff, 0x3504),
  (0x70d18664570a8b132828283808080808080ff, 0xc908680144a9a0450f025f6008a494365d0414d06043286bb1045e0421ee00195c10aca8256461287505d72002b90436401ac0052a08520c1612801441018c0845110030a6414bcd04019a124c90368014408858084511003084091800718002890201c02ea0b8805002228291031800a40c43000a190201c0088a0f02101810c400380a0484f0202781403c08225d011880a0422423c082026148108a278044145c0e654131610d89a12d34503100a03021800a190014488c692130a4a005121124021144400c278044104d4c65c100d15001b8850450860e11134250b286b40849800a4f0208522060c084a6541245343944180050c948830a4418020a9001c6000a240c430781080c0860604240c424080c64ca287e0140f008808144040a09e0410d0212522060050c8604303021206218011110088a11b821838a2ca20c14883030212062180050c800a2404444281217341025704388060f602080c43003604038220051100a0300061801122004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25245000 in
private theorem ok16 : ∀ p ∈ b16.map Prod.fst, Impossible p :=
  of_valid b16 (by decide +kernel)

private def b17 : List (Nat × Nat) := [
  (0x70d18664570c898e2828283808080808080ff, 0x11690410458036121101609510dab18028016180124214901004c040a0a2d208208b006c242202c12a21aa0058600490852402050420098a30c045c4142ea0a1710df6020cba084604240e4221004c01213020504208b08b4823c02428c14000a2206212418611001a146140030a20201c28c20806144c40280c4c2018860024320018600848800a240140c004140010500041400106),
  (0x70d18664662a4d162828283808080808080ff, 0x1cc040),
  (0x70d18664662a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18664662a8e132828283808080808080ff, 0x6d4124d30326c82934c0dc0504e02124ba0285d4141aa083280c0111967c004088a1f4041f6020fc42071e0438b821e682054641300160c009218242080a49001a011b80269818111439a081cd002668816d80201aa053680800a192d1022a3209a2090600492d1010441600223219406080260028643040c101490402300321801b020141801111290085480221820600144bec003f4081db2002d10400061801122004140010500041400106),
  (0x70d18664662b0d132828283808080808080ff, 0x3504),
  (0x70d18664664a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18664664a4e132828283808080808080ff, 0x11094940a821820c001c6300161a6210b250149884ab340151a02a00515660100144432c0818206001448b320859904220490c1240609080143200c86006c0800a243040c321090c106000a24028302cc82110248609202009800a190064300360402830002890c1030405241008c8dc108354100061801122004140010500041400106),
  (0x70d18664664b0c932828283808080808080ff, 0x1dc041e7020c6e08548030304181820600d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18664664c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18664664c4d0d2828283808080808080ff, 0x442651010a310198e12078a80384809c2024f14088c40651008801444316081820602213288085440228c4120c5820608180c12400592009090014440243059a088304880061801212004140010500041400106),
  (0x70d18664668a4d132828283808080808080ff, 0x3504),
  (0x70d18664668a8c932828283808080808080ff, 0x1ee001),
  (0x70d186646708cc962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d186646708ce132828283808080808080ff, 0x60e100c4328aa828340c9d8026e021298486d54c022b20832b08954045144128a2040190c00d8100a0c16461388060054302c8c27100c002a1205430021190082880414200d8100288865810307081820600144b550012a820d5008150c080061801122004140010500041400106),
  (0x70d1866467094d132828283808080808080ff, 0x3504),
  (0x70d1866467098c932828283808080808080ff, 0xe50102d1020a8610304181820600d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18664670a4b132828283808080808080ff, 0x1cc040),
  (0x70d18664670c498e2828283808080808080ff, 0x1cc040),
  (0x70d18664670c898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18664964b0b132828283808080808080ff, 0x1024600144880388400c228b81881230088982048c00a19150908201252b821048a20050c948818d00820202c1003082012404252321240050c948818a40505200c340208801841009202129020190e84109c511854501d082000a24d0184c005803b082920440ec08b3500ed10464d42326a09a8981b4141269421a4810a48123d020168420742101810900c43003604038220051100a0300061801122004140010500041400106),
  (0x70d18664964c4b0e2828283808080808080ff, 0x265142a00586804104160a15140401c4e2028530500140980c1441961128016007840804c46800910071020b0810582060a20129202ca460a04c025214500ca101883028818141005c1060424a005868009158c0c1409804062082c10802601d2400c12201c0c23514610149440420252128514080591d00a07814008423060510d402250064100b206051010584025240129082b4262108c082c12500c9401900c144060a100ac2018245080a4a2011154c0c42118100920252102019062c203021201a12000c33a8101d40400051100a03000a240140c004140010500041400106),
  (0x70d18664968a8b132828283808080808080ff, 0xf8400583002c30050326220c3000e180070020a900b0604013111a13050266a2043080c8f00882a0a129103000a2541142a00316a20239a08227505d44106a20215103094504d7002699013e8022d4410680483400498828804444028390c0860a8284a440ce6820811110110c008848082c100144948818d0082022281003082012455303781407f0007e8103ec0411810900c43003604038220051100a0300061801122004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24435000 in
private theorem ok17 : ∀ p ∈ b17.map Prod.fst, Impossible p :=
  of_valid b17 (by decide +kernel)

private def b18 : List (Nat × Nat) := [
  (0x70d18664968c898e2828283808080808080ff, 0x292230056052883018a827e00428c300d0012230c273010e111108d413230c2340109a0025d00a006a18118611a03090e42352c063406101d441a8820d044434004862a08b9411d444003a08a90485040a4201640070c3a006146180680283400488c3080e822060260185100560404064005110320308c3085005202238340301a00840886004424292230056052883018a827e00415a01946180680091186102ea0653303291c1bc0a0060510804c4680600070901a4a40614206929340301200a450052020322e5045724220e3028445003a08a9d04001c3040262340141a0024401c4844500c0860180980e822030a200ac08080c80c82407510041613c011ac005248029682223a014146022781404222801b0600ea0806c0c01850951110c0052200e2100b228c044f02808445042032151110804c46002910071020b090f82106a183403001a0b0061420223800f4101b0300290c0741103a088180980614401581010190014440c80c181440111c00c0c4088600442405d40d4831b28830a30c003a08b500a128830a30c00360c01d0440c04c780440070c29d04006144020320320910ea0a02b02d40280301300c2880406418a822c50c50e84b50032780447c10476282346180c221861109351011a88105440c7c1046a4a055242201e822801615103030218014862a6033e1101a0888544440028894911802b02944180c54106051010584fc0082b40328c300175032c1190320300c28800a22020320416106051004470015840c0860110c008848030a2340141e0420d0012230c214cc0c20b04105821084653a08003860804c4680283400488038810584400684222801d044302881810c030130080c80c824a30500070c1428a18445000e184222821111010584400687b0104366122b80d1898403a880605103021806412032030014440f504800700360c20c30944142d402803a08b50180d00c040068740280104c5088884802900288a8c048d0012d402451808803860a1450f60208ae82453433a804818144041611a0120c005228029518413500a05234318a826001c0104c528830a30a0028d0bd80820ea08030a10ae82453433088a000e180111c0604300606206406020988014440c824030a2290637510203130818a824a20c28c300f021068009118610a468631504c003802098a5106146140051a10320300c2882ba091004c7d0207d8103ec04116d0485d40c3246610584020320209881901800a22181440c0861a018001c3080070200341428a02ba090223806494c20b09000e0701446001c28c28001c24a3030028d084f01a29a1902238032030080c819253082c2400381c051180070a30a00070928c0c00a342041310185104f01a0447014d0c83203001445f4081f6040fb01045b41206062044300221201809804064005110320305343252985680601007101a0b00614202238118613f00201058407a11380860a00a446184c2228518409400b146042a301129603341110a88886002900f410534320c80c01581118610a00a404470680603401080c0c40886004424292230056052883018a82041613f002150032d400c2b40328c300f0210680091186102ea06302181004c00ac20a66062108c080490c584060424024320018600848800a240140c004140010500041400106),
  (0x70d1866497098b132828283808080808080ff, 0x201c06043008a528d81281e9000b48588050020267f00079a0832f801f6020c3e087b0101d80401810900c43003604038220051100a0300061801122004140010500041400106),
  (0x70d18664a62b0b132828283808080808080ff, 0xb4410)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21915000 in
private theorem ok18 : ∀ p ∈ b18.map Prod.fst, Impossible p :=
  of_valid b18 (by decide +kernel)

private def b19 : List (Nat × Nat) := [
  (0x70d18664a68a4b132828283808080808080ff, 0x1b2880196081505089a60632890482220115108018400512f9040ad9046800c40a0644806210030920889b2810d920850018814099888305440c62e08555413a8820d44046ca20120889a08901004c100712001c1f2081d7400e2e08555413ec800d44106a2022570423350412d0983284814098453436a0a000dc4040524400c2050260c1060608180051226981832848aa606945041014910030808a88104900824200784802864a88182a2810cb040a8288642124a28200144808a880ca12050260101495103094504016180050c800a240454406509028d20140984534395c10822120110c001e1200a192a206188288545024a2090cb040a82886421200289011510194240a04c0442431010bf8003f4081f602000c43003604038220051100a0300061801122004140010500041400106),
  (0x70d18664a68c898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18664a7094b132828283808080808080ff, 0xa4c30d04192800c50b861ac830390823100c10b861ac830390821c8405880600212401090a37043fc001e6820cbe007f01030f821f602000c43003604038220051100a0300061801122004140010500041400106),
  (0x70d1868c964b0b0e2828283808080808080ff, 0x1f0080),
  (0x70d1868c968a8b0e2828283808080808080ff, 0x1f0080),
  (0x70d1868c97098b0e2828283808080808080ff, 0x1f0080),
  (0x70d1868ca62b0b0e2828283808080808080ff, 0x95410),
  (0x70d1868ca64b0b0d2828283808080808080ff, 0x80590081621054103b0808a510402c8040b108028be21021b5050403202a1800586020a8220061080288102c40806402924114a20090e0084700543000b0c041504400c210051020588080b0452880761003b022c010402c301054108028800a24452880761003b02007c116008201618082a0840144017021054108028820920104842d282b55042d0240c528022944114a081d840017020028903b022c010402c3008242082a084014468122fe000f70107f0100018320051100a0300061801212004140010500041400106),
  (0x70d1868ca68a4b0e2828283808080808080ff, 0x82a084014568880b4410028130d141068a0248222700334d1405080c805026032848190640454418291700334805900454406509000c32904907430336181f30120d14040a04c022a1082a0880590810cc00b8140038080590200a2a41241d0c0f98090040521054120433057c030ba0901f80005c1002e04402c8e00669a280920188200a295610f301221019090444022a102813041504200a2390c1900711001a1f208133181b10140056040a04c020291d0c0e5104403c1010541044233a011b600a000b81044230401446c303345014a2088a8a0420a8208846011508080a44d243201644003839a08265303b0050005c0822118200a2361819a280a5104494412162918320c8a8a081108c2a2814222204151020a820a619a403112882420a88182910442338019a900c4105440c10cba011bf0084361818320c8415103052284064044232001c0402c86202108028829866900c44a209082a2060a441108cb00500070c008a84402c8480620070c041510305223a1819514092882468a02022a1100b212018801c30105440c1488e8606545024a2094a208807030017040018600d09041504200a20824804121008a8404052044247f0007c8101e40400051100a03000a240140c004140010500041400106),
  (0x70d1868ca68a8b0d2828283808080808080ff, 0x94410),
  (0x70d1868ca68b098e2828283808080808080ff, 0x95410),
  (0x70d1868ca7094b0e2828283808080808080ff, 0x10853008070056300109233088198404682823410482211803c2001e08082a22f0841984104214c1610c9a0a08d041201e1000f040415107842208846005c0af404364280b0011110a208850405542298c2998c081f410c0298042b100e0605f402055440650902119000618c421804038580280190a4080700563000f04041510784222c231590a0022119600a0a0031110a2108530584326828234104af40432e8095294480f0404151078422b2140580088885101108c8007002e1208038808562088460c10c8415100ac604822200e06002e08080700018600d09036a421108c2c2911007110853008070bd010d90a02c0044440c88007001092008484200a21054108028820920104840212462018275043fc00197410fa0203d008064a020051100a03000a240140c004140010500041400106),
  (0x70d1868ca7098b0d2828283808080808080ff, 0x434404038039030130a405648c4028001448110b00684804038010133ba002f90115ca08bf4005ba8029f40107d0407d407b80829d4110ba82fa0203d0080018320051100a0300061801212004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25650000 in
private theorem ok19 : ∀ p ∈ b19.map Prod.fst, Impossible p :=
  of_valid b19 (by decide +kernel)

private def b20 : List (Nat × Nat) := [
  (0x70d1868cc64a4b0e2828283808080808080ff, 0x80389840328406224016080388223826202800a4881409804052974109d2808271100c52201c0c040260d0248401c40212c00e061880a0402c840068020190080a430a12001861d0c0c415041108c029a1020190006181009802029150860803880a04c01c0c0402600a6912403284062134d048059005342152d080e060201300030cba1014203109a68255302402622550489a607080c4f200131004920190402c8020294003839a08265303b0050005c0b1a0a295412b00c2790008d0308d420248064100711880a0800d00202931140920190402c82a121020190610642238401c0c005c10201300030c185091d0c0c22118200a2200e25802808059004258200e24003804014584032840622401608038822382f2001420311200b0401c4100511ca80ce4606663030149102813018a4404052f90409900cac01416002262009100711880a0200a20804c00e06002e080030c01a127f0007c8101e40400051100a03000a240140c004140010500041400106),
  (0x70d1868cc64a8b0d2828283808080808080ff, 0x44a2054a460a8480161800a488249482985384052580108100c8b54112b90485e824403481720d152d0828d100a688613430ba8294c837180a1281a0340c203d410188485124800b81041230088a02a5a107a82049290447082a5239d41094492002e041048c02228100b22001c1600a0089440402602091800512100510c682063404018320051100a0300061801212004140010500041400106),
  (0x70d1868cc64b098e2828283808080808080ff, 0x95410),
  (0x70d1868cc68a898e2828283808080808080ff, 0x95410),
  (0x70d1868cc708cb0e2828283808080808080ff, 0x229a00442c010510403480342406219082a202013020a820dd04805c0a3701164180970909904880703030a90220c204423040144402c80452903148a3109140a480292902e1400586002b0801c0c598c0002c255104d6c828c194944ca4630a1292092190489228a0d0218c4030300149b20a2cd0515ca089468660ca4a265231850c0c284a482486412201c0c0201c0100e124124020a1010510068480030cb2081010513100a12e821fe000cea087d0101e80400051100a03000a240140c004140010500041400106),
  (0x70d1868cc709898e2828283808080808080ff, 0x1720320a462c4030015110100e00434804038010133f8003dc041f40407a01012a820024320018600848800a240140c004140010500041400106),
  (0x70d18694a68b098d2828283808080808080ff, 0xda08),
  (0x70d18694a7094b0d2828283808080808080ff, 0x40380201c00849004242dc2006e020170820018320051100a0300061801212004140010500041400106),
  (0x70d18694c64b098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18694c68a898d2828283808080808080ff, 0x1fc001),
  (0x70d18694c708cb0d2828283808080808080ff, 0x17290805c10401482e505c844408a222c81401128826981cea022c82400414232091344823d8040d1240289246201825d043fc001fc040cea083d8080018320051100a0300061801212004140010500041400106),
  (0x70d18694c709898d2828283808080808080ff, 0x1fc001),
  (0x70d186a4a68a898d2828283808080808080ff, 0x94410),
  (0x70d186a4a708cb0d2828283808080808080ff, 0x57033463048761083f022c050402c3001f040014483f802441840824203f020883041048410450082223ba002f90115ca08ca20c1fa002dd4014fa008ae8243ea03f80814ea0885d417b8080018320051100a0300061801212004140010500041400106),
  (0x70d186a4a709898d2828283808080808080ff, 0x7f001),
  (0x70d186c437094b0e2828283808080808080ff, 0x54302),
  (0x70d186c437098b0d2828283808080808080ff, 0x280a13001480809847b0174a08c1e8242ca4a173050b382e18834a36060292274c0845883000a25163046a980150c10a8605a8080d40204a00c150060018320051100a0300061801212004140010500041400106),
  (0x70d186c46709898d2828283808080808080ff, 0x57301)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok20 : ∀ p ∈ b20.map Prod.fst, Impossible p :=
  of_valid b20 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst, b5.map Prod.fst, b6.map Prod.fst, b7.map Prod.fst, b8.map Prod.fst, b9.map Prod.fst, b10.map Prod.fst, b11.map Prod.fst, b12.map Prod.fst, b13.map Prod.fst, b14.map Prod.fst, b15.map Prod.fst, b16.map Prod.fst, b17.map Prod.fst, b18.map Prod.fst, b19.map Prod.fst, b20.map Prod.fst]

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
  rcases List.mem_cons.mp hl with rfl | hl; exact ok10 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok11 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok12 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok13 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok14 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok15 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok16 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok17 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok18 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok19 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok20 p hpl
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
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(pA.elem 97 && !(pA.elem 98 && pA.elem 100) && !((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) then true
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
    if !(pA.elem 97 && !(pA.elem 98 && pA.elem 100) && !((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) then true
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
private theorem checkK_3_0 : checkKMod 3 4 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_3_1 : checkKMod 3 4 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_3_2 : checkKMod 3 4 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_3_3 : checkKMod 3 4 3 = true := by decide +kernel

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
    · refine all_of_mod _ _ 4 (by omega) fun r hr => ?_
      have hk : checkKMod 3 4 r = true := by
        interval_cases r
        · exact checkK_3_0
        · exact checkK_3_1
        · exact checkK_3_2
        · exact checkK_3_3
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (pA.elem 97 && !(pA.elem 98 && pA.elem 100) && !((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) = true)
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
    (hfilt : ((filterPool poolA A).elem 97 && !((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) && !(((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112))) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex _ hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h100 : ofMask 100 = ({2,5,6} : Finset (Fin 7)) := by decide +kernel
  have h104 : ofMask 104 = ({3,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = true := (elem_filterPool_A 97 (by decide)).mpr (h97.symm ▸ hbr.2.1)
  have hf12 : ((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [Bool.and_eq_true] at h
      exact hbr.2.2.1 ⟨hbr.1, hbr.2.1, h98 ▸ (elem_filterPool_A 98 (by decide)).mp h.1, h100 ▸ (elem_filterPool_A 100 (by decide)).mp h.2⟩
  have hf1324 : (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hbr.2.2.2 ⟨hbr.1, hbr.2.1, Or.inl ⟨h98 ▸ (elem_filterPool_A 98 (by decide)).mp ha, h104 ▸ (elem_filterPool_A 104 (by decide)).mp hb⟩⟩
      · exact hbr.2.2.2 ⟨hbr.1, hbr.2.1, Or.inr ⟨h100 ▸ (elem_filterPool_A 100 (by decide)).mp ha, h112 ▸ (elem_filterPool_A 112 (by decide)).mp hb⟩⟩
  have hfilt : ((filterPool poolA A).elem 97 && !((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) && !(((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112))) = true := by
    rw [hf0, hf12, hf1324]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hbr.1]; exact checkK_3) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 :=
  R38Unit21Proof.solve_all
