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

private def permMaskBit : Nat → Nat → Nat
  | 0, m => m
  | 1, m => ((m &&& 20) >>> 1) ||| (m &&& 97) ||| ((m &&& 10) <<< 1)
  | 2, m => ((m &&& 64) >>> 1) ||| (m &&& 31) ||| ((m &&& 32) <<< 1)
  | 3, m => ((m &&& 84) >>> 1) ||| (m &&& 1) ||| ((m &&& 42) <<< 1)
  | _, m => m

private lemma permMaskBit_eq (k : Nat) (hk : k < 4) (m : Nat) (hm : m < 128) :
    permMaskBit k m = permMaskFast (symFun k) m := by
  have h : ∀ j : Fin 4, ∀ x : Fin 128, permMaskBit j.val x.val = permMaskFast (symFun j.val) x.val := by
    decide +kernel
  exact h ⟨k, hk⟩ ⟨m, hm⟩

private def permMasks (k : Nat) (ts : List Nat) : List Nat :=
  sortNat (ts.map (permMaskBit k))

private def base12Val : Nat := 0x2828283808080808080ff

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
  let r := canonLoop ts 3 3 (pack21 (permMasks 3 ts))
  (r.1, base12Val ||| (r.2 <<< 84))

private lemma canonPack_spec (ts : List Nat) :
    ∃ k < 4, (canonPack ts).1 = k ∧ (canonPack ts).2 = pack21 (base12 ++ permMasks k ts) := by
  have hloop : ∀ (n bk bv : Nat), n ≤ 4 → bk < 4 → bv = pack21 (permMasks bk ts) →
      ∃ k < 4, (canonLoop ts n bk bv).1 = k ∧ (canonLoop ts n bk bv).2 = pack21 (permMasks k ts) := by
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
  obtain ⟨k, hk, h1, h2⟩ := hloop 3 3 (pack21 (permMasks 3 ts)) (by omega) (by omega) rfl
  refine ⟨k, hk, h1, ?_⟩
  simp only [canonPack, h2, pack21_base12_append]

-- Certified Unit21 proofs
private def b0 : List (Nat × Nat) := [
  (0x68c98a2c370c4e1a2828283808080808080ff, 0x30302),
  (0x68c98a2c370c8e192828283808080808080ff, 0x30302),
  (0x68c98a2c370d0d192828283808080808080ff, 0x30302),
  (0x68c98a34370c4e192828283808080808080ff, 0xf820),
  (0x68c98a34570c4d192828283808080808080ff, 0x1106882f24201a182a891854c8d204900a44480068029110140c80406218106040a08401186a40ca5208529011294100f120181840c0c081a0440312201a8800d4100484801032004140010500041400106),
  (0x68c98a4c368c4e1a2828283808080808080ff, 0x7d0204eaa0170500180890802482030570480182820c1408194400ca08004140010500041400106),
  (0x68c98a4c368c8e192828283808080808080ff, 0x154430888a010851001c60006188888814989cac842e0a00301121004904060ae090030504016060c1408190480321201d1000e8200503001032004140010500041400106),
  (0x68c98a4c370c4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c98a4c370d0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a4c370d0e132828283808080808080ff, 0xe820),
  (0x68c98a4c564c4e1a2828283808080808080ff, 0x1370211a191ec0222ea203f10810fc10d25100211452005204a22022130050600143000a1224092100191cd041328916c0222e820674303600266c0209204903021210049200320080c5f6001081447d0204182440030cdb1002da8029280894a08004140010500041400106),
  (0x68c98a4c568c8d192828283808080808080ff, 0x98a08),
  (0x68c98a4c570c4d162828283808080808080ff, 0x742429a9411e090800512102c249a04ecc2052c012a024230023060424c10a401b8200dc0805c2402522913098090900061800512f424093e08496a0a30212331818d8c0c949096e002b30815012118011820092fe000fb800420511f4081f602080d032dc8014a4104a504252808014440180c004140010500041400106),
  (0x68c98a4c570c8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a4c570c8e132828283808080808080ff, 0x8cc2006430036040071840064001c6000a240807080068100310aaa0a0c43000a190064300360408070002897c120360111200520038c001448100e004064a603030023020318902485124680d4300a0c4440a4600460422881884801b020051100b030150c032a08102c2001c6000a2408070481241c5414caa0920052200626c080a809081198400c86006c08100e0007182006208160800a25f0480481240ca820150c002c0c0845108161000e300051204038240920e2a0a6550490029100313601054048410049040a0820510a248d01a8601418888148c008c084510310900360400a220160602a18065410205849002901019120491f0480d8101501213549020d5100198c400340231192005200c86014188080c890248f824011029180119b0202a024204063020510102820038c00a06000a2402830a62200c08480061801122004140010500041400106),
  (0x68c98a4c570d0d132828283808080808080ff, 0x3504),
  (0x68c98a4c664c4e192828283808080808080ff, 0x5910cb4021042144108a410049080248201180321201d1000e8200503001032004140010500041400106),
  (0x68c98a4c668c4d192828283808080808080ff, 0xfa040d4106020709a0212a82061494354a607634106c4041106914a424d008410049080248201197250139282832880194100312201a8800d4100484801032004140010500041400106),
  (0x68c98a4c670c4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a4c670c4e132828283808080808080ff, 0x50121280889a0212c002c34021080188028181004908024820119ee001f60209c54140061801122004140010500041400106),
  (0x68c98a4c670d0c932828283808080808080ff, 0x18c0504245060016009090a02522006223e08754822a231368042080248401241008c38a8280d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a54368c4e192828283808080808080ff, 0x30504),
  (0x68c98a54564c4e192828283808080808080ff, 0x5324ac8848c002c481141204900884c0203100b03002a48c880c26c90856c0c1f2400c12406091054c4c182480c1220038c056c0dd4808c88244a5010422880581810282002894ad0452f40094a08b0240581042c08080321201d1000e8200503001032004140010500041400106),
  (0x68c98a54568c4d192828283808080808080ff, 0x98a08),
  (0x68c98a54570c4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21060000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x68c98a54570c4e132828283808080808080ff, 0x7d0205c0818d010c600462528082114400a22fa040b81031a0218c008ccb1010088c805818715058a981c50c4cd2a080c0320038c040a0800a24c8c0ccb101458848d2a080331201f040300c80446402c0c0038c040a0800a24710a31145200b0322c4240c03226c12e38900d0848680a438852e5880980098710a302da00145089f0421f8210bd10b1251320430330b00203145884989288c004cd904882a120180652b41102da00201c0080c490248b02202003202314802c0c15a1282a120e320b2045038a828300c8ab20890248028a1010188801898a0188205900b0318114803612702063404332c4043050c8b10913e08418064450a42285103e284ab30002c0c011197d020420504102884f5001564101d4400c03234a8205ec04100e005b4050686956410180652a418228510088c800e30e040cfa040f31106c08818264948124014508080c4400c449704c5c80c2e607ea400d52086588080581810282002893230332c4051621234a8200cc48180640223201606001c6020504005122ad8000643003604007180814100a06000a24028304bd00e5a8012941160480b02085810100061801122004140010500041400106),
  (0x68c98a54570d0c932828283808080808080ff, 0x94a08),
  (0x68c98a54968c4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a54968c4e132828283808080808080ff, 0x1902480442401018a2a4268fa0125c12954c0d91048c880cc710845884a280640d824cf10063a802e0a000db00b0240581042c08080190c00d8100a0c060a2030504065100328200061801122004140010500041400106),
  (0x68c98a64364c4e192828283808080808080ff, 0x252100548809484005120252400b090148998025264406565081b9201f0280079885210901aa200d150068891202904514010184d0048600161400b0dc8200a98980b03000e300051200186160492808a00a44c00289056c0c110985c102e702081c9400c4b00806402031770104b82080321201d1000e8200503001032004140010500041400106),
  (0x68c98a64368c4d192828283808080808080ff, 0xa8148050520612100b03180098540a244450501142001a0088480ac918068481109004062fa040e8024000618200981004c040610203057340199a08832880194100312201a8800d4100484801032004140010500041400106),
  (0x68c98a64370c4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a64370c4e132828283808080808080ff, 0x300130180a4c004c02031054c4c1a2248f821d54002aa08354020007180140c00144818064aa8082a8821544080061801122004140010500041400106),
  (0x68c98a64370d0c932828283808080808080ff, 0x122319850490064302214512313d604054141020305a0088c603001218159041ec40007e1043c08c054300190c00d8121222258141ac010d000c2b208060630110a4080c268024359001ac0405640400d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a64564c4d192828283808080808080ff, 0xf12001a8800d4100484801032004140010500041400106),
  (0x68c98a64570c4d132828283808080808080ff, 0x3504),
  (0x68c98a64570c8c932828283808080808080ff, 0x1202521828624090bc0901b0280d8104531010198180f060050290101929888032a201950403d400014440f4201810c00d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a64670c4c932828283808080808080ff, 0x1f0080),
  (0x68c98a64964c4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a64964c4e132828283808080808080ff, 0xd140454104a808a0c99041810c006430036040051264a828088c91f042972030b98185c84d550182b825d0028501142808882b825d00281003136482255303b52022d88412c425e0084a02422aa0322c424c88841810c22223360501e0084d81086802402f04633c200a1a98221300c4a4172230b1898ae0951f042a00580a9898c086000e30028180028900a0c01a280aa04c8b1094c094360501e00446002668014020125a00c0d00240101895541230212068820340880061801122004140010500041400106),
  (0x68c98a64968c4d132828283808080808080ff, 0x3504),
  (0x68c98a64968c8c932828283808080808080ff, 0x7410c8320900321801b02a8288511092240c4cc0482aa825442908a3080fd0000c86541411344240da2007e10222221510300c8240051163a0851f043b241149189aaa82340031e0084d814004828a34424114a406d1003682109148e0484d814022228360421e00845550403209005430120a21024608123020124302181810900d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a64970c4b132828283808080808080ff, 0x280888400c4a82826a2043c010940484d81400c0a40604300807008049200320080c51c0228e00968022155413fc001fc200fe0207b8083784111810900c43003604038220051100a0300061801122004140010500041400106),
  (0x68c98a64a68c4c932828283808080808080ff, 0x1f0080)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26415000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x68c98a8c362b0e1a2828283808080808080ff, 0x13b021280a201a120088980283000a1861014000619840486004604061040144800c8c01495011100889810492040b20050901d44184090c2028000c3308090c004c280a20c048840144101824006402018bf2003f8081575005e4400f02040ea08004140010500041400106),
  (0x68c98a8c364b0e192828283808080808080ff, 0x20190426a60030c300b11405098011984050080c2400340100c804058fc040c3d044f02080321201d1000e8200503001032004140010500041400106),
  (0x68c98a8c368a4e1a2828283808080808080ff, 0x117411020290c2c0b051118a048444440c04890019004052a0222000c32fa003af001b7800840613e810354440044247b01075c400aea003aa802a2822a8a0054504004140010500041400106),
  (0x68c98a8c368a8e192828283808080808080ff, 0x54504),
  (0x68c98a8c368b0d192828283808080808080ff, 0x106983505283a031514041349018581041a601c83140490a02422222205724202c0cc64044a448c205180030c82b09dc82101d0180c81815c908e4c0d1111002c0c00d097c820420308200a217c108368822e822a8a0819a80036820602440312201a8800d4100484801032004140010500041400106),
  (0x68c98a8c37094e1a2828283808080808080ff, 0x26612250144054301a6486d22414906084a48600260068300382400a120201c3e21022f821574100381881c0a40a0580483200d06007048014240403802a1836c40254302600266d080e6860749404280a2040a304014475103a48505a408806831494202a1813001336840734303a4a0214051008298200a2001860c04884452408070260b2dc5202928080906484a480be0855d040501441809101053007048014241005104060820308200a2400646d080e80888c004c0814620032020308200a257410525103808912b4116a104350123980932b031014180050c005031fc001f7000fd020408491ec041d74002ba80292820a4a08004140010500041400106),
  (0x68c98a8c37098e192828283808080808080ff, 0x740602418820d30015240482903a0912851050142021a1040a306024410184800684a408b000b0c4824e222003a092808a00445818a821805886024402c0c00a9258448b000b08408c1809100b03002a4804348021a1000c33e210255505280a12003201d01809052080c2080288080987130307406024189880900321201d1000e8200503001032004140010500041400106),
  (0x68c98a8c370a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c98a8c370b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a8c370b0e132828283808080808080ff, 0x31102),
  (0x68c98a8c370c4e0e2828283808080808080ff, 0x1001918a050280a20c0489686040380c5250130023100190101841005160c24c80188101843a08268c04f168200170204c2602a1235c005a6202180912d0c0807018a4a026002601018bf8003ee001fa040fb01075d000aea00574101d040800a240140c004140010500041400106),
  (0x68c98a8c370c8e0d2828283808080808080ff, 0x3a08),
  (0x68c98a8c370d0c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98a8c370d0d0d2828283808080808080ff, 0x604920100e14044401e8854141362406b1303c8b040084c8190600160c00b810090c109111f0083d6801340c08d424400a2237090e30122dc0426e821b7800abe00409091ec04117c10eb60015b4014a410525040c04880061801212004140010500041400106),
  (0x68c98a8c562a8e1a2828283808080808080ff, 0xb8a00),
  (0x68c98a8c564a4e1a2828283808080808080ff, 0x26e02290248200624bc084100c8200a22006201014b7c003af001a7a008c2a03e8103cc441a4a207b01061e8220030cdb1002da8029aa006d500a4a020354106141030a02004140010500041400106),
  (0x68c98a8c564a8e192828283808080808080ff, 0x33a00),
  (0x68c98a8c564b0d192828283808080808080ff, 0x806490831511062808a06812490829610140100c804058a7a008ae4861e8234a4041850400b030614040312201a8800d4100484801032004140010500041400106),
  (0x68c98a8c568a8d192828283808080808080ff, 0x98a08),
  (0x68c98a8c5708ce1a2828283808080808080ff, 0xea206c004c6a082005489286058005801a0c00a06083b0b82888a4a4030023364104b62033a8818d4c0f644049430201e1000f0400581801c0c002891c461580098751031a98180144b68407b2a00001861c46168088833182054300802880828804142ba880a40920401441028810051200323f8003ed001fa040f3110692881ec041b6a005250406141030a02004140010500041400106),
  (0x68c98a8c57098d192828283808080808080ff, 0x2520254044462022012190120c40e82415c90806861a841060162e64205011125202403618181110c4848c524a4692500d0c000c312b412b1303620220241881c831ec04107206024148080994a4101850400b030614040312201a8800d4100484801032004140010500041400106),
  (0x68c98a8c570a4d162828283808080808080ff, 0x614040180c004140010500041400106),
  (0x68c98a8c570a8c962828283808080808080ff, 0x614040180c004140010500041400106),
  (0x68c98a8c570a8e132828283808080808080ff, 0x31302),
  (0x68c98a8c570b0d132828283808080808080ff, 0x3504),
  (0x68c98a8c570c4d0e2828283808080808080ff, 0xb4a00),
  (0x68c98a8c570c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98a8c570c8d0d2828283808080808080ff, 0x14e400)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26190000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x68c98a8c662a4e1a2828283808080808080ff, 0x100511b440806830038240140c501241a01100806240064005090401441008cd7800dbc00575403ec04159504eb88015d4016d100004140010500041400106),
  (0x68c98a8c662a8e192828283808080808080ff, 0x3aa08402a48d000c340914a4c0e57400aba0094811751003a8101d4040a2220511042888080321201d1000e8200503001032004140010500041400106),
  (0x68c98a8c662b0d192828283808080808080ff, 0x8164040310101601b42002c0c00d0c00684857242a8a20ea200750203a80800312201a8800d4100484801032004140010500041400106),
  (0x68c98a8c664a4e192828283808080808080ff, 0x100c8200a280068020190080a5ee001df000ebc00775003cc441016064bd00575403f8081f6020c3d045654120321201d1000e8200503001032004140010500041400106),
  (0x68c98a8c668a4d192828283808080808080ff, 0x125012a02220115100583020a8210051340301200985004c1858101d142808a140444016060068480144404052f7000df8006de003f8081044247b0105514100312201a8800d4100484801032004140010500041400106),
  (0x68c98a8c6708ce192828283808080808080ff, 0x401446412268044040e2020704041444006408028820119fc001fa040fb0105654120321201d1000e8200503001032004140010500041400106),
  (0x68c98a8c67094d192828283808080808080ff, 0x40144741241084904126100190200a2080467f0007e810204248f6020d29041494100312201a8800d4100484801032004140010500041400106),
  (0x68c98a8c670a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a8c670a4e132828283808080808080ff, 0x1038810051340211800989004cd7008040e2020118200a268060240130a009804052f7000ace807d8082b2a0918d800c4c080061801122004140010500041400106),
  (0x68c98a8c670b0c932828283808080808080ff, 0x10051040e20401441008cea200750203a808031b001898100d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a8c670c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98a8c670c4d0d2828283808080808080ff, 0x10051340221a0090d000c320915bc0055f002b5a01f60208be08563413ad80056d005290400061801212004140010500041400106),
  (0x68c98a8c670c8c8d2828283808080808080ff, 0x80289a0110d0048680065b9003d8082b1a09a622000e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98a8c962a8e162828283808080808080ff, 0xaba01),
  (0x68c98a8c962b0d162828283808080808080ff, 0x8049300230f42040340caf200ab68079a0827b101fc040f70106ac8228da09bd0802a2808014440180c004140010500041400106),
  (0x68c98a8c96494e1a2828283808080808080ff, 0xd02480113234c82c5c04dd900833302a4a20501140d2a080281899809c4d04d6c4052b0310814c10031020125b601034c82927415d92001029808049100310192880884ca02287c42046a607494404a10c0325101109980058b88813b2402e202402c0c918198c541057242011320141800e090622452b031191090c5440600640340c0051100703002264028300028900d06062a094045088029300130d02493301389a09ad8808622440341801c1200a0600284801430f7000ef80075d002aea01fa040810923d80820030cdb1002da80292808a4a08004140010500041400106),
  (0x68c98a8c96498e192828283808080808080ff, 0x15504a9621915c128ce8001d8083102218809032090190180321201d1000e8200503001032004140010500041400106),
  (0x68c98a8c964a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x68c98a8c964b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a8c964b0e132828283808080808080ff, 0xc680cca10845084a9680a3150200c86001448014446b82125e02f3a002ac823d60096b10482450896a0bce400e70201a440a80889ec041016064d90466c420b62105350403a0311704a942181910c0c44480360400a2201606001c6005030005120141825a820100c88b825c2028010948100c80405818889006c080144402c0c0038c00a06000a2430032191091a44100061801122004140010500041400106),
  (0x68c98a8c964c4e0e2828283808080808080ff, 0x200a260046030491a24180343000b8234486268045c1410e080c3d0c04e86075041200511322030d82400c1228ba08f04211801194048436082705010644240030c1b181ad88080701896212600465210914941140484360820c884807610034300111900e030050600030c0140c7b80077c003ae80157500fd0207d8082ae821db1002da80000a240140c004140010500041400106),
  (0x68c98a8c9688ce1a2828283808080808080ff, 0xc002c6c80480724403824c540462812151441c044800a120c448800619b42035a1818d4c0d8009875102d9009300132808a0038241801900a0c00286003418f6800fd02057540140444020a255110011091ec0413aa802a2822a8a0054504004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25650000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x68c98a8c96898d192828283808080808080ff, 0x80693d8082c404860046110230cc24a2692531492d012428090810584100d20ae4841d03088888016062a28080342400a22064067c820420124a8a0819a800c4088620240312201a8800d4100484801032004140010500041400106),
  (0x68c98a8c968a4d162828283808080808080ff, 0x28088808848f60208d8c0d930107610201a061d94015141154500aa208450048014440180c004140010500041400106),
  (0x68c98a8c968a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a8c968a8e132828283808080808080ff, 0x190212644061a609066604028181910903a03320424c880c34c120ccc08050303221201606451049574022ba21dd10000643003605aaa0054504551400a8a0944440a22085110100061801122004140010500041400106),
  (0x68c98a8c968b0d132828283808080808080ff, 0x3504),
  (0x68c98a8c968c4d0e2828283808080808080ff, 0xaca00),
  (0x68c98a8c968c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98a8c968c8d0d2828283808080808080ff, 0x440a410051010190c82496e021374109b8484c82446e12144444300230643094644018d0150114064a0910052600265a808cc824864122e0224644823000b133103e6220519102808a06650499809c4d04c6660432122c88090802890019133103c880c0c848b22024a8a2006412002c900484800a22012187b800411091ec041a32022a28200061801212004140010500041400106),
  (0x68c98a8c9708ce162828283808080808080ff, 0x1fc001),
  (0x68c98a8c97094d162828283808080808080ff, 0x1fc001),
  (0x68c98a8c97098c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a8c97098e132828283808080808080ff, 0x7b010528630c4142024323a018cf22041b4194990c80cc6000e300051200c86184188150c190212a02420842904014590212a024204024800e300051204038082a0820b087910215c12806c080144402c0cc50280c541000e300051204038240948080999a411dd008010d20f220410584880295012104014479102082c244014a80908100920038c001448100e0c4044400640201c1880888408cc500c006430198180051247504935416b282069825199810c8a086442420a88105410088c81d0182118210051040248f20447130302ca200643003604080702006264084a80908210a40038c080288100e190212a024204024800a240434804038082a084014410092082c21e4409344242b82500d8100288805818005122aa828c5411204a40404c200624a018b00130102982006204024bf00831e411f602082a180080998a050cd208ee804188019100526202230023108119b2202c81444e008aa0b0010584019896c8a004154020a88dd10008429270025404841005144014988088c008c420466c880b2051138022a82c0082a8041510210a4082c804161066605b2280dd1004e004a80908100920038c00a06000a2402830fd000fe02040061801122004140010500041400106),
  (0x68c98a8c970b0b132828283808080808080ff, 0x2a0a098c840064284a01882012408070c206061022128425840902006261014180118200a2e70201ccc0557042c6a09631849c4c0c19060611440028904161020124400c4064280e680c4230839303065091ac094c6a0a30a12fe000f71007f0103dc041ae20880c43003604038220051100a0300061801122004140010500041400106),
  (0x68c98a8c970c4b0e2828283808080808080ff, 0x1fc001),
  (0x68c98a8c970c8b0d2828283808080808080ff, 0x13941133282df1003d8082ae82151d04d3110063404018320051100a0300061801212004140010500041400106),
  (0x68c98a8c970d098e2828283808080808080ff, 0x29282064a04024320018600848800a240140c004140010500041400106),
  (0x68c98a8ca62b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a8ca62b0e132828283808080808080ff, 0x100c584048959018acc0f544046b82134d80006430036040283007e102a2809505042118210051001449574022ba21c75002ba800d2205d4400ea0407501001d41150480a82085410100061801122004140010500041400106),
  (0x68c98a8ca6494e192828283808080808080ff, 0x681240018602019008491ec04117c10c6d0454f400a4a08a8240541042a08080321201d1000e8200503001032004140010500041400106),
  (0x68c98a8ca64c4e0d2828283808080808080ff, 0x3a08),
  (0x68c98a8ca688ce192828283808080808080ff, 0x54504),
  (0x68c98a8ca6894d192828283808080808080ff, 0xca08),
  (0x68c98a8ca68a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a8ca68a4e132828283808080808080ff, 0xd71005410100061801122004140010500041400106),
  (0x68c98a8ca68b0c932828283808080808080ff, 0x17c211054102218100585d440007510750203a80811441819a80040e601d41021182080c908028aa090150410a820200d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a8ca68c4c8e2828283808080808080ff, 0xaca00),
  (0x68c98a8ca68c4d0d2828283808080808080ff, 0xaca00),
  (0x68c98a8ca68c8c8d2828283808080808080ff, 0x12b01232092541202a0821504040641200e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98a8ca7094c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a8ca7094e132828283808080808080ff, 0x421444c8a44a08880a86004232010530100e020aa04214400643003604400c40141800144840145ee0011dc10ef80054f403f8081021247b01045f043a6a002ca822ba8014941150480a82085410100061801122004140010500041400106),
  (0x68c98a8ca70c4b0d2828283808080808080ff, 0xa7a01)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 27000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x68c98a8ca70d098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98a8cc62b0d132828283808080808080ff, 0x3504),
  (0x68c98a8cc648ce192828283808080808080ff, 0x33a00),
  (0x68c98a8cc6494d192828283808080808080ff, 0x82a8040145900c08802c2401606344140450005111a9412808a06812400186020193f8003f4081021247b0104058302b9215ad00529011494100312201a8800d4100484801032004140010500041400106),
  (0x68c98a8cc64a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a8cc64a4e132828283808080808080ff, 0xa02227b01056d401362105b1081b54006542069104195040354100061801122004140010500041400106),
  (0x68c98a8cc64b0c932828283808080808080ff, 0xc8824195080c8848d2049d4400aa20865020328081140184a00c00d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a8cc64c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98a8cc64c4d0d2828283808080808080ff, 0x200a2c80445b8402948086c12018d040304880061801212004140010500041400106),
  (0x68c98a8cc688cd192828283808080808080ff, 0xa022800b03008284c004c320924ec047a09011b41117890894c8e7e0033b8011dd00fe020411091ec0411dc10ae6801514100312201a8800d4100484801032004140010500041400106),
  (0x68c98a8cc68a4d132828283808080808080ff, 0x3504),
  (0x68c98a8cc68a8c932828283808080808080ff, 0x46884820918200a21005104026228831fc001fc1008ee807f01022ba219d5002ea80151411d4400ea0407501028888144410a220200d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a8cc708cc962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a8cc708ce132828283808080808080ff, 0x180099ec0419d208835411754019a800cd00826a0206542065104328810ca8200061801122004140010500041400106),
  (0x68c98a8cc7094d132828283808080808080ff, 0x3504),
  (0x68c98a8cc7098c932828283808080808080ff, 0x64424210a40150c028148801880404c082460802884014410098fe000fe0207a8801d4080ea02000d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a8cc70a4b132828283808080808080ff, 0x1fc001),
  (0x68c98a8cc70c498e2828283808080808080ff, 0x7f0004cc20830a12688062928080560400a226cc044b008ba201066102e8a00744202a2820024320018600848800a240140c004140010500041400106),
  (0x68c98a8cc70c898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98a94368a4e192828283808080808080ff, 0x110c068824a02285011100581854502e7020cae084006198a0480442401014aa8a005450418a8203e8001e4200321201d1000e8200503001032004140010500041400106),
  (0x68c98a9437094e192828283808080808080ff, 0x1e0a0a943020a989a508306024801522001862aa0930d4118421895a10cad044058490f41118a8203c8401f0400321201d1000e8200503001032004140010500041400106),
  (0x68c98a94370c4e0d2828283808080808080ff, 0x3a08),
  (0x68c98a94370d0c8d2828283808080808080ff, 0x62c24149048200a4176109d14161e823ec40000b06005c0ad09016e401600262c8a0fd880026323199810c94086412430a0c021b2012180a028992093c004c292030140c40486040064040a31091108488802131200320090902088c0814608029020308101828da08fb010064a080ea201809200e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98a94564a4e192828283808080808080ff, 0x2019002a4400512a022830013120490042580403201014a5e8030f41115c12da1010d00480321201d1000e8200503001032004140010500041400106),
  (0x68c98a94568a4d192828283808080808080ff, 0x98a08),
  (0x68c98a945708ce192828283808080808080ff, 0x190490084980414480068000c3040148200a408144040a0bf8003ec4012a1817c82065e803f4081f6020cad046da8000321201d1000e8200503001032004140010500041400106),
  (0x68c98a9457094d192828283808080808080ff, 0x94208),
  (0x68c98a94570a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a94570a4e132828283808080808080ff, 0x1005265090228425404440141800144b2840431904a022845084862605404444812401014b9888368440e6220801448050314045038a82954c0f084a0c004c0202965090328404319048a109501210080a4400c40051145084ad08083b82118c500c2c2061218211841085100643005818005120111900a0c001444200a408141040a200061801122004140010500041400106),
  (0x68c98a94570b0c932828283808080808080ff, 0xd09080ea100640c00a861c104914218600462508622842410598a0248501210423081018c00511080290c00c80444cca12061030208130c008c4204c4508486260410598a02485012104111821184080c600288840148102880814100d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a94570c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98a94570c4d0d2828283808080808080ff, 0x16a400),
  (0x68c98a94570c8c8d2828283808080808080ff, 0x16c400),
  (0x68c98a94670c4c8d2828283808080808080ff, 0x40344d00886800619048ad082026323b420203a880610483080c0701100e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98a94964c4e0d2828283808080808080ff, 0x3a08)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24885000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x68c98a949688ce192828283808080808080ff, 0xd10494045034406501140110c00030c020a10221205704bfc001fa20080b030a8a05f20819ba00fd0207d8083334113aa80551400a8a080321201d1000e8200503001032004140010500041400106),
  (0x68c98a9496894d192828283808080808080ff, 0xca08),
  (0x68c98a94968a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a94968a4e132828283808080808080ff, 0xd8162a022a8a015441018a824500480061801122004140010500041400106),
  (0x68c98a94968b0c932828283808080808080ff, 0x33500),
  (0x68c98a94968c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98a94968c4d0d2828283808080808080ff, 0x5b80858011811282080490084c92a60791202c88097c1206c4901f4081f6020dc9400eca01624041928200583002e0402430065100328200061801212004140010500041400106),
  (0x68c98a94968c8c8d2828283808080808080ff, 0xe8a0864404aa082564404764003b010159040640240641200e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98a9497094c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98a9497094e132828283808080808080ff, 0x15233020a60088c803218200a400511010920100e0028300a9898846108018914212a0242300231085102118402121100310201251e411cf0086f8007748027b401fc040f7010674823794003ca800c54100061801122004140010500041400106),
  (0x68c98a94970c4b0d2828283808080808080ff, 0x1fc001),
  (0x68c98a94970d098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98a94a68c4c8d2828283808080808080ff, 0xfa00),
  (0x68c98a94c64c4c8d2828283808080808080ff, 0x3020a4c004c0442601814804a4802522a0228022130080c5ec041a9a08da1010d00480c1240609100e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98a94c68a4c932828283808080808080ff, 0x100522a20932012002a1801509022180080a41029210052040263f8003dc041fc04000d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a94c7094c932828283808080808080ff, 0x71092a60940542401b0215e108388495304a00a2255c10c7904528431fc001bd200f7010674823f8400fc04000d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98a94c70c498d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98a95168a4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98a95168a4d0d2828283808080808080ff, 0x44c0cc0581801832020293a0122f40433a82100b06005c08048611d012544063001330a0251701302921010148014457e001cf800d7c007f010208848ee020e748013b401624044c5040c04880061801212004140010500041400106),
  (0x68c98a95168a8c8d2828283808080808080ff, 0xa880cc084904824a360253a12189191ba2022e424126510c004c08223020145fc001fc040f341064e8223aa21f602026e8013144098a08a222051104288808301241809100e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98a951708ce0d2828283808080808080ff, 0x3a08),
  (0x68c98a9517094c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98a9517094d0d2828283808080808080ff, 0x16a400),
  (0x68c98a9517098c8d2828283808080808080ff, 0xc084960026280920120920805102818aa4245800586202446814008099fc001fc040c6d047d8801ec0400129266c04149018301241809100e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98a95170a4b0d2828283808080808080ff, 0x52260882306030810a828e0095011123a822c004cce8080201c100190301a03d090f74005f5002bb8014dd00fe0207b8082ba82149d048ca48060244018320051100a0300061801212004140010500041400106),
  (0x68c98a95170b098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98a95170c470d2828283808080808080ff, 0x1fc001),
  (0x68c98aa4368a4d192828283808080808080ff, 0xa8808),
  (0x68c98aa43708ce192828283808080808080ff, 0x54104),
  (0x68c98aa437094d192828283808080808080ff, 0xa4a08),
  (0x68c98aa4370a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98aa4370a4e132828283808080808080ff, 0xe2a0b1441218c820c4c0a540600c03201418628240150c00071884058127416a88205014420062610920108c80c0320111961084b988832b0231898128212280888501442006201014a0812429d05189814a80c01a225080b0820490300c804464028300140c08228041110101820710900b03000a240190c00d814aa08155040aa808aa2801514100061801122004140010500041400106),
  (0x68c98aa4370b0c932828283808080808080ff, 0x132213280a20c4c0a808892e411564106b004388901c4440c4831c102610813016319088514394444d6120fd0085049140510190c089865c2028140510190c1000d01114c428248801880190c00d810822800360420888080c20406094d41002a180503101016359001ac0405640400d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98aa4370c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98aa4370c4d0d2828283808080808080ff, 0x54120807a0803b0400b060090c00164810182005116d4806dc0426e8217a900ad680441111f4081f60208be0875b000ada00a52082928200061801212004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25425000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x68c98aa4370c8c8d2828283808080808080ff, 0xa824940152c002c1d1034a02846480c2b2820ce8115d04225c0d00b066041494901804162020320bb086e880a005123a282cad047d8801ec040a622000e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98aa45708cd192828283808080808080ff, 0x30a08),
  (0x68c98aa4570a4d132828283808080808080ff, 0x3504),
  (0x68c98aa4570a8c932828283808080808080ff, 0x30a08),
  (0x68c98aa4670a4c932828283808080808080ff, 0x1005854049082049082281a011148064a022261084b50030a881811149340210054243080cd4050040e09a0108c004c4802661084b9888306313a0222010148634100e5100700900d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98aa4968a4d132828283808080808080ff, 0x3504),
  (0x68c98aa4968a8c932828283808080808080ff, 0xa8808),
  (0x68c98aa49708cc962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98aa49708ce132828283808080808080ff, 0x50600281808049082223f010204144ee020d75000baa000190c00d814aa08155040aa808aa2801514100061801122004140010500041400106),
  (0x68c98aa497094d132828283808080808080ff, 0x3504),
  (0x68c98aa497098c932828283808080808080ff, 0xcc0c050293101200543002a12104500416400542401b020051108222020125fa00155c10e6904524627ba0100660600a848411401009205029310113f8003f8081f602000d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98aa4970a4b132828283808080808080ff, 0x80a540444f50207e800655841dc401a0242082223f0103dc041d1504faa002ba8005d500d44106a2022a8a01544108a00900c43003604038220051100a0300061801122004140010500041400106),
  (0x68c98aa4970c498e2828283808080808080ff, 0x1f9001),
  (0x68c98aa4970c898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98aa4a7094c932828283808080808080ff, 0xa4a08),
  (0x68c98aa4a70c498d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98aa4c708cc932828283808080808080ff, 0x106313a2282212c676014032a200f608ee200320110441841840c00a8484111010098dc04003c0897101032a0807a8000d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98aa51708cc8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98aa51708cd0d2828283808080808080ff, 0xa7a00de8087e050230a80fc040aea0852a607cc441a5220770104770430f41123382ee6001734015e400a520800583002e0402430185100c28200061801212004140010500041400106),
  (0x68c98aa5170a498e2828283808080808080ff, 0x2ba80f701079a0834d41123a82859c0ebc8005e5002b2810c288061410024320018600848800a240140c004140010500041400106),
  (0x68c98aa5170a898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98aa52708cc8d2828283808080808080ff, 0x2a682040544208a0080523c02202c647584102a09243d047f01015e4001841200e8200644400b24005110080c80061801212004140010500041400106),
  (0x68c98aa5270a498d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98ac437094c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98ac437094e132828283808080808080ff, 0x228a01005808a2804016010184080c1618c262a607aa800a8282350c0128610d41044a1814a00c005060aa820d50085a10400061801122004140010500041400106),
  (0x68c98ac4370c4b0d2828283808080808080ff, 0xaf801),
  (0x68c98ac4370d098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98ac457094d132828283808080808080ff, 0x3504),
  (0x68c98ac457098c932828283808080808080ff, 0x1981800a22342126a884314425684802a08664084a809098a212b42401504302031990212a0242040a2020504ab821d520883303001444684249402802814988089684104a18400d4100622400718002890080c80061801122004140010500041400106),
  (0x68c98ac4570a4b132828283808080808080ff, 0x151060d010ca228165080a2842528030b4210001c625006194202002897f0007d8803f208137a00fd0207d80836d400b420800c43003604038220051100a0300061801122004140010500041400106),
  (0x68c98ac4570c498e2828283808080808080ff, 0x6d00481c8485190d24c86fd000f52821c980864c065b90012944056b00d400c00f4100521802b0254418744420dc841684100721125282250060024320018600848800a240140c004140010500041400106),
  (0x68c98ac4570c898d2828283808080808080ff, 0x16c400),
  (0x68c98ac4670c498d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x68c98b0c36870d192828283808080808080ff, 0x19060062440351001a820120600484801032004140010500041400106),
  (0x68c98b0c37070c962828283808080808080ff, 0x240c0080c8014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21645000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x68c98b0c56470d192828283808080808080ff, 0x19060062440351001a820120600484801032004140010500041400106),
  (0x68c98b0c57068c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98b0c57070d132828283808080808080ff, 0x3504),
  (0x68c98b0c66270d192828283808080808080ff, 0x19060062440351001a820120600484801032004140010500041400106),
  (0x68c98b0c67070c932828283808080808080ff, 0xc818c4882880aa1940490308523c0c0160610b030250451042290c0309a0212a0242280a09405041008cc7208a35097180306b0229105118428ba0900f010490049741011e05006018268006280a09a010801b020260601a8800c4300621201a8200c44800e3004818002890080c80061801122004140010500041400106),
  (0x68c98b0c96270d162828283808080808080ff, 0x7820),
  (0x68c98b0c96470c962828283808080808080ff, 0x240c0080c8014440180c004140010500041400106),
  (0x68c98b0c96868c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98b0c96870d132828283808080808080ff, 0x3504),
  (0x68c98b0c97070b132828283808080808080ff, 0x9060048180051100a0300061801122004140010500041400106),
  (0x68c98b0ca6270c962828283808080808080ff, 0x240c0080c8014440180c004140010500041400106),
  (0x68c98b0ca6870c932828283808080808080ff, 0x554256820618e08d5141073500300c1341032e0104a0282a8240541042a080801b020260601a8800c4300621201a8200c44800e3004818002890080c80061801122004140010500041400106),
  (0x68c98b0cc6268c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x68c98b0cc6270d132828283808080808080ff, 0x3504),
  (0x68c98b0cc6470c932828283808080808080ff, 0x8d8256a10c8acc0cd22044950d02a86435096a08314842446c12ec0840d220801b020260601a8800c4300621201a8200c44800e3004818002890080c80061801122004140010500041400106),
  (0x68c98b0cc6868c932828283808080808080ff, 0x5504),
  (0x68c98b0cc7064b132828283808080808080ff, 0x250900a0300061801122004140010500041400106),
  (0x68c98b0d16270d0e2828283808080808080ff, 0x7410),
  (0x68c98b0d16470c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x68c98b0d16470d0d2828283808080808080ff, 0x5a08),
  (0x68c98b0d16868c8e2828283808080808080ff, 0x22120080c800a240140c004140010500041400106),
  (0x68c98b0d17064b0e2828283808080808080ff, 0x8a44040320051100a03000a240140c004140010500041400106),
  (0x68c98b0d17068b0d2828283808080808080ff, 0x9c018280921405046014408541030190100e0800c8080510720ccac24bf90014fc00fc0a0537403f8081fc020a4e8269882003e080338201a0c0082640640c00c1900583002e04044300051100a0300061801212004140010500041400106),
  (0x68c98b0d1707098e2828283808080808080ff, 0x800c8080514e008b82090a0248614a26f0040c028808070fc040fe0104e420405b0801e820150c0084640580c0121900a43005604048300018600848800a240140c004140010500041400106),
  (0x68c98b0d26470c8d2828283808080808080ff, 0x5a08),
  (0x68c98b0d26868c8d2828283808080808080ff, 0x701249004955120280920601441006102212131018a0282a02481c049240124100a4fc040fe0106a8808017020260600e0600644406510030920184880164804424005110080c80061801212004140010500041400106),
  (0x68c98b0d27064b0d2828283808080808080ff, 0x2c0900a0300061801212004140010500041400106),
  (0x68c98b0d2707098d2828283808080808080ff, 0x5a08),
  (0x68c98b0d4706498e2828283808080808080ff, 0xc8440140c004140010500041400106),
  (0x68c98b0d4706898d2828283808080808080ff, 0x6504),
  (0x68c98b0d8705898d2828283808080808080ff, 0xc60801212004140010500041400106),
  (0x70d18a2c362b0e1a2828283808080808080ff, 0x30302),
  (0x70d18a2c364b0e192828283808080808080ff, 0x30302),
  (0x70d18a2c368a4e1a2828283808080808080ff, 0x30302),
  (0x70d18a2c368a8e192828283808080808080ff, 0x30302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x70d18a2c368b0d192828283808080808080ff, 0x30302),
  (0x70d18a2c37094e1a2828283808080808080ff, 0x30302),
  (0x70d18a2c37098e192828283808080808080ff, 0x30302),
  (0x70d18a2c370a4e162828283808080808080ff, 0x30302),
  (0x70d18a2c370b0c962828283808080808080ff, 0x30302),
  (0x70d18a2c370b0e132828283808080808080ff, 0x30302),
  (0x70d18a2c370c4e0e2828283808080808080ff, 0x30302),
  (0x70d18a2c370c8e0d2828283808080808080ff, 0x3a08),
  (0x70d18a2c370d0c8e2828283808080808080ff, 0x30302),
  (0x70d18a2c370d0d0d2828283808080808080ff, 0x30302),
  (0x70d18a34362b0e192828283808080808080ff, 0xfa00),
  (0x70d18a34368a4e192828283808080808080ff, 0x110c185012a44120c0431408b0688246a220029131808a0c044401606151408c00980884802029351400a8a080fa00079080c0c10606040321201d1000e8200503001032004140010500041400106),
  (0x70d18a3437094e192828283808080808080ff, 0x500293e8103484240161223d0461704b8f800c78081d0c00e82080f21007c100c0c10606040321201d1000e8200503001032004140010500041400106),
  (0x70d18a34370c4e0d2828283808080808080ff, 0x3a08),
  (0x70d18a34370d0c8d2828283808080808080ff, 0x6060801212004140010500041400106),
  (0x70d18a34562a4e1a2828283808080808080ff, 0x19f001ee020f341006061030302004140010500041400106),
  (0x70d18a34562a8e192828283808080808080ff, 0x1148402c0c00a9202018800a2419b0387c1083448b3e0039b8008dd0046e08188880c4410622020c0c20606040321201d1000e8200503001032004140010500041400106),
  (0x70d18a34562b0d192828283808080808080ff, 0x80b008062e7020c3e087cc8019d8008ed000c0c20606040312201a8800d4100484801032004140010500041400106),
  (0x70d18a34564a4e192828283808080808080ff, 0x1014a9008948024cb80825c8433e0038f40147a088c0c20606040321201d1000e8200503001032004140010500041400106),
  (0x70d18a34568a4d192828283808080808080ff, 0x342400a22022a100b060110c004052e70208c0c20606040312201a8800d4100484801032004140010500041400106),
  (0x70d18a345708ce192828283808080808080ff, 0x424c40068040a0a8014944124c40282c8867908414842499504d1049364122333103229283548002a48037100689102a123e41030f8210ad81810931001a010282a0052510493100a01531301606001449001a1400a4a20924aa0339a0800a0580482942e097b808388050020a1010513e8102743003a0820c0c20606040321201d1000e8200503001032004140010500041400106),
  (0x70d18a3457094d192828283808080808080ff, 0x9405818106022160120a402c0c00d0c002c9080188800d00051140038020504641441024c0c08300581801a180059200288a001c0800d008141080233e8103ca4000212172810394040ca4103a1800c0c20606040312201a8800d4100484801032004140010500041400106),
  (0x70d18a34570a4c962828283808080808080ff, 0x31a08),
  (0x70d18a34570a4e132828283808080808080ff, 0x6061001122004140010500041400106),
  (0x70d18a34570b0c932828283808080808080ff, 0x6061001122004140010500041400106),
  (0x70d18a34570c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a34570c4d0d2828283808080808080ff, 0x3c50228834188818782c00c50600164914a2006d1000288802e0400512820510368202212404a600109900b03000a24603441024c381223940400da0807092620142081454a02431a82802c92294400da2000511005830221242008c025300101898098000a2200b0604424880188800d0e5040778007b8082ca4044882c5309841b4408a49031192954c0c62c10314182a19153a0879404000b2401212002888048602008c0814172900394080ca410181060c0c080061801212004140010500041400106),
  (0x70d18a34570c8c8d2828283808080808080ff, 0x1cc040),
  (0x70d18a4c362b0e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18a4c36894e1a2828283808080808080ff, 0xca08),
  (0x70d18a4c36898e192828283808080808080ff, 0xa4c4e111403011210049040609e090030504016060c1408190180321201d1000e8200503001032004140010500041400106),
  (0x70d18a4c368a4e162828283808080808080ff, 0x74500),
  (0x70d18a4c368b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a4c368b0e132828283808080808080ff, 0xe808),
  (0x70d18a4c368c4e0e2828283808080808080ff, 0x60a040140c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x70d18a4c368c8e0d2828283808080808080ff, 0x3a08),
  (0x70d18a4c37094e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18a4c370d0b0d2828283808080808080ff, 0x31302),
  (0x70d18a4c56298e1a2828283808080808080ff, 0x11f801ee020f341061f0421ea09004140010500041400106),
  (0x70d18a4c562a8e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18a4c562b0d162828283808080808080ff, 0x1ee001),
  (0x70d18a4c56494e1a2828283808080808080ff, 0x3e8007b6002102c20014480581802232014180050c001444322220111900e09001648014240051140038192821480c0181092003404234401c0c00289002c900284800a228007000a0604012410282081441a5411400a404242a40227d8007e8103c9400e4820000c3168404c9404004140010500041400106),
  (0x70d18a4c56498e192828283808080808080ff, 0x40b1624489880b054248a40a145a037900a14c84060228010130e260654302672081504314c8332621966282ad8036626078e410672026cc08327041a3210d0809520091568228f4118dc1085a834674000ec0418109032090190180321201d1000e8200503001032004140010500041400106),
  (0x70d18a4c564a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18a4c564b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a4c564b0e132828283808080808080ff, 0x24a235c0a0430702c005800b0300321801b0201418001449809081018c081445c420e2f403a641138981ccc80e6260736a00d310845a822821446450ce4028424288654100e40cc30285c4214d2a0874504a085150029090149000e06022831103006e201188c01418001c6180908a0052f884093541400a25000e00202c00a06020318200920814101094a90089f6001fa0408c08480061801122004140010500041400106),
  (0x70d18a4c564c4e0e2828283808080808080ff, 0x4cc261028804ec2b01140911194c140188c20221301828806252a405001018a90181480840609100a0602031830212081440816098211948024020315201106042401704602426d800a6c405f1081081440802486c606028300140c00288807019f6001fa0408c4c0800a240140c004140010500041400106),
  (0x70d18a4c5688ce1a2828283808080808080ff, 0x3ba003dc041e6820f95001c8a0064504004140010500041400106),
  (0x70d18a4c56898d192828283808080808080ff, 0xef000f701079c0800312201a8800d4100484801032004140010500041400106),
  (0x70d18a4c568a4d162828283808080808080ff, 0x1de001ee020f38107cc800e450072208290048014440180c004140010500041400106),
  (0x70d18a4c568a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a4c568a8e132828283808080808080ff, 0x5510900b03000a258a030acc0254641237402028308dc10806430036058a8207228019141188880c4410622020c08480061801122004140010500041400106),
  (0x70d18a4c568b0d132828283808080808080ff, 0x3504),
  (0x70d18a4c568c4d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x70d18a4c568c8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a4c568c8d0d2828283808080808080ff, 0x31202),
  (0x70d18a4c5708ce162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18a4c57094d162828283808080808080ff, 0x2a984594808b4208602222d08086042403704c403001092006818037040212400d030048600030c01212770107e4103ca080f7000fd0207d8083ca400e5020329040014440180c004140010500041400106),
  (0x70d18a4c57098c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a4c57098e132828283808080808080ff, 0x2ca20201c1c0a2188060021a4620181c0a2000512c402830114008098ea4111998145e016ab00804348c4030381442a3049c84400720c001c6005030005120141847e006aa20917a0187c1085e824aaa0a713032a0860c08480061801122004140010500041400106),
  (0x70d18a4c570b0b132828283808080808080ff, 0x158c24190600ca12c404804063040124400c4c402850029019425080b02006262014310061530840641804c2906a6061018c08144040a0bf8003ec401fa040fb0105d8822535051810900c43003604038220051100a0300061801122004140010500041400106),
  (0x70d18a4c570c4b0e2828283808080808080ff, 0x80c600e062a4309ac01060242005c10006180342405826018d0a5d0424b5051a58181290b10181880a096011100310080c514a028a4117c4204205102009229a82eb00400c68988050c40184528080684914822f884095cc04a74124b20d25a8294c834e86060381800b82000c3060425fc001fa040ba504758080313020051100a03000a240140c004140010500041400106),
  (0x70d18a4c570c8b0d2828283808080808080ff, 0x31202),
  (0x70d18a4c570d098e2828283808080808080ff, 0x40b041018c28c4680288a80148c108cb9081cc8c0ea620b880c0840582202c02031810288100493ad004d6a027330174a0885e824c6a0a53505189840c4c0860424024320018600848800a240140c004140010500041400106),
  (0x70d18a4c66294e1a2828283808080808080ff, 0xd7800fd0207e2103ec04159a089c5414194100ca02004140010500041400106),
  (0x70d18a4c66298e192828283808080808080ff, 0x229019a900254809351010a80180321201d1000e8200503001032004140010500041400106),
  (0x70d18a4c662a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18a4c662b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26415000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x70d18a4c662b0e132828283808080808080ff, 0x80b0400c410049040231a8808c04445710803a8437c003b64017b200fd0207d8082b641138a8283a8200061801122004140010500041400106),
  (0x70d18a4c66494e192828283808080808080ff, 0x2a44d040c2a10628014860e08c04500018601090a9008948024d380829c8421f0420321201d1000e8200503001032004140010500041400106),
  (0x70d18a4c664c4e0d2828283808080808080ff, 0x3a08),
  (0x70d18a4c6688ce192828283808080808080ff, 0x125213a0052391040082840a0588445008428a001c00886008452080248401241008c0d506ff0007e8803f4081ee020b91400c8a080321201d1000e8200503001032004140010500041400106),
  (0x70d18a4c66894d192828283808080808080ff, 0xca08),
  (0x70d18a4c668a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a4c668a4e132828283808080808080ff, 0x6c0b15040e4500722082900480061801122004140010500041400106),
  (0x70d18a4c668b0c932828283808080808080ff, 0x2001c0040581818c088288401241008c2a20673810637403f108187d00c2e8863941323303fa200fd0204e2a0bdc0400750400d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18a4c668c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a4c668c4d0d2828283808080808080ff, 0x62e0002430065100328200061801212004140010500041400106),
  (0x70d18a4c668c8c8d2828283808080808080ff, 0x510181808a008262020b1022180080c95c04018a8847208062e00313020641200e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a4c67094c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a4c67094e132828283808080808080ff, 0x2011820092702c06201431006001b02014185b400e56046042481838400144b5e0036f0018fc00c5e8046f40375101f82409d5404ea60237301fa040fb01061f04217a0938a828d4c0c0061801122004140010500041400106),
  (0x70d18a4c670c4b0d2828283808080808080ff, 0x81c2080248401241008cd60200c5c0062604018320051100a0300061801212004140010500041400106),
  (0x70d18a4c670d098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a5436894e192828283808080808080ff, 0xca08),
  (0x70d18a54368c4e0d2828283808080808080ff, 0x3a08),
  (0x70d18a5456294e1a2828283808080808080ff, 0x109200848410288ee040f34105c0880095440028900b030044640283040068000c31168a2038240059220034000618400c4fa040840a23b8103cd0418dc10b8110018444042488007000d8480164800512cf001000c313c4041028801a0c00e090050300142400a18778007b80839e800f0a0078420239400e048070208381010194100ca02004140010500041400106),
  (0x70d18a5456298e192828283808080808080ff, 0x202602018bb8082a7411a24126cc04405848b34110f504e6e002374011b82070240381041c08080321201d1000e8200503001032004140010500041400106),
  (0x70d18a54562a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18a54562b0c962828283808080808080ff, 0x1fa01),
  (0x70d18a54562b0e132828283808080808080ff, 0xb3601400640111901a1200321801b02014185c42152842460444022261003102050400512ef000ef8007e21021fa01fa04082018bb80831b8218f50027a8001d410e0480702083810100061801122004140010500041400106),
  (0x70d18a5456494e192828283808080808080ff, 0x10922900c14802470240381041c08080321201d1000e8200503001032004140010500041400106),
  (0x70d18a54564c4e0d2828283808080808080ff, 0x3a08),
  (0x70d18a545688ce192828283808080808080ff, 0x64504),
  (0x70d18a5456894d192828283808080808080ff, 0xca08),
  (0x70d18a54568a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a54568a4e132828283808080808080ff, 0x2c0c002896280c01c425598040141846e086e220a71505cf100006430036058a8204a109391400c8a08e0480702083810100061801122004140010500041400106),
  (0x70d18a54568b0c932828283808080808080ff, 0x40a09c0900e04107020200d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18a54568c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a54568c4d0d2828283808080808080ff, 0x4cb04a7480a08145a2410c005847280044160317008e410040a09c0900e04107020200583002e0402430065100328200061801212004140010500041400106),
  (0x70d18a54568c8c8d2828283808080808080ff, 0x304124800d00814151048b100b1c4440f0050510280c8849e4040a641002c1481109144060a2012381201c0820e04040641200e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a5457094c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a5457094e132828283808080808080ff, 0x25606340064280a62508480829804248a6c2085ac252a60696a08c40286200c2ab20055b0000d8100a0c008490042425530883a82020504005128fc00c5e8061f04217a09f42007a0203d0080e0480702083810100061801122004140010500041400106),
  (0x70d18a54570c4b0d2828283808080808080ff, 0x1563000028945280b100c1880304ad017a1003d0101e804070240381041c0808018320051100a0300061801212004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24705000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x70d18a54570d098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a5466294e192828283808080808080ff, 0xfa00),
  (0x70d18a54668c4c8d2828283808080808080ff, 0xfa00),
  (0x70d18a5496294e162828283808080808080ff, 0x194040180c004140010500041400106),
  (0x70d18a5496894c962828283808080808080ff, 0xca08),
  (0x70d18a5496894e132828283808080808080ff, 0xca08),
  (0x70d18a54968c4b0d2828283808080808080ff, 0x28c609888304ad01038c112b024f050070240381041c0808305101828203282019044018320051100a0300061801212004140010500041400106),
  (0x70d18a6436294e1a2828283808080808080ff, 0x3ba003f4081f8840f70104194100ca02004140010500041400106),
  (0x70d18a6436298e192828283808080808080ff, 0x1890225220c00b03000a24101840452101116005818015240038c001449001a00434804031010130a8219f10810018604060840131fc001fa200fd0207b80820321201d1000e8200503001032004140010500041400106),
  (0x70d18a64362a4e162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18a64362b0c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a64362b0e132828283808080808080ff, 0x132606d050400d81002888058198b02328a86e9a0014803000718002896980423204526808ac88003a840b2208591027220803a8200061801122004140010500041400106),
  (0x70d18a6436494e192828283808080808080ff, 0x662192a1813011400061804242a40225200934e020a721087c10e9e0024f4000321201d1000e8200503001032004140010500041400106),
  (0x70d18a64364c4e0d2828283808080808080ff, 0x3a08),
  (0x70d18a643688ce192828283808080808080ff, 0x54104),
  (0x70d18a6436894d192828283808080808080ff, 0xca08),
  (0x70d18a64368a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a64368a4e132828283808080808080ff, 0x50600281802029022183d80820190c00d8162a082550412a8086a2801514100061801122004140010500041400106),
  (0x70d18a64368b0c932828283808080808080ff, 0x2d904659041511041818c5440925d401ac800d60204b2021c88200ea085200c00d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18a64368c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a64368c4d0d2828283808080808080ff, 0x18484040620442400b03019044ab411ef000c5048be4802f3401f9040f38105668223170018b0400583002e0402430065100328200061801212004140010500041400106),
  (0x70d18a64368c8c8d2828283808080808080ff, 0x63818698091961204b290258489e2a00d05047480c95049166822ab4110641200e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a6437094c962828283808080808080ff, 0x12f801),
  (0x70d18a6437094e132828283808080808080ff, 0x5210c0088c80581800a22721840c1432800c8042425a181341413100c1ec04187c10eaa0025504000512a88826a80400061801122004140010500041400106),
  (0x70d18a64370c4b0d2828283808080808080ff, 0x1290aa808800512a20924a20c142490c8430025215501128824928830509243210c062c1001702ee0206a20418088800512c40286200c2a80883160818a0c018930a02894e0610203153a085d28225650519d041504902e60a563041004c48aa265111114122280a205cc1608144208b000b06084a225111020098200626a2043908800a44c60222029130094840a44c020310af02400a25288a050924620280a028804a4202031620300203081018215d048300c82e606018320051100a0300061801212004140010500041400106),
  (0x70d18a64370d098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a645628ce1a2828283808080808080ff, 0x32a08),
  (0x70d18a6456298d192828283808080808080ff, 0x9c24ac0450048290111600809808062e7020f99000634100312201a8800d4100484801032004140010500041400106),
  (0x70d18a64562a4d162828283808080808080ff, 0x3bc003dc04173208f38100014440180c004140010500041400106),
  (0x70d18a64562a8c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a64562a8e132828283808080808080ff, 0x32a08),
  (0x70d18a64562b0d132828283808080808080ff, 0x3504),
  (0x70d18a645648ce192828283808080808080ff, 0x32a08),
  (0x70d18a6456494d192828283808080808080ff, 0x1808a010288081414003821b0c38105260228020192c50318b12065208381060d4819cc0436520800288b94041f4009ba4049898372a207b5002a4012000c312a60662619a40300c0860006180806401d907d4007e810202c0cdac004d68039480004242e5020329010634100312201a8800d4100484801032004140010500041400106),
  (0x70d18a64564a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20835000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x70d18a64564a4e132828283808080808080ff, 0x32a08),
  (0x70d18a64564b0c932828283808080808080ff, 0x136a00a401239104065410a40181810c00d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18a64564c4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a64564c4d0d2828283808080808080ff, 0x31208),
  (0x70d18a645688cd192828283808080808080ff, 0x13b801ee02081050b9c0832b821dcc004e6800634100312201a8800d4100484801032004140010500041400106),
  (0x70d18a64568a4d132828283808080808080ff, 0x3504),
  (0x70d18a64568a8c932828283808080808080ff, 0x11b8211810c00d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18a645708cc962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a645708ce132828283808080808080ff, 0x32a08),
  (0x70d18a6457094d132828283808080808080ff, 0x3504),
  (0x70d18a6457098c932828283808080808080ff, 0x153023f62007b0100a821832a081810c00d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18a64570a4b132828283808080808080ff, 0x80a4400c4622a030121188a09a8820c403001014880188c4540602423114135104188060280a60802608018804550002890802601a8600d424060190422888018804052080c6040a2168411cd0404a12129084980908c4540080c640038020510b4208c40304ae084a6a0ab4210fe000fb1007e8103ec0417620880c43003604038220051100a0300061801122004140010500041400106),
  (0x70d18a64570c498e2828283808080808080ff, 0x1529040442c012920401300290c015814a228280149c808444058508612a411820098080c6040a2020505421844006854c414a6a0a90252b4026558421c280830212a90862a20c3500912884819d0400ac206043146140a10a20201c096a0a0c032a308253a1065106188030a30a00300c80c28806142c402838504062610024320018600848800a240140c004140010500041400106),
  (0x70d18a64570c898d2828283808080808080ff, 0x31208),
  (0x70d18a646628ce192828283808080808080ff, 0xa6206e0428988a08e041866a080426881a2241a60dc5c100862881aa080d5020650662428146c221660da8450150c10182440030c101490422906083002c0ca6206e0428988a08e041866a080426881a2241a60dc5c100862881aa080d5020650662428146c221660da8450150c10608300c12200186080a480581820098080463c1200650180321201d1000e8200503001032004140010500041400106),
  (0x70d18a6466294d192828283808080808080ff, 0x80a4800618481a2782046242821014420098084523c1200608303040c0650400b030194040312201a8800d4100484801032004140010500041400106),
  (0x70d18a64662a4c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a64662a4e132828283808080808080ff, 0xc4412a8406290849e0811490a0840510354080321801b0201418022908100c4c0444602220101494842420292a0052524089e081001b0200511001448658103040c00a190064300360420098014180014486081820292080463c12000061801122004140010500041400106),
  (0x70d18a64662b0c932828283808080808080ff, 0xf4400),
  (0x70d18a64664c4c8d2828283808080808080ff, 0xc74610384081c10c5820608303040c031d1805830421243040c1004c040231e09000c1240609100e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a64668a4c932828283808080808080ff, 0x15c823f808008046080a49e0900304181820600d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18a6467094c932828283808080808080ff, 0x2631311151044a881d42002a1808452002888a86105410ca00526b80421f043ae80008046080a49e0900304181820600d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18a64670c498d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a649628ce162828283808080808080ff, 0x141800a060014440180c004140010500041400106),
  (0x70d18a6496294d162828283808080808080ff, 0x194040180c004140010500041400106),
  (0x70d18a6496298c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a6496298e132828283808080808080ff, 0x1119524091344252640ca481119103000a25b2411b2a02d15417cc8010fa0187c10ac9845c88080db00069810c08480061801122004140010500041400106),
  (0x70d18a64962b0b132828283808080808080ff, 0x212910031330140c04442006202018be8803f8081602427d0207b80824b50572208032849c8808b42101810900c43003604038220051100a0300061801122004140010500041400106),
  (0x70d18a6496494c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18a6496494e132828283808080808080ff, 0x60520400c41004c0402480506136210935045201108018810092014184d88424d411480440212401090bec003f408187c108c08480061801122004140010500041400106),
  (0x70d18a64964c4b0d2828283808080808080ff, 0x9540c4821629504144122352060281300949004a42060a24102882250410092f8060f701002e6060a04c060a20101889ca0a0e30400b820304922806404a4202031520110d4a0a0e920189040c404818244018320051100a0300061801212004140010500041400106),
  (0x70d18a649688cc962828283808080808080ff, 0x15090080c8014440180c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25650000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x70d18a649688ce132828283808080808080ff, 0xc805108a22080188228882006204024a3704233b001950424014b000e0028300140c0aac27140c008860044240105080321801b02c54104aa08255010d45002a2820c08480061801122004140010500041400106),
  (0x70d18a6496894d132828283808080808080ff, 0x3504),
  (0x70d18a6496898c932828283808080808080ff, 0xa2a1283688148831cd041d9208cb2826ca80b45505f620064808924627ec040722021910301b410302181810900d4100622400718002890080c80061801122004140010500041400106),
  (0x70d18a64968a4b132828283808080808080ff, 0x141062702067d1007e8102c04440443001014bd80838b82131a82faa00351041a88085a108351401a8820940121810900c43003604038220051100a0300061801122004140010500041400106),
  (0x70d18a64968c498e2828283808080808080ff, 0x65004840131460a082051500293984820884830826100310110900406294d04f51201e2a0128830d440400ac2350031a80884a0190c0a20acb0194012a30c011861060521f408178a804a20c35101002b08d400c6a02222806494032a30c0118610421183029018144385200aea02535052b281385041c2808316101810903288019410024320018600848800a240140c004140010500041400106),
  (0x70d18a64968c898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a6497094b132828283808080808080ff, 0x1fc001),
  (0x70d18a64a6294c962828283808080808080ff, 0x194040180c004140010500041400106),
  (0x70d18a64a6294e132828283808080808080ff, 0xd302),
  (0x70d18a64a6894c932828283808080808080ff, 0xca08),
  (0x70d18a64a68c498d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a8c362b0e0e2828283808080808080ff, 0x2810980a25202826038848076100343001119000c30080b186048280a20c2c0b000e140064940300058480a0980e21201d8400d0c0006180405800511502130100c40380c3c0825c021154424c54040710900ec20068600223201c0600a0c00061802818bc0805e0200f0204c5410075044a008800a240140c004140010500041400106),
  (0x70d18a8c364b0e0d2828283808080808080ff, 0x3a08),
  (0x70d18a8c368a4e0e2828283808080808080ff, 0xc048460222251048a0288400c4105410802888018800a220442401014bf8003ee001f6020840613e8100d45002a28215140800a240140c004140010500041400106),
  (0x70d18a8c368a8e0d2828283808080808080ff, 0x3a08),
  (0x70d18a8c368b0c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a8c368b0d0d2828283808080808080ff, 0xda08),
  (0x70d18a8c37094e0e2828283808080808080ff, 0x952180403802a1812e412952180403802a1816c406b430310550082a200144588060280a2040a316452388060280a202a180068600807001119000c30602440424218091040a3002e08800d000186010908801880380cd300962014280148c04906024223d044602440380c0140c00a0c3f8003ee001080c208028be8103ec041d74004ba08000a240140c004140010500041400106),
  (0x70d18a8c37098e0d2828283808080808080ff, 0x3a08),
  (0x70d18a8c370b0b0d2828283808080808080ff, 0x82a0820518a80324204c03604819030501442006263210319020c04906024200144be41021028c080c20802882f41232304191810c048819060018320051100a0300061801212004140010500041400106),
  (0x70d18a8c370d070d2828283808080808080ff, 0x2613002c241005104060880189f0480dc2080cf04063825c8440e4208620180090c050144c4028140511001a0a809260222082a20415041049204232140510058600807009944040608205182d3038245003ec001b41144344200625c0212101609b4110984c158c1580920c04840814604061040144800d0b80c0140512e020988050040380320c249411c844006d04021588108c9880606022214051019060080700243001212249441ec0411809100c83002e0403412002890090300061801212004140010500041400106),
  (0x70d18a8c562a8e0e2828283808080808080ff, 0x1648aa423f62000229208ba0a3a30343a09e1d04375001789003c580005c10050300030c5d1014e28027104128022622203110418880830a0801c060c280800a240140c004140010500041400106),
  (0x70d18a8c562b0d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x70d18a8c564a4e0e2828283808080808080ff, 0x884c020292d804980909d00c93629003148820510970190140c0088c8100c8200a208141100310080a40281819109000c312e823be00167a00f341059a8826d501fa040a3d0449aa0a36303f62003b1403d808030a0801c060c280800a240140c004140010500041400106),
  (0x70d18a8c564a8e0d2828283808080808080ff, 0x3a08),
  (0x70d18a8c564b0c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23085000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def b15 : List (Nat × Nat) := [
  (0x70d18a8c564b0d0d2828283808080808080ff, 0x95012022260149200164808064281a25201101c8301109202829039031001a14804490031080288102c404058002892540480889800b240403214093290088052480202c0084c805819238a1a4022011130229189501243a488a4c8c40144c04c002924520182b8483f2081e6120caa885809800806410051100311001a0ca480602487701041d82030b04a4022014920080b0021324a80903b01005818017020af048c22802213005248200620101600426402c0c00b06005c08401443022210051040a20100c9d40510ba0c939415b0a0629323a340c03903146246a13238ac0c3a94035424055418652087280812a030017020028903b0101d0489501218111002c900484802430f7000f2900394080ca404185040c28080061801212004140010500041400106),
  (0x70d18a8c568a4d0e2828283808080808080ff, 0x1ee001),
  (0x70d18a8c568a8c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a8c568a8d0d2828283808080808080ff, 0x31b80d180900664408262d5011ee400972404c44800cf048c7c030c06002424fc020f70107f4003ee001fc0408221238c08002c0c00b06005c0b0c82138a009c41031110188820c4404185040c28080061801212004140010500041400106),
  (0x70d18a8c5708ce0e2828283808080808080ff, 0x3a0192080706082c304132c824001702920910c088820510c4052602485c260180908400c40814408028805031343024a92100f0800782110a4851309b54110aaa0832212001867d0406c820988050b20826201400828404144fe000f341059a882ed401fa040fb1003d808030a0801c060c280800a240140c004140010500041400106),
  (0x70d18a8c57094d0e2828283808080808080ff, 0x121800909000a240140c004140010500041400106),
  (0x70d18a8c57098c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a8c57098d0d2828283808080808080ff, 0xa868004344021a141a837100c12006200b81001448058182b8310403803a090110b000b24181110094881c8180f5044882932901002e040051207602770107100a00404c55a08fb80059e8028f411e5200728100a8608ca410185040c28080061801212004140010500041400106),
  (0x70d18a8c570a4b0e2828283808080808080ff, 0x1850100a03000a240140c004140010500041400106),
  (0x70d18a8c570a8b0d2828283808080808080ff, 0x1cc040),
  (0x70d18a8c570b098e2828283808080808080ff, 0x32302),
  (0x70d18a8c570c870d2828283808080808080ff, 0x1cc040),
  (0x70d18a8c662a4e0e2828283808080808080ff, 0x1c544188d068b8c0ca288833a0853209a1d04d5802430b0400b822b880807018028180141800a060014440380c57101000c33dc003ac04068a024a008800a240140c004140010500041400106),
  (0x70d18a8c662a8e0d2828283808080808080ff, 0x3a08),
  (0x70d18a8c662b0c8e2828283808080808080ff, 0xd5400),
  (0x70d18a8c662b0d0d2828283808080808080ff, 0x243094510005c0800a25d640006d044a00880061801212004140010500041400106),
  (0x70d18a8c664a4e0d2828283808080808080ff, 0x3a08),
  (0x70d18a8c664b0c8d2828283808080808080ff, 0x100c8800d008046080288102c4080640202c7f0007f0103dc400ee02000e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a8c668a4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a8c668a4d0d2828283808080808080ff, 0x1ee001),
  (0x70d18a8c668a8c8d2828283808080808080ff, 0x9488a8819fc001e70208ee807f010239a09ee0204a288188880c44106220200e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a8c6708ce0d2828283808080808080ff, 0x3a08),
  (0x70d18a8c67094c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a8c67094d0d2828283808080808080ff, 0x66609400640199101416004848021320160649280800a257430019d8062014008491ec0411ad048d4c0f94801ca0402a1823290400061801212004140010500041400106),
  (0x70d18a8c67098c8d2828283808080808080ff, 0x1d4820c04502a022010d1061418601620503158048a290198805060228010132d5042cb4110ad06ea8081a8808543042a00600e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a8c670a4b0d2828283808080808080ff, 0x1a08305004cb0091548c1005831888485288980144923492a4032a90120269200a491400640da0689cc0fb10805004c1918101014a674020454452c0952111014898ac012602222b504758081ac010195800ca82064608018320051100a0300061801212004140010500041400106),
  (0x70d18a8c670b098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a8c670c470d2828283808080808080ff, 0x251863c8440281a27210428828804b44020b24b00c3100a112a0d12d818cec006160893a0952981ca30c409491ec400e4220140d139082144144020b26b0043100a112a0d005116b010358040d24049201100c83002e0403412002890090300061801212004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23940000 in
private theorem ok15 : ∀ p ∈ b15.map Prod.fst, Impossible p :=
  of_valid b15 (by decide +kernel)

private def b16 : List (Nat × Nat) := [
  (0x70d18a8c962b0b0e2828283808080808080ff, 0xb8a0260242082a201148410092200621a051060a443003201c0c010162d00480ca121801901413007030040586282400d09000619b8020089c101514020b04034240158408028800618040582006210031020124080620ad098141300684802b08001861a048928430038180202c5081306142506a49bd010daa08398483b8020089c1080288006180405820062100310201240806283d04f71005ba8020fa08200620201897004402b02a10466002c2d0208c108cb4012301210201240ca1262a022558400684801704eaa00c1e82402e05fc001ee020ee02018a821280220051100a03000a240140c004140010500041400106),
  (0x70d18a8c96494e0e2828283808080808080ff, 0x4ba08935415aaa008e443082c202058a001c03052292504721102d020948084602282401480848548044db001005c10050300030c5b10100e03180909ee001df000eba00440145f4081f6020cba08400a240140c004140010500041400106),
  (0x70d18a8c96498e0d2828283808080808080ff, 0x3a08),
  (0x70d18a8c964b0b0d2828283808080808080ff, 0x22246001448080b095050a404201414a90089f1081789409a9414e250a70385351820c00c82251011282340a26c024290088400c4c005830121020b0820a8800b82020190150c00292225046520302400c548084040b101016088918950126024204161000a24200a23998091e824e2606d54100292452018063404018320051100a0300061801212004140010500041400106),
  (0x70d18a8c9688ce0e2828283808080808080ff, 0x2229301113e88018a0884ba08b350159a01ac108c6a208301211288247198126a228ca808110904198d24446117414068616c82026c06a4d04d80888d444060228011149269224d4451b181eca2006730032a800502c1364148ba0a03430b641013603491118c10981950102212126922932915b101a4984c644240030c49a09a51049200a4c048401c06022180110902098c1910900ec20068600223201c0600a0c00061802818020a1080692001c0c108c6a02800f080078200380c40068022121a8880c0484480290105088018810092fe000fb0107e8100d45002a28215140800a240140c004140010500041400106),
  (0x70d18a8c96894d0e2828283808080808080ff, 0xca08),
  (0x70d18a8c96898c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a8c96898d0d2828283808080808080ff, 0x18098002c0c01218200340086880434207d04400380110c002c0c04430301300225040213200289041611200a4c048401218082a8001444017020028908028980980c04500640602212004849000e040068010133f4003ee001e70207c82000061801212004140010500041400106),
  (0x70d18a8c968a4b0e2828283808080808080ff, 0x180908400c42a2820281300784003c10044243011106a606c104c01e1000f0418088808848020297f0007d8083b40806a280351040a8a04940120051100a03000a240140c004140010500041400106),
  (0x70d18a8c968a8b0d2828283808080808080ff, 0xa8a0831a026222031104188808018320051100a0300061801212004140010500041400106),
  (0x70d18a8c968b098e2828283808080808080ff, 0x250c60101600a8a001612258c2e30143600a0400c4f90405886006006422184110c10221801109000a2262842010949808889561062a20005849200a40504c044243151008a908956104a10930121041510c540448029010948801881009229a82b1504064a04024320018600848800a240140c004140010500041400106),
  (0x70d18a8c968c870d2828283808080808080ff, 0x4a28238888091058480290806901904802c24381c2fd1003880a1440c04006810031022511f0480044247111025206588058944115101101809891248f60109c540e9904160122320915101836012180070f8140fd02021111144060a20605102104aa46112884da088320902451811288c402c032090080c980070a2030010589200a5b0012602424a208a510440c82400c1920034080189088881005149048a9809128a0894819620162510454404406026244923d804271503a6410580488c824544060d89016001c36002508888a2030301212881814408412a91844a211e823080c8a2060044a21001a0400c402032041610082c490052c0038032090801886650527282e2016162a07b00126024208028a482454c0489450409548c190480c80c4782899941688180800d020062044a23e0901c444094504711101a0a805054218d04510180082c408860044242cd044cca0a0884815d04f381025144030522f602080c83002e0403412002890090300061801212004140010500041400106),
  (0x70d18a8c97094b0e2828283808080808080ff, 0x1fc001),
  (0x70d18a8c97098b0d2828283808080808080ff, 0x434404038044a08401441009204c296201400d09008070020266e020063404018320051100a0300061801212004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26550000 in
private theorem ok16 : ∀ p ∈ b16.map Prod.fst, Impossible p :=
  of_valid b16 (by decide +kernel)

private def b17 : List (Nat × Nat) := [
  (0x70d18a8ca62b0b0d2828283808080808080ff, 0x1a048a8c41a2b30354491daa8030906184818b5180005c0800a255640454d010368201b4052802268240341041a0808018320051100a0300061801212004140010500041400106),
  (0x70d18a8ca6494e0d2828283808080808080ff, 0x3a08),
  (0x70d18a8ca688ce0d2828283808080808080ff, 0x3a08),
  (0x70d18a8ca6894c8e2828283808080808080ff, 0xca08),
  (0x70d18a8ca6894d0d2828283808080808080ff, 0xca08),
  (0x70d18a8ca6898c8d2828283808080808080ff, 0x114c0c9003124114041510800d004131022180635080b05248228082a20104c4088604006801013004a48025221055000948802e0400512100510a8c8d56404ab01294510341201a0820d04040640600e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a8ca68a4b0d2828283808080808080ff, 0x1ac82052d011a8c114b025f40806a2800368201b4045450468240341041a0808018320051100a0300061801212004140010500041400106),
  (0x70d18a8ca68b098d2828283808080808080ff, 0xda08),
  (0x70d18a8ca68c470d2828283808080808080ff, 0x12c820),
  (0x70d18a8ca7094b0d2828283808080808080ff, 0x10923100c18803052d01761003b0101d804068240341041a0808018320051100a0300061801212004140010500041400106),
  (0x70d18a8cc62b098e2828283808080808080ff, 0x95410),
  (0x70d18a8cc648ce0d2828283808080808080ff, 0x3a08),
  (0x70d18a8cc6494c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a8cc6494d0d2828283808080808080ff, 0x12e823f408135182b01300d4a08ca410a4060100311001a1f2081021247b010794801ca040652020c68200061801212004140010500041400106),
  (0x70d18a8cc6498c8d2828283808080808080ff, 0x33a00),
  (0x70d18a8cc64a4b0d2828283808080808080ff, 0x20918200a2b914094983790880f54017a9009ccc07e41026730129d0494c834ca606d541092019254142900880524802921520183f8003f4081f60200c682063404018320051100a0300061801212004140010500041400106),
  (0x70d18a8cc64b098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a8cc64c470d2828283808080808080ff, 0x8d4060c68080948400a2229d04d381254a6066530369a8028548d50a48a452252019728120d4a0b6c0409609034904063411480240609201018a90089240220609100c83002e0403412002890090300061801212004140010500041400106),
  (0x70d18a8cc688cc8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a8cc688cd0d2828283808080808080ff, 0x1ee001),
  (0x70d18a8cc68a498e2828283808080808080ff, 0x1fc001),
  (0x70d18a8cc68a898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a8cc708cb0d2828283808080808080ff, 0xce6036e02197410df8006f50033b8011dd00fe02067504227303f60200c682063404018320051100a0300061801212004140010500041400106),
  (0x70d18a8cc709498e2828283808080808080ff, 0x1fc001),
  (0x70d18a8cc709898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a94368a4e0d2828283808080808080ff, 0x3a08),
  (0x70d18a94368b0c8d2828283808080808080ff, 0xda08),
  (0x70d18a9437094e0d2828283808080808080ff, 0x3a08),
  (0x70d18a94564a4e0d2828283808080808080ff, 0x3a08),
  (0x70d18a94564b0c8d2828283808080808080ff, 0x100c982052040320101618e823e8400742025a0202d0081280243401200e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a94568a4c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18a94568a4d0d2828283808080808080ff, 0x778007b8083600c0e7020f89003c4100952024a8093890100061801212004140010500041400106),
  (0x70d18a94568a8c8d2828283808080808080ff, 0x4ea0842213010288b005058009188880c44106220200e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a945708ce0d2828283808080808080ff, 0x3a08),
  (0x70d18a9457094c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok17 : ∀ p ∈ b17.map Prod.fst, Impossible p :=
  of_valid b17 (by decide +kernel)

private def b18 : List (Nat × Nat) := [
  (0x70d18a9457094d0d2828283808080808080ff, 0xea400),
  (0x70d18a9457098c8d2828283808080808080ff, 0x2a980411181109210052200340086880434216506836831d08098806008141028189001a16008460228580093100a00404cfe000fd0207d0801e8080f402000e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a94570a4b0d2828283808080808080ff, 0x3a101018064952086022225480b100a1880302b980a10249d0809600a0114500422882050560084f42007a0203d0080018320051100a0300061801212004140010500041400106),
  (0x70d18a94570b098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a94570c470d2828283808080808080ff, 0x102580101881b480400c4c402858021180909600a010258200342284840d2420203103690156822723050884c7f000629405f208179240bb90058092010288fa040c52823d0801e8080f402000c83002e0403412002890090300061801212004140010500041400106),
  (0x70d18a94668a4c8d2828283808080808080ff, 0x40344104986024200948802e04005127c20261804af0100788049441203e8001e404308241840600e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a9467094c8d2828283808080808080ff, 0x60248200342c01080160c00b81301142c004988050021247a01001f400308241840600e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a949688ce0d2828283808080808080ff, 0x3a08),
  (0x70d18a9496894c8e2828283808080808080ff, 0xca08),
  (0x70d18a9496894d0d2828283808080808080ff, 0xca08),
  (0x70d18a9496898c8d2828283808080808080ff, 0x200a41909108223022130200a4080495b2002d80812c8200640600e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a94968a4b0d2828283808080808080ff, 0x12a820),
  (0x70d18a94968b098d2828283808080808080ff, 0xda08),
  (0x70d18a94968c470d2828283808080808080ff, 0x2441608018808848020311904898411994012100524500c826701600840aa9188029011090040628a9210101888018915303b004204024bf8003f2081792409d9407d808272505fa2003d1403e81000ca200650400c83002e0403412002890090300061801212004140010500041400106),
  (0x70d18a9497094b0d2828283808080808080ff, 0x100e0080700212401090bf8003dc041f42007a0203d0080018320051100a0300061801212004140010500041400106),
  (0x70d18a94a6894c8d2828283808080808080ff, 0xca08),
  (0x70d18a94c688cc8d2828283808080808080ff, 0xd7010b41060c8249be00153a80a1d40d0e606e6500622826ea007d80833a821fc04000e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18a94c68a498d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a94c709498d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18a95168a470d2828283808080808080ff, 0x100313281200da08b00120c0490a8a4568820b80905802818409807340031a225d045c4a0a02c306022225504c21504100a2b0060580110080a518a2004424462820d4a0a8f411f02407f0007f0103dc0411809100c83002e0403412002890090300061801212004140010500041400106),
  (0x70d18a951709470d2828283808080808080ff, 0x140064040382003402014560084c402830114008485e80401809100c83002e0403412002890090300061801212004140010500041400106),
  (0x70d18aa4368a4c8e2828283808080808080ff, 0x128820),
  (0x70d18aa4368a4d0d2828283808080808080ff, 0x128820),
  (0x70d18aa4368a8c8d2828283808080808080ff, 0x128820),
  (0x70d18aa43708ce0d2828283808080808080ff, 0x3a08),
  (0x70d18aa437094c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18aa437094d0d2828283808080808080ff, 0xf7000fd020710181f2081f6020f2900394080543042a1813290400061801212004140010500041400106),
  (0x70d18aa437098c8d2828283808080808080ff, 0x3303126a06933036aa803414115b0122da09c403002818820304208a092412492033100a0c0450020267f0007e8103ec0402a18200e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18aa4370a4b0d2828283808080808080ff, 0x14b0242208c420497201125106023a492938281ed01a88200d850280a2014920801880524258a48c821800a48494412602424a20c151031a8840d44106a202128824c04444ea08949c15a882050144200620201c02b60602922104447d0805a882188060c4048482180a02880524202029620300441180292210444040610203042ba096a280036048a8a08018320051100a0300061801212004140010500041400106),
  (0x70d18aa4370b098d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18aa4370c470d2828283808080808080ff, 0xfa100a202c180920c0484a9182d50482282441028c15d048300ca4944020888080c255041288289a00984aa81a5504e49440208889250472110180888ab411280a2620143f8003f4081f602080c83002e0403412002890090300061801212004140010500041400106),
  (0x70d18aa45708cc8e2828283808080808080ff, 0x30a08),
  (0x70d18aa45708cd0d2828283808080808080ff, 0x30a08),
  (0x70d18aa4570a498e2828283808080808080ff, 0x30a08),
  (0x70d18aa4570a898d2828283808080808080ff, 0x30a08)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23490000 in
private theorem ok18 : ∀ p ∈ b18.map Prod.fst, Impossible p :=
  of_valid b18 (by decide +kernel)

private def b19 : List (Nat × Nat) := [
  (0x70d18aa46708cc8d2828283808080808080ff, 0x53834883082309200b06005c0980920202a21045002313156025c844002532620182410c00424c002893011418088804144046262ac04b9088004a64c4030301112410c00424c00289010511001a0c0490080462ad0451e822543041840600e8200644400b24005110080c80061801212004140010500041400106),
  (0x70d18aa4670a498d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18aa4968a498e2828283808080808080ff, 0x128820),
  (0x70d18aa4968a898d2828283808080808080ff, 0x128820),
  (0x70d18aa49708cb0d2828283808080808080ff, 0x2e5046c40880424c60222005c12c404928830fe000fe0086c5040dd401fc040f38106750429d411ee200010513b8080d450018d040c6808a8a08018320051100a0300061801212004140010500041400106),
  (0x70d18aa49709498e2828283808080808080ff, 0x7f001),
  (0x70d18aa49709898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18aa4a709498d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18aa4c708c98d2828283808080808080ff, 0x31a08),
  (0x70d18aa51708c70d2828283808080808080ff, 0x392401093228245880500403845048b100a030822021260201c00828804142904242ad047f8002cf401e7020b391053e803f808147a08f71003b808030a201850400c83002e0403412002890090300061801212004140010500041400106),
  (0x70d18ac437094b0d2828283808080808080ff, 0x74202720111a0a09a880818298149c142e60746a08a9182548833d08000da0800289036060203040d8122a182150c09d0821a8080d40204a00c150060018320051100a0300061801212004140010500041400106),
  (0x70d18ac45709498e2828283808080808080ff, 0x654426ac204543026a8840028892a610016128a5047a1001d0821a8080d40204a00c150060024320018600848800a240140c004140010500041400106),
  (0x70d18ac45709898d2828283808080808080ff, 0x84880061801212004140010500041400106),
  (0x70d18b0c35870c962828283808080808080ff, 0x240c0080c8014440180c004140010500041400106),
  (0x70d18b0c36870c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18b0c36870d0d2828283808080808080ff, 0x5a08),
  (0x70d18b0c37070b0d2828283808080808080ff, 0x5a08),
  (0x70d18b0c54c70d192828283808080808080ff, 0x19060062440351001a820120600484801032004140010500041400106),
  (0x70d18b0c55270d162828283808080808080ff, 0x7820),
  (0x70d18b0c55470c962828283808080808080ff, 0x240c0080c8014440180c004140010500041400106),
  (0x70d18b0c55868c962828283808080808080ff, 0x15090080c8014440180c004140010500041400106),
  (0x70d18b0c55870d132828283808080808080ff, 0x3504),
  (0x70d18b0c56270d0e2828283808080808080ff, 0x7410),
  (0x70d18b0c56470c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18b0c56470d0d2828283808080808080ff, 0x5a08),
  (0x70d18b0c56868c8e2828283808080808080ff, 0x22120080c800a240140c004140010500041400106),
  (0x70d18b0c57064b0e2828283808080808080ff, 0x8a44040320051100a03000a240140c004140010500041400106),
  (0x70d18b0c57068b0d2828283808080808080ff, 0x1da80360124702821c0c12614050c833662022c482162404ad4115880c3814116202562304381824c280b10061cc400e60201c0c099882003e080338201a0c0082640640c00c1900583002e04044300051100a0300061801212004140010500041400106),
  (0x70d18b0c5707098e2828283808080808080ff, 0x25d04362024b10112c4c21c0a0491b0966a081c0c08a720a535054a90c946c24e0605400a428d849c0c0a8014810288081415884131006005b0801e820150c0084640580c0121900a43005604048300018600848800a240140c004140010500041400106),
  (0x70d18b0c65270c962828283808080808080ff, 0x240c0080c8014440180c004140010500041400106),
  (0x70d18b0c65870c932828283808080808080ff, 0x1a2012b0830500191b08209841810061040230b0819ea0410402c7e0207f008201b020260601a8800c4300621201a8200c44800e3004818002890080c80061801122004140010500041400106),
  (0x70d18b0c66270c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d18b0c66270d0d2828283808080808080ff, 0x5a08),
  (0x70d18b0c66470c8d2828283808080808080ff, 0x5a08),
  (0x70d18b0c66868c8d2828283808080808080ff, 0x54585081c2080308201185880c300a1080308201185880c300a102218011091fc001fc040fe01043b412017020260600e0600644406510030920184880164804424005110080c80061801212004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok19 : ∀ p ∈ b19.map Prod.fst, Impossible p :=
  of_valid b19 (by decide +kernel)

private def b20 : List (Nat × Nat) := [
  (0x70d18b0c67064b0d2828283808080808080ff, 0x2c0900a0300061801212004140010500041400106),
  (0x70d18b0c6707098d2828283808080808080ff, 0x5a08),
  (0x70d18b0c95870b132828283808080808080ff, 0x9060048180051100a0300061801122004140010500041400106),
  (0x70d18b0c96270b0e2828283808080808080ff, 0x7808),
  (0x70d18b0c96470b0d2828283808080808080ff, 0x5a08),
  (0x70d18b0c96864b0e2828283808080808080ff, 0x8a44040320051100a03000a240140c004140010500041400106),
  (0x70d18b0c96868b0d2828283808080808080ff, 0xc0308400c45804100a488c0288b0012602223011116002460144300a10221801109003e080338201a0c0082640640c00c1900583002e04044300051100a0300061801212004140010500041400106),
  (0x70d18b0c9687098e2828283808080808080ff, 0x162104c0058422280c0308b00825800963208096a0ac0490354820e8c0e11140b0090080493c0600a6a0a05b0801e820150c0084640580c0121900a43005604048300018600848800a240140c004140010500041400106),
  (0x70d18b0ca6270b0d2828283808080808080ff, 0x5a08),
  (0x70d18b0ca6864b0d2828283808080808080ff, 0x2c0900a0300061801212004140010500041400106),
  (0x70d18b0ca687098d2828283808080808080ff, 0x5a08),
  (0x70d18b0cc5864b132828283808080808080ff, 0x250900a0300061801122004140010500041400106),
  (0x70d18b0cc6264b0e2828283808080808080ff, 0x8a44040320051100a03000a240140c004140010500041400106),
  (0x70d18b0cc6268b0d2828283808080808080ff, 0x12b02756404e2202138494a08989581346c09b011125008403e080338201a0c0082640640c00c1900583002e04044300051100a0300061801212004140010500041400106),
  (0x70d18b0cc627098e2828283808080808080ff, 0xd40281a8600c030994090300c26a0141809084990db5040345200201316a100b50201a8409a282005b0801e820150c0084640580c0121900a43005604048300018600848800a240140c004140010500041400106),
  (0x70d18b0cc6464b0d2828283808080808080ff, 0x2c0900a0300061801212004140010500041400106),
  (0x70d18b0cc647098d2828283808080808080ff, 0x5a08),
  (0x70d18b0cc686498e2828283808080808080ff, 0xc8440140c004140010500041400106),
  (0x70d18b0cc686898d2828283808080808080ff, 0x6504),
  (0x70d18b0cc705898d2828283808080808080ff, 0xc60801212004140010500041400106),
  (0x70d18b0d1647070d2828283808080808080ff, 0x5a08),
  (0x70d18b0d1686870d2828283808080808080ff, 0x886004424002890090300061801212004140010500041400106),
  (0x70d18b0d1705870d2828283808080808080ff, 0x7a08),
  (0x70d18b0d2686470d2828283808080808080ff, 0x22910090300061801212004140010500041400106),
  (0x70d18b0d4704c70d2828283808080808080ff, 0x104880061801212004140010500041400106),
  (0x70d1931434a70d192828283808080808080ff, 0x19060062440351001a820120600484801032004140010500041400106),
  (0x70d1931435270c962828283808080808080ff, 0x240c0080c8014440180c004140010500041400106),
  (0x70d1931435870c932828283808080808080ff, 0x44e08d24626b0504e64007301029901001b020260601a8800c4300621201a8200c44800e3004818002890080c80061801122004140010500041400106),
  (0x70d1931436270c8e2828283808080808080ff, 0x12910080c800a240140c004140010500041400106),
  (0x70d1931436270d0d2828283808080808080ff, 0x5a08),
  (0x70d1931436470c8d2828283808080808080ff, 0x5a08),
  (0x70d1931436868c8d2828283808080808080ff, 0xa12299c0832202c4e0448cb2804d84834888130124980916910422464697411a442052208291010017020260600e0600644406510030920184880164804424005110080c80061801212004140010500041400106),
  (0x70d1931437064b0d2828283808080808080ff, 0x2c0900a0300061801212004140010500041400106),
  (0x70d193143707098d2828283808080808080ff, 0x5a08),
  (0x70d1931465270c932828283808080808080ff, 0xc5009281112420c520064251899c0032810c1000e0042a222024820704700843002614013190425c482045189a81110100a401b020260601a8800c4300621201a8200c44800e3004818002890080c80061801122004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok20 : ∀ p ∈ b20.map Prod.fst, Impossible p :=
  of_valid b20 (by decide +kernel)

private def b21 : List (Nat × Nat) := [
  (0x70d193146706498d2828283808080808080ff, 0x7302),
  (0x70d1931495270b132828283808080808080ff, 0x9060048180051100a0300061801122004140010500041400106),
  (0x70d1931495864b132828283808080808080ff, 0x250900a0300061801122004140010500041400106),
  (0x70d1931496264b0e2828283808080808080ff, 0x8a44040320051100a03000a240140c004140010500041400106),
  (0x70d1931496268b0d2828283808080808080ff, 0x13a822105840ec099a8c11801309d1031e2820416112b026a049046c09a8121020125fc001fc040fe01049741203e080338201a0c0082640640c00c1900583002e04044300051100a0300061801212004140010500041400106),
  (0x70d1931496464b0d2828283808080808080ff, 0x2c0900a0300061801212004140010500041400106),
  (0x70d193149647098d2828283808080808080ff, 0x5a08),
  (0x70d193149686498e2828283808080808080ff, 0xc8440140c004140010500041400106),
  (0x70d193149686898d2828283808080808080ff, 0x6504),
  (0x70d193149705898d2828283808080808080ff, 0xc60801212004140010500041400106),
  (0x70d19314a686498d2828283808080808080ff, 0x7302),
  (0x70d19314c646498d2828283808080808080ff, 0x7302),
  (0x70d1931613464b0d2828283808080808080ff, 0xf500),
  (0x70d193161386898d2828283808080808080ff, 0x6504)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok21 : ∀ p ∈ b21.map Prod.fst, Impossible p :=
  of_valid b21 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst, b5.map Prod.fst, b6.map Prod.fst, b7.map Prod.fst, b8.map Prod.fst, b9.map Prod.fst, b10.map Prod.fst, b11.map Prod.fst, b12.map Prod.fst, b13.map Prod.fst, b14.map Prod.fst, b15.map Prod.fst, b16.map Prod.fst, b17.map Prod.fst, b18.map Prod.fst, b19.map Prod.fst, b20.map Prod.fst, b21.map Prod.fst]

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
  rcases List.mem_cons.mp hl with rfl | hl; exact ok21 p hpl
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
    if !(!(decide (pA.length = 3) && pA.elem 97)) then true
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
    if !(!(decide (pA.length = 3) && pA.elem 97)) then true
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
set_option maxHeartbeats 80000000 in
private theorem checkK_4_0 : checkKMod 4 2 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_4_1 : checkKMod 4 2 1 = true := by decide +kernel

private theorem checkK_4 : checkK 4 = true := by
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
      have hk : checkKMod 4 2 r = true := by
        interval_cases r
        · exact checkK_4_0
        · exact checkK_4_1
      unfold checkKMod at hk
      dsimp only at hk
      have h1 := List.all_eq_true.mp hk pA hpA
      simp only [hfA] at h1
      have h2 := List.all_eq_true.mp h1 pD hpD
      simp only [hle] at h2
      exact h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 180000000 in
private theorem checkK_5 : checkK 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(decide (pA.length = 3) && pA.elem 97)) = true)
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
    (hfilt : (!(decide ((filterPool poolA A).length = 3) && (filterPool poolA A).elem 97)) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA3 hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have hA_pool : A ⊆ (poolA.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7))) = (poolA.map ofMask).toFinset := by decide +kernel
    rwa [← hEq]
  have hlenA : (filterPool poolA A).length = A.card := filterPool_length (by decide +kernel) (by decide +kernel) hA_pool
  have hAle5 : A.card ≤ 5 := by
    have hc : (({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7))).card = 5 := by decide +kernel
    exact (card_le_card hA).trans (le_of_eq hc)
  have hfilt : (!(decide ((filterPool poolA A).length = 3) && (filterPool poolA A).elem 97)) = true := by
    rw [hlenA]
    by_cases h3 : A.card = 3
    · have hf0 : (filterPool poolA A).elem 97 = false :=
        Bool.eq_false_iff.mpr fun h => hbr ⟨h3, h97 ▸ (elem_filterPool_A 97 (by decide)).mp h⟩
      rw [hf0]; simp [h3]
    · simp [h3]
  have hck : checkK A.card = true := by
    interval_cases h : A.card
    · exact checkK_3
    · exact checkK_4
    · exact checkK_5
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hck hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 :=
  R38Unit21Proof.solve_all
