import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3.R1.H1.lean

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
  (0x68c9262c370d191a2828283808080808080ff, 0x30302),
  (0x68c92634370c989c2828283808080808080ff, 0x681031944854a04265d0000a908040c40b82206e10031093928220123206e1000703001445cf001c7c00e3c1051f04270700282821414086060830302004140010500041400106),
  (0x68c92634370d189a2828283808080808080ff, 0xe0e0001424181820c0c080d44006a08004140010500041400106),
  (0x68c92634370d19192828283808080808080ff, 0x26414bc0218a4809029090361440c81800d0c0822900d04800a2253410180c63e4102501121808610024820304400921004629a020e0e0050504282810c0c106060401032004140010500041400106),
  (0x68c92634570c989a2828283808080808080ff, 0xa04243018420049040a08801242008c4950403c4800c24430308181810350801a8200d404004140010500041400106),
  (0x68c92a2c370c989c2828283808080808080ff, 0x30302),
  (0x68c92a2c370d189a2828283808080808080ff, 0x30302),
  (0x68c92a2c370d19192828283808080808080ff, 0x30302),
  (0x68c92a34370d18992828283808080808080ff, 0x50504),
  (0x68c92a34570c98992828283808080808080ff, 0xa6247530130028924a809490180cc0cd64046b10229e0414b410a6208531011254100f120302060184900c24430308181810310901604401032004140010500041400106),
  (0x68c92a4c368c989c2828283808080808080ff, 0x50504),
  (0x68c92a4c370d18962828283808080808080ff, 0x50504),
  (0x68c92a4c568c989a2828283808080808080ff, 0x98a08),
  (0x68c92a4c570c98962828283808080808080ff, 0x3d0822604126a806818489aa20a555054bd00334030c08240c42406a060280c80e60806122001860c0849674028f82119581d310412541092a0230288181410014440180c004140010500041400106),
  (0x68c92a4c570d19132828283808080808080ff, 0x94a08),
  (0x68c92a4c668c98992828283808080808080ff, 0x2720200c244605103028202a8801541001032004140010500041400106),
  (0x68c92a4c670d18932828283808080808080ff, 0x28206180608809082009210049040230c0a20605040351001a8200061801122004140010500041400106),
  (0x68c9322c370c989a2828283808080808080ff, 0x30302),
  (0x68c93234370c98992828283808080808080ff, 0x35804940252180860185084011810184e0060500161800b00c45006222031110080c80206274504981060c081830304181810310901604401032004140010500041400106),
  (0x68c9324c368c989a2828283808080808080ff, 0x10f121444447002200c244800c887890a22223801104048c03092018489001912203238304038d0111111c00882024620032000e306021200186040611111100a242030a1200320203082009238380028908150440c04c030910050c000618014240442401c0c800e3020092080c1700303800906021202a220320900c2880406400a12000c300c2440c04c05411022120040c571411182820c1408154400aa08004140010500041400106),
  (0x68c9324c370c98962828283808080808080ff, 0x350325006407920039820184900c244b23034b8821808480361006124001867c82042ea0a917090038c031090036100030c0309103503254024c9a09150510370800c2480aa123010c1808481884801b080038c000c338011030112080c238a8080e6080c430f8240216220e060407920e0044018488006186021220246040610401248f821182820c1408014440180c004140010500041400106),
  (0x68c9324c370d19132828283808080808080ff, 0x3070830144006c20c043128032088510a4c4c16a09c0088202465b08401484806824852420308c80f44040ca4076100290c1a181a00a226a504fe02071c282602180038c700222980600c830e6008730201990402931305a82700220221444048cfc04098086000e305050c180890406108091820092e64007301019901060212182820c14080061801122004140010500041400106),
  (0x68c9324c670c98932828283808080808080ff, 0x8160820119c00904a40603d0801aa0807a2006218002888188480a03200a19001448a0818602120388201c0880061801122004140010500041400106),
  (0x68c93254368c98992828283808080808080ff, 0x30504),
  (0x68c93254370d18932828283808080808080ff, 0x30504),
  (0x68c93254570c98932828283808080808080ff, 0xe300051216c128b6094110b00190c8006820032023148005120660600a90a408a09024806222033031001900c444024260028881884807140db04098106204165d00822810970030100190005120622200818ba04112c40406a820280c840909ec080281090406301884801b0200511322222581080d504e00440280c800a242048408144040a0a5882092a080388201c0880061801122004140010500041400106),
  (0x68c93254968c98932828283808080808080ff, 0xf820),
  (0x68c9462c370c951c2828283808080808080ff, 0x30302),
  (0x68c9462c370c961a2828283808080808080ff, 0x30302),
  (0x68c9462c370d151a2828283808080808080ff, 0xb410),
  (0x68c94634370c551c2828283808080808080ff, 0x100288a0244302882005104060840119cf00172d00e3c105c3413cd80066d003360806060830302004140010500041400106),
  (0x68c94634370c561a2828283808080808080ff, 0x400a2280910c0a2002848400a2080c10802306060830302004140010500041400106),
  (0x68c94634370c949c2828283808080808080ff, 0x1cf001),
  (0x68c94634370c96192828283808080808080ff, 0x80c82008c80068010190040b1f408187a088c0c106060401032004140010500041400106),
  (0x68c94634370d149a2828283808080808080ff, 0x80144501221814420032002848400a2080c10802339e00204848e70203128206060830302004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24345000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x68c94634370d15192828283808080808080ff, 0x801445012218144100288203042008c625040c0c106060401032004140010500041400106),
  (0x68c94634570c551a2828283808080808080ff, 0xb410),
  (0x68c94634570c949a2828283808080808080ff, 0x125c04012a1622122408994a0129022653c008080c80712200e0602d049400980484c010293360871c8820d440e7020d3d000e16000f50003a82142820a140430308181810350801a8200d404004140010500041400106),
  (0x68c94634570c95192828283808080808080ff, 0x80145e4805c004c424248c064841092281110c08308014410282100461c2c001ea0007504285041428086061030302072200390401c80801032004140010500041400106),
  (0x68c9464c368c951c2828283808080808080ff, 0x3a6800190480123228582037080c006520052044240048c8a1608600320203205b4140488801c0c285810060c12ca0af03030018614048b9e003cd80166d00b360871e080c8a08992804c904060a0830502004140010500041400106),
  (0x68c9464c368c961a2828283808080808080ff, 0x168180c824644112c98200144401c0ca6c10d34486e06071550499a04cdd00402861334112809120032003818c8a02641217c4204186848888840064040610801454d821c1024022121900c58240c911286081401904801c0c04430608122400a402252020320050900381800a2200186322820e2a000f8083888103e08060a0830502004140010500041400106),
  (0x68c9464c370c931c2828283808080808080ff, 0xa3219a40194a00c8188489220c08146000c32e060610184f8041c59415e1406d4a02285810310c00d018018302649182d0600d01801818011a40105888b24b1340d66501c4943099246b8213b40116a4841d1404306182858102d060030300740c54909031090006192b41107a087a404060225ed00167c009404899b042f0303c7c0063d0031e08000a2207e0003e08060a0830502004140010500041400106),
  (0x68c9464c370c96162828283808080808080ff, 0xb40c020320201c01503168022d1140288a23041818208888a46da0048c006430490081461404880061860a1207a0201d030a82880205828846608120a0148800c805428010190aaa0a60a122898204061080144cf80166c10944c081f8000f820182820c1408014440180c004140010500041400106),
  (0x68c9464c370d131a2828283808080808080ff, 0x182c000509000618501224914401d03189405f1081080c21002880144401c18c7c006091118940460a1203c0c01d0300383000a22034061b6084d00c52b41100a120201c39c082048609da00de408206a1b394100018614048a2681b2005201026312820e2a000f8083888103e08060a0830502004140010500041400106),
  (0x68c9464c370d15162828283808080808080ff, 0x9720949a0683c0912a418c4a024ab048290c12b4100c83041a86b128081e0880b40c03a0603c093d900001c1801222632100c142401b08001861404899b402cd821625044c94026482051302182820c1408014440180c004140010500041400106),
  (0x68c9464c370d190e2828283808080808080ff, 0x60a040140c004140010500041400106),
  (0x68c9464c568c951a2828283808080808080ff, 0x7404),
  (0x68c9464c570c931a2828283808080808080ff, 0x308d0184488a1308401a4300194ad0442ea0a16585080c60c084840b0820582f90409c8c0e56822b2a0994a095a008ad0024611a0c004c248c0b04910ec023f6800cbd004db0436d400b68101b408b6011020092183810c1c08a1140400a228111100288205100f8200028901f010a14100680c285010350801a8200d404004140010500041400106),
  (0x68c9464c570c95162828283808080808080ff, 0xa14040180c004140010500041400106),
  (0x68c9464c664c551c2828283808080808080ff, 0x20051040230048891b404001860304893101801830d3808c9d045ab402cda01f8840e3c1059b0433341168d04e6d003ca400e5a00004140010500041400106),
  (0x68c9464c664c561a2828283808080808080ff, 0x400a2100490402327680333411004140010500041400106),
  (0x68c9464c668c551a2828283808080808080ff, 0xcca00),
  (0x68c9464c668c949a2828283808080808080ff, 0x60c186003200899001448082c40143000186010190040a51044cb1a08015110ab20a15d0527c10d7c004bb20250b0200511576005bb00208848e70209760862aa0adca004e4043228200ea0922012004140010500041400106),
  (0x68c9464c668c95192828283808080808080ff, 0x400a210049040233bc003dc801cf02037280139010c8a0803a82184088c202401032004140010500041400106),
  (0x68c9464c670c531a2828283808080808080ff, 0x100288401241008cf6800b90c0d894049200c004140010500041400106),
  (0x68c9464c670c55162828283808080808080ff, 0x9310d30291001448168186c022058265b000a448258f041289810c1c0920098005120122201018bdc002cda01d7020b36085ab400c4a0228d80146820014440180c004140010500041400106),
  (0x68c9464c670c919c2828283808080808080ff, 0x3cc807e4103f1081e7020b36085a341272303004140010500041400106),
  (0x68c9464c670c929a2828283808080808080ff, 0x8014420092080467b80079d002de801f9100bca805e4603f208101124738104e4606d6a00615040350801a8200d404004140010500041400106),
  (0x68c9464c670c93192828283808080808080ff, 0x20051080248201189680849006184088c202401032004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26505000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x68c9464c670c94962828283808080808080ff, 0x3000b00a03206222008960080c802052e7020b36084aaa0ad5a00289825a80412b01051b0028d04488048014440180c004140010500041400106),
  (0x68c9464c670c96132828283808080808080ff, 0x100288401241008c28d80144c080061801122004140010500041400106),
  (0x68c9464c670c988e2828283808080808080ff, 0x100288401241008cf7000f3a0079c082ce82118b800c541000a240140c004140010500041400106),
  (0x68c9464c670d119a2828283808080808080ff, 0x4023040125f20810242473810466a0a72303b5a004ad041ad400c4a08004140010500041400106),
  (0x68c9464c670d15132828283808080808080ff, 0x8014420092080460cd415ab400c4a0828d80144c080061801122004140010500041400106),
  (0x68c94654364c561c2828283808080808080ff, 0x30504),
  (0x68c94654368c551c2828283808080808080ff, 0x30504),
  (0x68c94654368c561a2828283808080808080ff, 0x30504),
  (0x68c94654368c949c2828283808080808080ff, 0x30504),
  (0x68c94654368c96192828283808080808080ff, 0x30504),
  (0x68c94654370c531c2828283808080808080ff, 0x30504),
  (0x68c94654370c56162828283808080808080ff, 0x30504),
  (0x68c94654370c929c2828283808080808080ff, 0x30504),
  (0x68c94654370d119c2828283808080808080ff, 0xd820),
  (0x68c94654370d129a2828283808080808080ff, 0x6a08),
  (0x68c94654370d13192828283808080808080ff, 0x30504),
  (0x68c94654370d14962828283808080808080ff, 0x30504),
  (0x68c94654370d16132828283808080808080ff, 0x30504),
  (0x68c94654370d188e2828283808080808080ff, 0x30504),
  (0x68c94654370d190d2828283808080808080ff, 0x30504),
  (0x68c94654564c551c2828283808080808080ff, 0x122410),
  (0x68c94654564c561a2828283808080808080ff, 0xd4a00),
  (0x68c94654568c551a2828283808080808080ff, 0x122410),
  (0x68c94654568c949a2828283808080808080ff, 0x98a08),
  (0x68c94654568c95192828283808080808080ff, 0x122410),
  (0x68c94654570c531a2828283808080808080ff, 0xd4a00),
  (0x68c94654570c55162828283808080808080ff, 0x122410),
  (0x68c94654570c919c2828283808080808080ff, 0x1ed001),
  (0x68c94654570c929a2828283808080808080ff, 0x92208),
  (0x68c94654570c93192828283808080808080ff, 0x98a09940888e26058886055406600948082c404064b6810248c20006194512296202001448158180c424a48111b40881d80890242011a4001c6000a240030c308910091600409922418f7000fb400656823ae400d70205b50025882050a080341201a030a140401032004140010500041400106),
  (0x68c94654570c94962828283808080808080ff, 0x1ee001),
  (0x68c94654570c96132828283808080808080ff, 0x51302),
  (0x68c94654570c988e2828283808080808080ff, 0xd2a00),
  (0x68c94654570d119a2828283808080808080ff, 0x94a08),
  (0x68c94654570d15132828283808080808080ff, 0x122410)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x68c94654664c549c2828283808080808080ff, 0x1cf001),
  (0x68c94654664c56192828283808080808080ff, 0xc22443040c0609200549002a441008c20051030488748483040c0804610028800a25fa0019da00881243f01032b411d92006c82026482001032004140010500041400106),
  (0x68c94654668c549a2828283808080808080ff, 0xcca00),
  (0x68c94654668c55192828283808080808080ff, 0x122410),
  (0x68c94654668c94992828283808080808080ff, 0xce2043040c03a812720219141001032004140010500041400106),
  (0x68c94654670c519c2828283808080808080ff, 0xe7800fc8207e2103ce04168d04f360019b400cd820004140010500041400106),
  (0x68c94654670c529a2828283808080808080ff, 0xc6a00),
  (0x68c94654670c53192828283808080808080ff, 0xa2981800c30c2245b2008a281131280b64801b2080992022480301a04401032004140010500041400106),
  (0x68c94654670c54962828283808080808080ff, 0x10028881504400a210248040233dc002cda0166c10b568029c080c4a0228d80146820014440180c004140010500041400106),
  (0x68c94654670c56132828283808080808080ff, 0x20032080145f80814d5048e5414150914c022c102453008815090c4a02d9020608143040909004c020316c9003641013241028d80144c080061801122004140010500041400106),
  (0x68c94654670c92992828283808080808080ff, 0xa1981cd141652a216d0204918418444800e300051200186184488608196d4006b5004b10418541001032004140010500041400106),
  (0x68c94654670c988d2828283808080808080ff, 0x3e8103f1081e7020b3a0852b413cb80065d0035a801a94112c41018a820184880061801212004140010500041400106),
  (0x68c94654670d11992828283808080808080ff, 0x778005ac4049480c06606032060d60446111200d0c00684800e300051200186184488608196b40095a0835a8018941001032004140010500041400106),
  (0x68c94654670d14932828283808080808080ff, 0x611123081900950920099ea011319818c103004a896a41091209031132408a03040c0602c0280c8044b008070012a8009510c2a0980058f5008ea9044c6606c4a0248026002888040a5ee00102424738101ab400c4a0828d80144c080061801122004140010500041400106),
  (0x68c94654964c531c2828283808080808080ff, 0xa6811e8803060825a24046a901144848150480123295a027548001d60006b08074820060c0006180c1220540635680060a2030504004140010500041400106),
  (0x68c94654964c56162828283808080808080ff, 0x248922a80458204849124020192a8045820480203125e8050f41254b036b5003368019b040c4a02182880c1410014440180c004140010500041400106),
  (0x68c94654968c531a2828283808080808080ff, 0xcca00),
  (0x68c94654968c55162828283808080808080ff, 0x122410),
  (0x68c94654968c919c2828283808080808080ff, 0x73c007e4103f1081044247381059b042c8a08992804c904060a2030504004140010500041400106),
  (0x68c94654968c929a2828283808080808080ff, 0xaa08),
  (0x68c94654968c93192828283808080808080ff, 0x1a120540653408c00619451229120c322820e2a00711022881114404860a20305040742003a0801d01001032004140010500041400106),
  (0x68c94654968c94962828283808080808080ff, 0xd820),
  (0x68c94654968c96132828283808080808080ff, 0x8860020326081201a2180d822064123306112443031430181c403488803c60500320641203203001445f4081f6040964c0c1d84006c304444402a0c0478332241818a1801b0c01b2080d22200f181400c8190480c80c054182222201d84001b0227c108050c88154000a2209b098050c88014533411520c681450802864400a204424008160088e0400a2520c68954340a0c5f0181c102848114304180711802c921832030044a404064028a2608141091180c80c005117d02079c0828ea0912a86e391001c8900ec0807224014509001918208888029008948080c99e0419d2089c4600b26069aa08064126081400286440aa00814c39221452a1b4d0232c911b34411914400d22206412014508190180a81832c82c89060a00640d822c106000894803605000d0020322003200144488888880290091321c887ae800862a18064329a0478e440069811c46001b044051420722422222304090800c804424022180201241009210242322820e2a0071102182880c14100061801122004140010500041400106),
  (0x68c94654968c988e2828283808080808080ff, 0xcaa00),
  (0x68c94654970c53162828283808080808080ff, 0x2ac03298045a200c18209689013b9000dca0063d003128080f60007a08182880c1410014440180c004140010500041400106),
  (0x68c94654970c92962828283808080808080ff, 0xcf801),
  (0x68c94654970d11962828283808080808080ff, 0x1fa001),
  (0x68c94654970d13132828283808080808080ff, 0x38a20320c0100e004860011a40201c004099f8081625041c5400e220407a08182880c14100061801122004140010500041400106),
  (0x68c94664364c551c2828283808080808080ff, 0x67c0073c0838f04166c10b96800b820461a08004140010500041400106),
  (0x68c94664364c561a2828283808080808080ff, 0x4e0865100c8168182009800a1802b030c14240b83000a185c404e129080b40c1024600144836a0a4f901ec042c8884bf0103dc081200511002882030410184ee8009764049b2434d82100186574402ba0405c102d104068810344021a2008004140010500041400106),
  (0x68c94664368c551a2828283808080808080ff, 0xcca00),
  (0x68c94664368c949a2828283808080808080ff, 0x800c820051010190028494f0215440c142c0a9b0425330364501030130ae204054440051100814ad60232b4117d100840613e410208848e7020ccd047d4400eaa008ba8015d4019141007504004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26055000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x68c94664368c95192828283808080808080ff, 0x2b21303606032030c340461212aa8114890600c849690223898118484aaa0440c824005114dd006568235d021a6c1081d44000e30005120018614048a66822e9a008ba803228200ea0801032004140010500041400106),
  (0x68c94664370c531a2828283808080808080ff, 0x101890019004a42005112a2222121494c0a005a0653008b40110800c8080c2100288128a00142402031008132768032b410004140010500041400106),
  (0x68c94664370c55162828283808080808080ff, 0x4061340120b16090521824d03756801a2410002893968059b4025012266c10b86825ab400d530062501144c08014440180c004140010500041400106),
  (0x68c94664370c919c2828283808080808080ff, 0xa4019680120c344000b2400511240930a02440c45000186031110100e00484c010a273810403060cd821b4a08ba680353001a901054c04158410ac20461a08004140010500041400106),
  (0x68c94664370c929a2828283808080808080ff, 0x406420051001448401301028c40064040a310019010184080c1778005dd003f2201f90408089239c082b2a09f540014048800618eaa00615040350801a8200d404004140010500041400106),
  (0x68c94664370c93192828283808080808080ff, 0x1490220760201a0900d01861a02d00440812308014400512080c21002884013001032004140010500041400106),
  (0x68c94664370c94962828283808080808080ff, 0x210161a00881004c0081490019010184200513c4a05e6402f1a0174d00fc82079c082cd82170d04944c08014440180c004140010500041400106),
  (0x68c94664370c96132828283808080808080ff, 0x51102),
  (0x68c94664370c988e2828283808080808080ff, 0x1b01800a2200186080260203080c424a50116802201b01800a220621252808b40121a008806218000c304013010184200517780079d003ce0416741095840800a240140c004140010500041400106),
  (0x68c94664370d119a2828283808080808080ff, 0x80145a0088a781093e086de002ed801e7020812180db042eca00d64006b010159010c4a08004140010500041400106),
  (0x68c94664370d15132828283808080808080ff, 0x51102),
  (0x68c94664564c551a2828283808080808080ff, 0xb404),
  (0x68c94664570c919a2828283808080808080ff, 0x7504),
  (0x68c94664570c95132828283808080808080ff, 0x7504),
  (0x68c94664664c549a2828283808080808080ff, 0x1002886091001424200510402339e003ce04178504d3c4001ea000b504004140010500041400106),
  (0x68c94664664c55192828283808080808080ff, 0x8046100288148480245000a9102019000a2402444020313c282764801b20809920803d40016a0801032004140010500041400106),
  (0x68c94664670c519a2828283808080808080ff, 0x200510c122002848400a20804673c0079c082f0a09004140010500041400106),
  (0x68c94664670c55132828283808080808080ff, 0x20051040e20801441008c78504ec9003641013241028d80144c080061801122004140010500041400106),
  (0x68c94664670c91992828283808080808080ff, 0x4a412600162400b14f00249124012130a1248612120132c008930c24452b41105a090311401888806124020320085101e881ce04130d010c106060818f0a09a7a0003d4000ea0801032004140010500041400106),
  (0x68c94664670c94932828283808080808080ff, 0x351090c1030188896a411480267a8040801441008cd0048240130040a5ee001e7020bc2824a36005130207a8001d4100061801122004140010500041400106),
  (0x68c94664964c531a2828283808080808080ff, 0x102460050c06043030212001860304881501800a221814455008b401100406288029010188040994d8211814455008b40110400a2004140010500041400106),
  (0x68c94664964c55162828283808080808080ff, 0x2a8045a0088181440c0860401311251006c900304891e20a0c124a20191428486043030212001860c0a22a8045a008820051396805c3412cda0066c10312808014440180c004140010500041400106),
  (0x68c94664968c919a2828283808080808080ff, 0x7504),
  (0x68c94664968c95132828283808080808080ff, 0x7504),
  (0x68c94664970c91962828283808080808080ff, 0x80700804956008b40110302884006456008b4011030288010a120032080145fa001ef000f3c005db002cf801d81403a68079c082cd82170d04fe0200014440180c004140010500041400106),
  (0x68c94664970c93132828283808080808080ff, 0x2865a2404681c1a08e23b80425d8212a98181c430036110f405972026c0a01554120d504280191046088014410092ac0110201c00469008070010260c086080145a0088fc0400c08480061801122004140010500041400106),
  (0x68c94664a64c519c2828283808080808080ff, 0x40a820442603818020908018300403201018900190400a2ed040f3c0079b002cda01f8840f381059b042e5a0030d040385001c2080e102004140010500041400106),
  (0x68c94664a64c529a2828283808080808080ff, 0xc6a00),
  (0x68c94664a64c53192828283808080808080ff, 0x1a120051102a0926482001032004140010500041400106),
  (0x68c94664a64c54962828283808080808080ff, 0x827040904c060b0030488209080030c0403201018900190025420102920032000a2410484200517e8007bc002e5a01f9040f38105c3412cda0066c10312808014440180c004140010500041400106),
  (0x68c94664a64c56132828283808080808080ff, 0x132410),
  (0x68c94664a68c519a2828283808080808080ff, 0xcca00),
  (0x68c94664a68c55132828283808080808080ff, 0x112410),
  (0x68c94664a68c91992828283808080808080ff, 0x2164260c80cb4d0045109191440d610509989ba68000ea21570208ba8015c408a22240071800289000c30a2244304182ba803228200ea0801032004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25200000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x68c94664a68c94932828283808080808080ff, 0x6023206412030130d442430418b9009fc2204c1425b0084f9008c4111100190400a28a2126c0211914040d822882220320900a28801b0202032002888040a5ee001ef000841213e410208848e7020fa8801d5400575006450401d4100061801122004140010500041400106),
  (0x68c94664a70c51962828283808080808080ff, 0x6800600361112504d44086c104020909a009041a2681018900190400a2d82406c104000a24fb001e7800b7c005f3002e5a0166d00fe02079c0820612266c10b868258f400c73006250101cc08014440180c004140010500041400106),
  (0x68c94664a70c53132828283808080808080ff, 0x8c2182c80304052407a20d0048680220823042009820051041243641013241003d8001cc080061801122004140010500041400106),
  (0x68c94664a70c92932828283808080808080ff, 0x5e1044a2a080c444011247381049f043e2a00d11044710101aa08eaa008e20830a8200061801122004140010500041400106),
  (0x68c94664a70d11932828283808080808080ff, 0x505c4e30180060c441b8000c86006c088150402142f7000f7800509111a0088400647e020409091ce04105a823b280359001ac040564043128200061801122004140010500041400106),
  (0x68c94a2c370c551c2828283808080808080ff, 0x30302),
  (0x68c94a2c370c561a2828283808080808080ff, 0x30302),
  (0x68c94a2c370c949c2828283808080808080ff, 0x30302),
  (0x68c94a2c370c96192828283808080808080ff, 0x30302),
  (0x68c94a2c370d149a2828283808080808080ff, 0x30302),
  (0x68c94a2c370d15192828283808080808080ff, 0x30302),
  (0x68c94a34370c549c2828283808080808080ff, 0x280510c0430203045012228051140488605103010c080c1080230c1018072220112c0081481c0c00e0225190ce3c040c10486080c00c0c0060c39e003cd80166c10e3c1006060830302004140010500041400106),
  (0x68c94a34370c56192828283808080808080ff, 0x51448860219550229120c145410a2a040fa0007c10182090c1018303041818102a0601a04401032004140010500041400106),
  (0x68c94a34370d14992828283808080808080ff, 0x1518318c060a42125201931809187042c110929203019818608240640c006860034240486062c11d21091408b18221203d01031133000b0a004c30412030160160a001a1200511012120040a4aca09f6400145409c901051504181820c0c081602401032004140010500041400106),
  (0x68c94a34570c549a2828283808080808080ff, 0x5360862442470a08005111820308034401c0c00511240922a82460e4448b089c2d0645681a6140c04a220044c800a240254400a186402494009804062e7020e40249400980205281049080230d2a0b49404200d16002612049180058c90091c2c00e14109221250026038108c1018401a2180c20050c001444400a4100460c08304011810282a4a082528206061030302004140010500041400106),
  (0x68c94a34570c55192828283808080808080ff, 0x332095440b00714205606014149400986082430406252808148480152400a9151448b000b0a004c0503203418002a4400512020317b80079e0036b40101228738104d4a0bea400a7a005290429480894a08181840c0c081a04401032004140010500041400106),
  (0x68c94a34570c94992828283808080808080ff, 0x18221218106648049890486080cf6400392083d88014f400a620203d4001e82030308181810310901602401032004140010500041400106),
  (0x68c94a4c364c561c2828283808080808080ff, 0x4062c10247d000da9404c880c2e0900028881781030112060912d0c0fe090210184fa040e3c10403060cd82193a08e9c8014f401a70102e08201e82060a0830502004140010500041400106),
  (0x68c94a4c368c551c2828283808080808080ff, 0x1cf001),
  (0x68c94a4c368c561a2828283808080808080ff, 0x51504),
  (0x68c94a4c368c949c2828283808080808080ff, 0xc48440102902c848c0a6050b0400186511093a880bab2006a4826ac0418908802052059091814c32c80aab20805d044ac0c356401ab0106a482332010a16080030c06412153417120300c82400c0c0060c39e0038f0410051162602199041325009920848804860a0830502004140010500041400106),
  (0x68c94a4c368c96192828283808080808080ff, 0x71500),
  (0x68c94a4c370c531c2828283808080808080ff, 0xcf801),
  (0x68c94a4c370c56162828283808080808080ff, 0x4900c8150312c022c1024106281001900a83001226000c3080148080700102c08024820304800c8020317f00059f0038f04147c20a9e807e8102cd82143d04eba0015d401ae040182820c1408014440180c004140010500041400106),
  (0x68c94a4c370c929c2828283808080808080ff, 0x68162cb024e3c1049aa426892326491a3e0250f41201818aa2069b5086d282393209001866ac8030741154504a62021c148344411a2202a6210248c08014440dc20e6a0033608060a0830502004140010500041400106),
  (0x68c94a4c370d119c2828283808080808080ff, 0xd820),
  (0x68c94a4c370d129a2828283808080808080ff, 0x6a08),
  (0x68c94a4c370d13192828283808080808080ff, 0x71500),
  (0x68c94a4c370d14962828283808080808080ff, 0x1002901906020092424447a22050911010184080c17b20049b04651302e6c00632103190109624301029630121d10276a41059181144c11444259500d8aa06a56820190605012200d8473600003604c582062c044c94026482122012182820c1408014440180c004140010500041400106),
  (0x68c94a4c370d16132828283808080808080ff, 0x51104),
  (0x68c94a4c370d188e2828283808080808080ff, 0x60a040140c004140010500041400106),
  (0x68c94a4c370d190d2828283808080808080ff, 0x31302),
  (0x68c94a4c564c551c2828283808080808080ff, 0x1cf001),
  (0x68c94a4c564c561a2828283808080808080ff, 0x29a241820484812420032012888011320028900816040124800c8020317d800420511f408126c90ada800da2406152006091000c329280894a08d91006c82016441061504004140010500041400106),
  (0x68c94a4c568c551a2828283808080808080ff, 0x98a08)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26685000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x68c94a4c568c949a2828283808080808080ff, 0x98a08),
  (0x68c94a4c568c95192828283808080808080ff, 0x98a08),
  (0x68c94a4c570c531a2828283808080808080ff, 0x1018880148800c800a1201018804098de801a7c00b3e004db043b0088b68105ad00420511f4081e702093e086da800302126b5005250412941061504004140010500041400106),
  (0x68c94a4c570c55162828283808080808080ff, 0x1ee001),
  (0x68c94a4c570c919c2828283808080808080ff, 0x53d007e4103f1081e7020da50479b0014c42006e107350019b0416e400004140010500041400106),
  (0x68c94a4c570c929a2828283808080808080ff, 0x92208),
  (0x68c94a4c570c93192828283808080808080ff, 0x400a418246009160c2a058005890029208231204904088c1804c01a0900d018040648006800288880148102881004953d0079d001ce400e70205b5002d282001032004140010500041400106),
  (0x68c94a4c570c94962828283808080808080ff, 0x1ae40162806146820c02654c06006c1801618000618040640102963910564411225100501900144b54822c550566e00006c0b8a8094c420a620231608364401b208059101488048014440180c004140010500041400106),
  (0x68c94a4c570c96132828283808080808080ff, 0xa2212002888a304800718002894a00c880148200920814100894800e3004064002890201c36408182048a62026c880364100b220830a820c08480061801122004140010500041400106),
  (0x68c94a4c570c988e2828283808080808080ff, 0xcd808302916c022060e040e520030910406306042401704102c108024820505f1081e7020b3a0849d84369411e6c00735002dc8014c420495040c4c0800a240140c004140010500041400106),
  (0x68c94a4c570d119a2828283808080808080ff, 0x94a08),
  (0x68c94a4c570d15132828283808080808080ff, 0x94a08),
  (0x68c94a4c664c549c2828283808080808080ff, 0xc1800606001444d8804539015650134e40122012004140010500041400106),
  (0x68c94a4c664c56192828283808080808080ff, 0x4032010188040b001032004140010500041400106),
  (0x68c94a4c668c549a2828283808080808080ff, 0x200d1000c30801482009210049040232a2a0ad880830a82488048194400ca08004140010500041400106),
  (0x68c94a4c668c55192828283808080808080ff, 0x9281118448a400a55a40406121022120080c402450e70209c9414ca6076350033a8058d040ce204615026c4040328801941001032004140010500041400106),
  (0x68c94a4c668c94992828283808080808080ff, 0xdc800),
  (0x68c94a4c670c519c2828283808080808080ff, 0x1ed001),
  (0x68c94a4c670c529a2828283808080808080ff, 0x3000b002248d100c688048a16080030c511097b80054c607ed001bca00dc54075c0816d400a4a0818540800a2451c0430a821420300d41006a02004140010500041400106),
  (0x68c94a4c670c53192828283808080808080ff, 0x6848a104892048020310081339c08265303b6a005a50425a02061502694042480301a04401032004140010500041400106),
  (0x68c94a4c670c54962828283808080808080ff, 0x10068800618400a41004908024820119ee00166c10cb81025c0212201228c10144030014440180c004140010500041400106),
  (0x68c94a4c670c56132828283808080808080ff, 0x3681102a060a11080190c2085114203001444400a41004908024820119ee001d70201854100061801122004140010500041400106),
  (0x68c94a4c670c92992828283808080808080ff, 0x1002904012420092080465b5002d282001032004140010500041400106),
  (0x68c94a4c670c988d2828283808080808080ff, 0x4038604922988400c430d080925203001445ee001c7820eac103d6003ce801e7020b3a085a901031700189810184880061801212004140010500041400106),
  (0x68c94a4c670d11992828283808080808080ff, 0x16b400),
  (0x68c94a4c670d14932828283808080808080ff, 0x288849290186103200f0c0320c0a11080190c20851002888801482009210049040230c2a04d480830a824880480061801122004140010500041400106),
  (0x68c94a54368c549c2828283808080808080ff, 0x30504),
  (0x68c94a54368c56192828283808080808080ff, 0x30504),
  (0x68c94a54370c529c2828283808080808080ff, 0x30504),
  (0x68c94a54370d12992828283808080808080ff, 0x6a08),
  (0x68c94a54370d188d2828283808080808080ff, 0x30504),
  (0x68c94a54564c549c2828283808080808080ff, 0x31c2820205200919032c800164800a22b421048944356012b3209d7800f360059101801830d9808ccd045bb0036b4016ad00fc42071e082cd82195a08fa5000182440030ccb90025e802d080894a08004140010500041400106),
  (0x68c94a54564c56192828283808080808080ff, 0x80c582048c100c0304901824408064c10283220919101917a00a681145c80b244100030cb5a00cad0452f40169500b4202252820c2a0801032004140010500041400106),
  (0x68c94a54568c549a2828283808080808080ff, 0x61404),
  (0x68c94a54568c55192828283808080808080ff, 0x122410)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x68c94a54568c94992828283808080808080ff, 0x98a08),
  (0x68c94a54570c519c2828283808080808080ff, 0xb5a00fc8207e2103ce04166c10fa5002d082094a08004140010500041400106),
  (0x68c94a54570c529a2828283808080808080ff, 0x61404),
  (0x68c94a54570c53192828283808080808080ff, 0x67402814148080c40204c6140673a005bd003f1081b5a00fc82079c0826a505f520035a802d0821684044a5041854101a04401032004140010500041400106),
  (0x68c94a54570c54962828283808080808080ff, 0x3b82752204c6a0a237050b981c0824883140108a210248000c3144499284304910c448848a324090248012a20089622906405344481240070c0c2818401a200e0c200323a9102800c8102480812135c08322412020317381079908202544040382c4836a9046e900c94218489049d28080a03200186100293e81026140c200d100706000618400a4102427522042050410288e6c00a40920044b01028220052000c308034410282400646a90449b046f100d3a882a48861aa20871504070210380881c02568404a6411e0113324411920486a8220c0c48100e06042428892009510154240030cf5200e3910644225aa41126c11a81130c281875105f4a00354410e2a080e04207011038049d2808005126ec00b36085ab401684104a504252808014440180c004140010500041400106),
  (0x68c94a54570c56132828283808080808080ff, 0x61504),
  (0x68c94a54570c92992828283808080808080ff, 0x92208),
  (0x68c94a54570c988d2828283808080808080ff, 0x16c400),
  (0x68c94a54570d11992828283808080808080ff, 0x94a08),
  (0x68c94a54570d14932828283808080808080ff, 0x61504),
  (0x68c94a54668c54992828283808080808080ff, 0x342408848020311002936012182212c002c262030a10480225800d09022120040a4d880830a8203e8001e40407022038090328801941001032004140010500041400106),
  (0x68c94a54670c52992828283808080808080ff, 0x308510c103040920400a4828493320976012020490080465a1042d08086150407d0003e080a10485080c0681101a8200d40401032004140010500041400106),
  (0x68c94a54964c529c2828283808080808080ff, 0x2280640c14400592008920182c18f04166c10936486e2823e94000758003a48018244018180018665c8012f40168404182880c14100d41006a02004140010500041400106),
  (0x68c94a54968c519c2828283808080808080ff, 0xb9a00fc8207e2103ce04166c10dc504664a0132410182880c1410194400ca08004140010500041400106),
  (0x68c94a54968c529a2828283808080808080ff, 0xaa08),
  (0x68c94a54968c53192828283808080808080ff, 0x71500),
  (0x68c94a54968c54962828283808080808080ff, 0x132410),
  (0x68c94a54968c56132828283808080808080ff, 0x61504),
  (0x68c94a54968c92992828283808080808080ff, 0xaa08),
  (0x68c94a54968c988d2828283808080808080ff, 0xa2420103102a08819019ce80104424738106c8808cc820664040c144060a080aa20055040184880061801212004140010500041400106),
  (0x68c94a54970c52962828283808080808080ff, 0xd4040180c004140010500041400106),
  (0x68c94a54970d12932828283808080808080ff, 0x6a08),
  (0x68c94a64364c549c2828283808080808080ff, 0x19f001cf020e3c1059b0425c104004140010500041400106),
  (0x68c94a64364c56192828283808080808080ff, 0x342400a2264412170410a2a09a2080d10204880614403001032004140010500041400106),
  (0x68c94a64368c549a2828283808080808080ff, 0x51504),
  (0x68c94a64368c55192828283808080808080ff, 0x173401),
  (0x68c94a64368c94992828283808080808080ff, 0x80149a0090d000c332080a2a0801032004140010500041400106),
  (0x68c94a64370c519c2828283808080808080ff, 0x3360875202001818060192a6020ac20856102004140010500041400106),
  (0x68c94a64370c529a2828283808080808080ff, 0x51504),
  (0x68c94a64370c53192828283808080808080ff, 0x12240c9002c0129080342400a22aa84104060ae29036b401f90409594140a0a40406201026738106d2822aaa092a981faa003d480051502754041454101a04401032004140010500041400106),
  (0x68c94a64370c54962828283808080808080ff, 0xc1a2092a4aa8888081c4125495d280871504944484082484052410182200522c6825534134c82328886354410e2a0850124f4c004a20c35102001b08001862c5824080c4800c804038200320040a401c1858944840a339810a060328928251248eac2040192254444448448a26081028c0018610029026a1b02092104581062804052401b0820052000c30401314843058b04d210c151030b1a094b980c0824883140500a210149006c20801480030c280912a6825d3010400a4030193544134012102092892a0448448401300e06020052000c334012102092012a80095134018002544810491062804052401b0820052000c31001900e0421045801290800618400a41004c00814900190800c80203135441290861a2202d10097c1204aaa0a2048c080c204060a24a04a2248810496801216601b02092d002401018963412f140528886140490e2a08208b0d00481062804052401b0820052000c3020305a008876c00b36084014440180c004140010500041400106),
  (0x68c94a64370c56132828283808080808080ff, 0x51104),
  (0x68c94a64370c92992828283808080808080ff, 0x10029003424c4824d0048080a48801480030c080c1080262da80369411aea00555400a2a0801032004140010500041400106),
  (0x68c94a64370c988d2828283808080808080ff, 0x1e84800660601ac801406400b2454444538482a8a0800a2218b04531083401104c48405019001448401301028c080c204060bbc003ce801e7020b3a08563412561202b0820184880061801212004140010500041400106),
  (0x68c94a64370d11992828283808080808080ff, 0x8512001a0400a40018604060b40111a00182809253c0849f0436b401a7a00f38104090c06d821b4a08d6d002a6a01ac800d60202b2020a2a0801032004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26235000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x68c94a64370d14932828283808080808080ff, 0x51104),
  (0x68c94a64564c549a2828283808080808080ff, 0x292809b2200d0044040a23641000030c078902c88201ea000b504004140010500041400106),
  (0x68c94a64564c55192828283808080808080ff, 0x10509220052040a0b40111a00180609203048840130400a4d81406c0820604300030ce7800dad004048a1ce041b1a08d2d4029480894a0818d0403d40016a0801032004140010500041400106),
  (0x68c94a64570c519a2828283808080808080ff, 0x4288021422ac90a48c20006195710178504958c08014449024804a28024190100e00051204a2215c40f605014940405a8253408bac00692308ab081a409200449856302010a2010188db04369820a781052508004499000d000186007030022640071800289400340014440030cc02265a608351081571012ac90a528812049000a22011263c2824803440945003091008510100e001430200527d0207ac10210282d00447780079e0036b401e7020d3d0029282094a08004140010500041400106),
  (0x68c94a64570c55132828283808080808080ff, 0x14350488e11c890602b8460a43000a19001449294045110c02521014508a304401b0228c12352211001900514478442946211a9108d41849120c01d4100a289150a32888601450aa8147b0208a520202d410180641018c28c42014509001901028808141252880a344051904052181460900144453505d81010050c8a221807504181093a80331c0a2f0a09754046c0a03604114a40405a820290c018064302182ec10bc2824a260400a2248124252808a304802358481210c08600a284021520038c01018800a2408070f70008091439c083ea400a52082528200061801122004140010500041400106),
  (0x68c94a64570c91992828283808080808080ff, 0x14f400),
  (0x68c94a64570c94932828283808080808080ff, 0x10029040130005120501953101364401a0088081446c82001e840b220807a8001d4100061801122004140010500041400106),
  (0x68c94a64664c54992828283808080808080ff, 0x6848a1048304181820601c08800e3000512001860304900e02401032004140010500041400106),
  (0x68c94a64670c51992828283808080808080ff, 0x1a120051114209002a44005121820c73c006d6803ce041b4a08d3d0001a04401032004140010500041400106),
  (0x68c94a64670c54932828283808080808080ff, 0x10e612060324a9846c12000ea05a0090202580c1240028640051218206080a490e612060324a9846c12000ea05a0090202580c1240028640051214e188050c804a882323318d0c1a7084028640254411919c00340db042b1a09d00601c1280608307043028d102401335c0200b504070280300c804a8806032028a23b20840a28831e08a82c2f00717e010770183911097321074018070c203825001d40b40120014320028940034046467a00c0050190145100c0640254402530144c0820704a221248026010188405245088418206002888801485110c00d843c043740120208b0202581422806092001432002890c10304052401b0220052002888a1018410a2438a48802606092010382480260300c80c06405144028a13544101c0a008070182480095134018102092d0024040e09200980205266c10b454150e60607502d00480050c800a243040c101490402300061801122004140010500041400106),
  (0x68c94a64964c519c2828283808080808080ff, 0x2001a04a184065840c084800619125028924144904800a242048ca6a10e80220080c40224c03091000c3002464a980c1810c0c0848ac606c880c00c18100293ea003dd001f9040f582079e003cd801f8a00fc42079c082cd821b8a088385001c2080e102004140010500041400106),
  (0x68c94a64964c529a2828283808080808080ff, 0x12c606a980c28891322033640200051230e024c804aa8245a00881004c102230201244d921b8a08974480a2a400c1220018652501364401b2080591041454100d41006a02004140010500041400106),
  (0x68c94a64964c53192828283808080808080ff, 0x200521002904013010092e7400f38106e282201032004140010500041400106),
  (0x68c94a64964c54962828283808080808080ff, 0x193010401a206091000c308014810092d0044448048014440180c004140010500041400106),
  (0x68c94a64964c56132828283808080808080ff, 0x102c4500ca64420b220828a826882000a28404062d10206880434401030212068820340880061801122004140010500041400106),
  (0x68c94a64968c519a2828283808080808080ff, 0x5a4090c30494f021a6c108c0848028480030c0112601018804284401a2030910050c000618400a4080496802239e0035f001b9a00f38106e2823535002ba80145410194400ca08004140010500041400106),
  (0x68c94a64968c55132828283808080808080ff, 0x10189001902048c18144100290080c4800c80028908123060520302882005204024bdc003de001f9200fc8204048a1ce041b920895d400a2a0830212065100328200061801122004140010500041400106),
  (0x68c94a64968c91992828283808080808080ff, 0x80149a0090d000c3320800ea0801032004140010500041400106),
  (0x68c94a64968c94932828283808080808080ff, 0x1a88080051110029020125a0088890090c08480061801122004140010500041400106),
  (0x68c94a64970c51962828283808080808080ff, 0x1de001)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26865000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x68c94a64970c53132828283808080808080ff, 0x2031008d20080c40204c77400b3e004bb0437a401fc040f381049f04378411f54007a9000a2a0807b00039810c08480061801122004140010500041400106),
  (0x68c94a64970c92932828283808080808080ff, 0x10029040130005128c01968022082309f8081bc20886cc0d75400aaa08a62026c880364100b220828a820c08480061801122004140010500041400106),
  (0x68c94a64970d11932828283808080808080ff, 0x7e0207401115b4002da806b20000321801b020243000850b58080ac80828a820c08480061801122004140010500041400106),
  (0x68c94a64a64c52992828283808080808080ff, 0xc8824d000c030490182455d0201820c001c6000a244d92107580536087444100030cbca00dc5046b2a015840428a8201a8200d40401032004140010500041400106),
  (0x68c94a64a68c51992828283808080808080ff, 0x10029022344101921820c02212004289000d00824810029040131cf001b9a00f38106e28235350028a820328801941001032004140010500041400106),
  (0x68c94a64a68c54932828283808080808080ff, 0x51504),
  (0x68c94a64a70c52932828283808080808080ff, 0x7302),
  (0x68c94a8c368a949c2828283808080808080ff, 0x30a10081480888801c0c032090c2c08a12180183000c0c73c00400619cd00866c046bc007d30038f04174c10b2682756400aba00545044594022c82070180380821c04080ca2006504004140010500041400106),
  (0x68c94a8c368b149a2828283808080808080ff, 0x51504),
  (0x68c94a8c368b15192828283808080808080ff, 0x2001a031112c2060000c30062c408860c2024610060602456b02135c108ccc0ea6a0006418545041c5400a2a080da08380c01c0410e020401032004140010500041400106),
  (0x68c94a8c370a531c2828283808080808080ff, 0xc1800606001444c280cd68081c0600e020870102004140010500041400106),
  (0x68c94a8c370a929c2828283808080808080ff, 0x364106005120059200288800618822888224835023460244d408d18091000c3080148822888224821e82400a24a2a021858100288881118200a297808c3d0441886001830d58083ae0071e082e9821e6a006ae001574014c410515041c0600e020870102004140010500041400106),
  (0x68c94a8c370b119c2828283808080808080ff, 0x2044600288880148200a2c2060001c6000a2408070001862003210019002144010a17e8007e2103e9081f5800fc8205d30438d800c6820634040e030070104380810360801b0200d808004140010500041400106),
  (0x68c94a8c370b129a2828283808080808080ff, 0x51504),
  (0x68c94a8c370b13192828283808080808080ff, 0x2a44005120320c00a1900409984050c200c30a0301b024c280cc300602418b080918401894809032060e2a0051504380c01c0410e020401032004140010500041400106),
  (0x68c94a8c370b14962828283808080808080ff, 0x20a8210051106220c32403012205031018860040a584048950093360200c4240030c74c109c4c006260470180380821c0408014440180c004140010500041400106),
  (0x68c94a8c370c560e2828283808080808080ff, 0x20032210160400a44006408028917412cb808054244b008b04091484240018602a061930180170264826292808014440a84896011608120080c5fc001f6400fd0205d904270180380821c040800a240140c004140010500041400106),
  (0x68c94a8c370c960d2828283808080808080ff, 0xc10280101918901800a22c190402a18304110200a2020b1608121001900416201921001449a8a0ad440d020320201c316823ce400c7220531083f8003ec801fa040bb2084e030070104300910c04880061801212004140010500041400106),
  (0x68c94a8c370d148e2828283808080808080ff, 0x31e0832b41162d048c2c0aa2a0a327030051171602254024cd808024246b81014941070180380821c040800a240140c004140010500041400106),
  (0x68c94a8c370d150d2828283808080808080ff, 0x31e082c5a09012287381035b000ada00a5208292820e030070104300910c04880061801212004140010500041400106),
  (0x68c94a8c568a949a2828283808080808080ff, 0x98a08),
  (0x68c94a8c570a531a2828283808080808080ff, 0xca02165004b95080c2844022a100144a878092c012181116508201a8240c06205e021a61879608149440a48300070325a821ae04102029010148040994f40187a08d250406141030a02004140010500041400106),
  (0x68c94a8c570a919c2828283808080808080ff, 0x6504),
  (0x68c94a8c570a929a2828283808080808080ff, 0xd410),
  (0x68c94a8c570a93192828283808080808080ff, 0x3580a32d41079410019030a4a4a01a18284920c088862424902426950461814185018601243009128098b0013104490481210c088a001a01028848121040630046900071800186180488040984088c181114003408014810288100517b40075c0826d821b6a005b40800c81800512a7a00f39000088a1ce040a62080c28206140401032004140010500041400106),
  (0x68c94a8c570a94962828283808080808080ff, 0x614040180c004140010500041400106),
  (0x68c94a8c570b119a2828283808080808080ff, 0x7a8106001a01018ca4a02650820e16000c860c2044000c300428584048b58100c088820511280323844202d412101603022200a18100290e130172103f84409c0c08006186012220446040a2040145fa001f5800d3d007e41030f411b5a005250406141030a02004140010500041400106),
  (0x68c94a8c570b15132828283808080808080ff, 0x31302),
  (0x68c94a8c570c550e2828283808080808080ff, 0xb4a00),
  (0x68c94a8c570c948e2828283808080808080ff, 0x25e803ae041c7820bb2084d98430f411e6c00735002dc8014c420185040c280800a240140c004140010500041400106),
  (0x68c94a8c570c950d2828283808080808080ff, 0x14e400),
  (0x68c94a8c668a94992828283808080808080ff, 0xd8808300910194400ca0801032004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26640000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x68c94a8c670a519c2828283808080808080ff, 0xd7800fc8207e2103ae04174c10ac68240ca0806502004140010500041400106),
  (0x68c94a8c670a529a2828283808080808080ff, 0x200a210541142030c02486012210541142030c024860122081c4040e081aa0904092a4a02024192129206b82179500018848006188228840064005090401441008c011246b810292820a2a08004140010500041400106),
  (0x68c94a8c670a53192828283808080808080ff, 0x6848d304a6150474c10cb4041246100d5100038c0014480061860122694042480301a02401032004140010500041400106),
  (0x68c94a8c670a92992828283808080808080ff, 0x222201111004484e98214918403544000e3000512001861804880342400a22284065310414541001032004140010500041400106),
  (0x68c94a8c670b11992828283808080808080ff, 0xc81804831006860034246b8210018600850b0809184018b581043d046d680001032004140010500041400106),
  (0x68c94a8c670b14932828283808080808080ff, 0x190300a0320310c0050c8a8a1a0c8309500945106019030062180038c0320c0a8a1a00512389801c6080a22183130200d81002888a101861104308110188480061801122004140010500041400106),
  (0x68c94a8c670c548e2828283808080808080ff, 0x126303a8a82a46c25a2a0a9330868886a98c0c0061951505001865210925804526022c8a026440314940400a222840618048bdc003ec80176410cb810000a240140c004140010500041400106),
  (0x68c94a8c670c550d2828283808080808080ff, 0x5494175b000ada007a5001c2c00e141070304a52082928080306400a22284061804880061801212004140010500041400106),
  (0x68c94a8c670c948d2828283808080808080ff, 0x50888080467d02075c082ec82158d04b520200306400a22284061804880061801212004140010500041400106),
  (0x68c94a8c964c560e2828283808080808080ff, 0x16c821f6080bf0405e8603f408164a82ad0c0dd9200ec820001861b048000a240140c004140010500041400106),
  (0x68c94a8c968a531a2828283808080808080ff, 0x2da0420670800a1200288ad30430350d38881000c30c0244ca808545041c5400a2a0914012004140010500041400106),
  (0x68c94a8c968a919c2828283808080808080ff, 0x6504),
  (0x68c94a8c968a929a2828283808080808080ff, 0xaa08),
  (0x68c94a8c968a93192828283808080808080ff, 0x195010711021881101903000e3000512001861804906202401032004140010500041400106),
  (0x68c94a8c968a94962828283808080808080ff, 0x116410),
  (0x68c94a8c968b119a2828283808080808080ff, 0x6142460124044300050900061802142c20240028888111860122b5810a22220d70426b105444441022304154000a22001861c4480c03083003200a18100293d60037b001aba0084024be410317411a9a802a2820e2a0051504004140010500041400106),
  (0x68c94a8c968b15132828283808080808080ff, 0x4088c064180c2848811181009227812fe80052851088888f9040fa81075c0826b8211998190223001444942888a109222220110c1840c0c20440d484c622244350d0320c6b81040c8184d8250603804024b0811008860c20244401480c8180425201228009110c230010092200525090930c821942104a10c032060110c002444c2028006c2308031ea021b58109ae08464627125101888901906000e3000512180192a2820e2a0051504308821840880061801122004140010500041400106),
  (0x68c94a8c968c550e2828283808080808080ff, 0xaca00),
  (0x68c94a8c968c948e2828283808080808080ff, 0xed801d7020e3c107b2012c9a09a2a828c9c0c01445c98081b28133208199010705025450444804800a240140c004140010500041400106),
  (0x68c94a8c968c950d2828283808080808080ff, 0x416240064102230082c4800c8005111022304014404162400640028888111810092020b1022123dc003ec801e702051901199040cc808545041804880061801212004140010500041400106),
  (0x68c94a8c9709919c2828283808080808080ff, 0x1f9001),
  (0x68c94a8c9709929a2828283808080808080ff, 0x108708100921d4090044c9454040d830031060c284801444c480cdd0087e8007f20026d821aea00fe020692820a2a0838a80180490028487112028a821804880c61006302004140010500041400106),
  (0x68c94a8c970a53162828283808080808080ff, 0x50d417970014342451d045210c0e0a040650c0601900144b86809bc2005e10103284a968093c01030c11006c20006186012261c04450048014440180c004140010500041400106),
  (0x68c94a8c970a92962828283808080808080ff, 0x18a28a08070608260089094e6038f0414b980a1e824c02448730951d800310c33c0231e41175c0080144bb8802aba01fc040e78105d30434c4105150428a808014440180c004140010500041400106),
  (0x68c94a8c970b11962828283808080808080ff, 0x1fa001),
  (0x68c94a8c970b13132828283808080808080ff, 0x4a310211900c888080709c0280081306006401432002890c284985019bc010032067e0204e2a0051504308821840880061801122004140010500041400106),
  (0x68c94a8c970c530e2828283808080808080ff, 0x1fc001),
  (0x68c94a8c970c928e2828283808080808080ff, 0x2da803ae041c7820bb2084d984359411e6c00735002f88014c4203828128a82000a240140c004140010500041400106),
  (0x68c94a8c970c930d2828283808080808080ff, 0x322024c280c00511644823f80038f041fc800bba007f01034c42076410f3a0039c801ce040634041804880061801212004140010500041400106),
  (0x68c94a8c970d118e2828283808080808080ff, 0x15b401),
  (0x68c94a8ca64c560d2828283808080808080ff, 0x1b04800061801212004140010500041400106),
  (0x68c94a8ca68a519c2828283808080808080ff, 0xaf201f9040fc420411091ae04174c10eb48015b400a8a088b2804590400ca0806502004140010500041400106),
  (0x68c94a8ca68a529a2828283808080808080ff, 0xaa08)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26550000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x68c94a8ca68a53192828283808080808080ff, 0x12d0d00d09022180080a4040520102602ac22d3042253138a288145440e22040071800289000c30c0244ca808545041c5400a2a0801032004140010500041400106),
  (0x68c94a8ca68a92992828283808080808080ff, 0xaa08),
  (0x68c94a8ca68b11992828283808080808080ff, 0x32203003424088600018600850b08091840183009218048ad60420c81835c10c5d046a6a00a8a0838a801454101b41001032004140010500041400106),
  (0x68c94a8ca68b14932828283808080808080ff, 0x51504),
  (0x68c94a8ca68c548e2828283808080808080ff, 0xaca00),
  (0x68c94a8ca68c550d2828283808080808080ff, 0x112410),
  (0x68c94a8ca68c948d2828283808080808080ff, 0x101904014410490204467b200511110800c8fa0408221235c083ab20055d0055101199040cc808545041804880061801212004140010500041400106),
  (0x68c94a8ca709519c2828283808080808080ff, 0x6302),
  (0x68c94a8ca70992992828283808080808080ff, 0x1a1200511312033f20035d401fc040f71002b0820a2a0838a801c4480a2a086012430091018c200c60401032004140010500041400106),
  (0x68c94a8ca70a52962828283808080808080ff, 0x8070031093ae00557403f808174c108089235c081584105150428a808014440180c004140010500041400106),
  (0x68c94a8ca70b12932828283808080808080ff, 0x51504),
  (0x68c94a8ca70c528e2828283808080808080ff, 0xa6a00),
  (0x68c94a8ca70c530d2828283808080808080ff, 0x18c6080c032ac202005c0800a24a4a0200c1900288985019b90119ca08c6d04587413da400d6c002b6801cd400c6a08ac2081804880061801212004140010500041400106),
  (0x68c94a8ca70c928d2828283808080808080ff, 0x15c400),
  (0x68c94a8ca70d118d2828283808080808080ff, 0x1af001),
  (0x68c94a8cc68a519a2828283808080808080ff, 0x200a2c80446401200c22401c0c02029008508014456b02135c10af8805f1403f8081044246b8104f3043bc2005e5002a28200ca0806502004140010500041400106),
  (0x68c94a8cc68a91992828283808080808080ff, 0x6504),
  (0x68c94a8cc68a94932828283808080808080ff, 0xc28402052022221430300c82401b02a2a82115436888480614201029011110a181806412005113780253c41322032ee0043720237c003f8801fc040e78105b1413ba2005d5002a2820c220861022032880194100061801122004140010500041400106),
  (0x68c94a8cc709519a2828283808080808080ff, 0x6302),
  (0x68c94a8cc70991992828283808080808080ff, 0x10051640223200316b020ada00d3d007f0103ce0413cc10d65047b9001dc400b5a00018c100c60401032004140010500041400106),
  (0x68c94a8cc70a51962828283808080808080ff, 0xf9801),
  (0x68c94a8cc70a53132828283808080808080ff, 0xc90064b0049b501030a1200d8100288985019bc010308821840880061801122004140010500041400106),
  (0x68c94a8cc70a92932828283808080808080ff, 0xe300051294019362033244200444401121448849f5003f0281c9140184603f01039e041ee2006ca803244114c40406a822ea80298820a2a08308821840880061801122004140010500041400106),
  (0x68c94a8cc70b11932828283808080808080ff, 0xf501088cc4dd30439c8000038c00144a500649c808ca0406501032802194008308821840880061801122004140010500041400106),
  (0x68c94a8cc70c518e2828283808080808080ff, 0x1ee001),
  (0x68c94a8cc70c918d2828283808080808080ff, 0x1ee001),
  (0x68c9522c370c551a2828283808080808080ff, 0xb410),
  (0x68c9522c370c949a2828283808080808080ff, 0x30302),
  (0x68c9522c370c95192828283808080808080ff, 0x30302),
  (0x68c95234370c549a2828283808080808080ff, 0xc2160020525002635880cac607e908004a22009511810918a449840581860c004a84020525002635880f9d001ce08004a22009510c3060020525002635880f9d00009444012a27203021c180c0848f6040982c2060218800c80462600144b90120c084862501280130080c42008c2015105cc0c0ea04b15054b181fa120390121094900824900144951818c4a2000a1800288802849f80815002600950800a25a040c00a1200288b91011c8018ab80185cc0f9e0033940598a82f588069e02209444a5a08b5880cac607ce04005a823a2826001a007144078810c04301c0440e0121004602d4139012060b0840064009510038180051219a82b5880d2c606c0848625012801301c084550a52a85198606000e31094900483203818000a2404062012a2425240120c80e06000289009510040a59e08119a82f38201810910e0c005a824a14362a14969810b4a0801ec08c2160110b206a8202d4101a249690906440c18606000e3006a127450483804be810260b08180860802300284800a223040620032104524a004c048320381801c0a00e012020b2200320080c531505f8140982030605104088800a12080230811402008c080c13128206060830302004140010500041400106),
  (0x68c95234370c55192828283808080808080ff, 0x76910249005212034142001a002450054264092402092401f0860424280130140c8041648006803418002a44005120122201018be81025522300d0c15428c60218408a0080c12aa09204920204981814400549081111c80a0d1202449413e05023350566c10312883901200b50420949040608401185530300d09182031d1412c4a08181820c0c081a04401032004140010500041400106),
  (0x68c95234370c94992828283808080808080ff, 0xa404c4082480ea0841292304060c0a208111010182100467d0205d141217303f640047d0022ea00075027240403d4001e82030304181810310901602401032004140010500041400106),
  (0x68c9524c368c551a2828283808080808080ff, 0xc8808),
  (0x68c9524c368c949a2828283808080808080ff, 0xc8808),
  (0x68c9524c368c95192828283808080808080ff, 0xc8808)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25380000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x68c9524c370c531a2828283808080808080ff, 0x226400b240018602f0106022401c0c1004904060801445d6201b68109b6085ec402cea01204447d02079c0824f8216b50031282060a0830502004140010500041400106),
  (0x68c9524c370c55162828283808080808080ff, 0x600160148609724126e10b54900db04204a42020310091135c082cd82100d84006c0bd9000eca006ad0031282264a0132410182820c1408014440180c004140010500041400106),
  (0x68c9524c370c919c2828283808080808080ff, 0x2001a004064001862003210019002142195818c124040124aa21303092248c0818849a941119581f240400061980098182480802480303001830992400c1600811400181810049000c302030440888005114a00c8080c808070010a16391072c80a301124b2828060c352823cd40006e107b400793000c982064c044c940060a0830502004140010500041400106),
  (0x68c9524c370c929a2828283808080808080ff, 0xc2a08),
  (0x68c9524c370c93192828283808080808080ff, 0x82c40030c5012930a0300d04801a1200511480148080c8041620018628094b000b0c280c034120068480144520052010267780079d001ce040634040c141060a0401032004140010500041400106),
  (0x68c9524c370c94962828283808080808080ff, 0x20b120032004aa0800c80102908024b2a80a15525d01443a282390110c8818f80449820c8c14244108cee800f360000361001b02080c2006c2081140200920018604060881110c582062c044c94026482122012182820c1408014440180c004140010500041400106),
  (0x68c9524c370c96132828283808080808080ff, 0x250065820480541804428800e30020584006438a82304181200c2b510803b01000e3006c0c9110965031595021820c0054280574141d8203011200c8608024803604408a000d811022202030810182f7000f2a00394080ca808182820c14080061801122004140010500041400106),
  (0x68c9524c370c988e2828283808080808080ff, 0x60a040140c004140010500041400106),
  (0x68c9524c370d119a2828283808080808080ff, 0xc4808),
  (0x68c9524c370d15132828283808080808080ff, 0xc4808),
  (0x68c9524c570c919a2828283808080808080ff, 0x50a08),
  (0x68c9524c570c95132828283808080808080ff, 0x50a08),
  (0x68c9524c670c519a2828283808080808080ff, 0x2d4101e204900c40038c001448006182718228c0c6d820591031ec08020450080248401241008cd7800db4046d28236f0019da00ccd40404289ae04119a82cbd00256820c4a08004140010500041400106),
  (0x68c9524c670c55132828283808080808080ff, 0x1450a3c900664821324089ec2006440c142031d94002538336c10942030ca146051420203100144be8103ec08020450080248401241008cf70008091135c08233505625041468200061801122004140010500041400106),
  (0x68c9524c670c91992828283808080808080ff, 0xc24245080c005110310901e044007180018601848a56820075026a40403d4000ea0801032004140010500041400106),
  (0x68c9524c670c94932828283808080808080ff, 0xe320331909e41033d40205080c785048c1c2060a19f408120450080248401241008c03a81352020a34100f50003a824880480061801122004140010500041400106),
  (0x68c95254368c549a2828283808080808080ff, 0x30504),
  (0x68c95254368c55192828283808080808080ff, 0x30504),
  (0x68c95254368c94992828283808080808080ff, 0x30504),
  (0x68c95254370c519c2828283808080808080ff, 0x30504),
  (0x68c95254370c529a2828283808080808080ff, 0x30504),
  (0x68c95254370c53192828283808080808080ff, 0x30504),
  (0x68c95254370c54962828283808080808080ff, 0x30504),
  (0x68c95254370c56132828283808080808080ff, 0x30504),
  (0x68c95254370c92992828283808080808080ff, 0x30504),
  (0x68c95254370c988d2828283808080808080ff, 0x30504),
  (0x68c95254370d11992828283808080808080ff, 0x30504),
  (0x68c95254370d14932828283808080808080ff, 0x30504),
  (0x68c95254570c519a2828283808080808080ff, 0x50a08),
  (0x68c95254570c55132828283808080808080ff, 0x50a08),
  (0x68c95254570c91992828283808080808080ff, 0x50a08),
  (0x68c95254570c94932828283808080808080ff, 0x50a08),
  (0x68c95254670c51992828283808080808080ff, 0x938814894125e0403040c0038c001448006180612295a083128201a04401032004140010500041400106),
  (0x68c95254670c54932828283808080808080ff, 0x284060129080a284040620102919428c81140650a340064009510a1610402a228406006c0881140650a3284061022802071020490080467b800581091ae04136c1089cc0c0ea043040c625041468200061801122004140010500041400106),
  (0x68c95254968c519a2828283808080808080ff, 0xc8808)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x68c95254968c55132828283808080808080ff, 0x122410),
  (0x68c95254968c91992828283808080808080ff, 0xc8808),
  (0x68c95254968c94932828283808080808080ff, 0xc8808),
  (0x68c95254970c51962828283808080808080ff, 0x5d82160826142860a1064c084862d806001600449808070010a26781059b04206b0203091006c23b9000dca00625044c94026482007302182880c1410014440180c004140010500041400106),
  (0x68c95254970c53132828283808080808080ff, 0x80c40234802031008133dc0025d821ef000f3a00460b002b50527d00fe02079c0824f82163d003128200f60007302182880c14100061801122004140010500041400106),
  (0x68c95254970c92932828283808080808080ff, 0xc2a08),
  (0x68c95254970d11932828283808080808080ff, 0xc4808),
  (0x68c95264370c519a2828283808080808080ff, 0x75820416a200b50403a8201ac084091800a2200e0c03c408c103000512080c208026016a20061220038c002888038300f1023040c001448203082009800a120300cbd1001a0088204447a0201d1010c4a08004140010500041400106),
  (0x68c95264370c55132828283808080808080ff, 0x3c8225e05121d303a6811bb28001f6000f50005a8203c4080321801b0200d810406100144410182f440068022081111e8080744043128200061801122004140010500041400106),
  (0x68c95264370c91992828283808080808080ff, 0x10184080c17a020000618e880830d0403d4000ea0801032004140010500041400106),
  (0x68c95264370c94932828283808080808080ff, 0x80c204060bd0100e880807a8001d4100061801122004140010500041400106),
  (0x68c95264970c91932828283808080808080ff, 0x7104),
  (0x68c95264a70c51932828283808080808080ff, 0x7102),
  (0x68c9528c370a531a2828283808080808080ff, 0xa920698208a580240916206a090241922e812d620969504722083900c1166084b3040c04880ce1001424028b1000c30120c80b40c060314b50435c08204052020290081323e8031750187a0885d414c144060a08004140010500041400106),
  (0x68c9528c370a919c2828283808080808080ff, 0x6504),
  (0x68c9528c370a929a2828283808080808080ff, 0xd410),
  (0x68c9528c370a93192828283808080808080ff, 0x41a60602440415200a92040612001a004450060324a018b00131ac06100d0c4a418020d3001524028b1411210046841028c1809101054820309000d002228008132da04369820f81409022226a044106980741202b03018849290228224845104b00130c280c185811820880342440888080c20802886a6063150203206182880c141001032004140010500041400106),
  (0x68c9528c370a94962828283808080808080ff, 0x1d0289e8046a8ac0f001304108c081460c048803610101842044410423040144e9a0174c10c594022c82071a00389800c4c08c14106082203288019410014440180c004140010500041400106),
  (0x68c9528c370b119a2828283808080808080ff, 0x40034000e300670806430610300602440142400186200320e0700703023818100851004285f02812044440034000e300670803381610300028480030c40064008508c104440888080c208028a1e823cc800e6020332020c144060a08004140010500041400106),
  (0x68c9528c370b15132828283808080808080ff, 0x31102),
  (0x68c9528c370c550e2828283808080808080ff, 0xe4a00),
  (0x68c9528c370c948e2828283808080808080ff, 0x4590d60d0ca0e8646aa0b0b413499844a808a540251241206212000c33aa012d1a0962d0485d41464e07cd80066c044f90026ca00365023051018282000a240140c004140010500041400106),
  (0x68c9528c370c950d2828283808080808080ff, 0x396807e8103f108176410fa6001d3400f4a0030510182820602440e440072080390100061801212004140010500041400106),
  (0x68c9528c570a919a2828283808080808080ff, 0x6504),
  (0x68c9528c670a519a2828283808080808080ff, 0x80288a101860282081c4040e09001904088800a1208028820119af00153181e391041e88006540d7020cbd0001ea000f410305101828200ca0806502004140010500041400106),
  (0x68c9528c670a91992828283808080808080ff, 0x6504),
  (0x68c9528c670a94932828283808080808080ff, 0x71a00),
  (0x68c9528c9709919a2828283808080808080ff, 0x1b06010092420462e880c20b083a3037c50043d0160ea0bf0280204445a4097e05000b5045d101ac8c0d08118005123041110222040145bb001bc808d65046f60031f401fc0404ed0023682001424305101828200c60806302004140010500041400106),
  (0x68c9528c970a91962828283808080808080ff, 0x6504),
  (0x68c9528c970a93132828283808080808080ff, 0xd062068190301900409808070062180341881a065040c4082c203019000e300204c040380310c05b04704484304110416100360410092f8140102223d14000c4240038c0340c842309380128a2c0411242089082d8231e8810f4088c10441058400d81102220401440051216c11a00b0b0c08840888820624a018a28a20211841888903444800e300051206819006c201a0c40c06402222008130088a1fc0011a9818c54080c819f8080305101828200061801122004140010500041400106),
  (0x68c9528c970c918e2828283808080808080ff, 0x12f401d7020e3c105d90431b41119381f36003f01013e4003051018282000a240140c004140010500041400106),
  (0x68c9528ca709519a2828283808080808080ff, 0x6302),
  (0x68c9528ca70991992828283808080808080ff, 0x6028200a91180a0800a24408880824821023040145dc010df000eec006f202359411bd800e790063e803f8081cf020ced0023682060a2030504018c100c60401032004140010500041400106),
  (0x68c9528ca70a51962828283808080808080ff, 0x1be001),
  (0x68c9528ca70a53132828283808080808080ff, 0xca126d802b4c41400a24a5a0361d0409684cc104401b0261406778007780233c410df000e790063e8021f501fc040e781063c82217505305101828200061801122004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26055000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x68c9528ca70a92932828283808080808080ff, 0x114410),
  (0x68c9528ca70b11932828283808080808080ff, 0x100e00051230981184c080428802142ae208730043bc003be001cf200902223f01039e0418f208f3200398080cc808305101828200061801122004140010500041400106),
  (0x68c9528ca70c518e2828283808080808080ff, 0xe4a00),
  (0x68c9528ca70c918d2828283808080808080ff, 0x1bb001),
  (0x68c9528cc70a91932828283808080808080ff, 0x6504),
  (0x68c95294370a519c2828283808080808080ff, 0xe060048c80164800a22e29043168206024949030e480818209003818012320059200288b8a410c5a08e48080c0492920606082400c18006063920206082400c0c0300cb93000c982064c044594000ca0806502004140010500041400106),
  (0x68c95294370a529a2828283808080808080ff, 0x31504),
  (0x68c95294370a53192828283808080808080ff, 0x1910300286494032600261c504040888b884198209354089f1081080c10802935c083ea0400202901014804099fa001f9040b2a827d500031502714040c54101a02401032004140010500041400106),
  (0x68c95294370a92992828283808080808080ff, 0xc2a08),
  (0x68c95294370b11992828283808080808080ff, 0x5350469a025cc010b58108c94361e0470d41395a1003484a560440030c51492144c4999041cc0102858418209003430090620018600850b080912f40187a08ced00266a01cc800e602033202062a0801032004140010500041400106),
  (0x68c95294370b14932828283808080808080ff, 0x31104),
  (0x68c95294370c548e2828283808080808080ff, 0xed801fa040fc4205d904216703f4c0031282000a240140c004140010500041400106),
  (0x68c95294370c550d2828283808080808080ff, 0x3968075c0838f04176410f360019b400f4a00952083128200061801212004140010500041400106),
  (0x68c95294370c948d2828283808080808080ff, 0x3901100dd20c18091042c8c1640204b000f90100a8a041240c430c920642d04e960243650449906449410140652c40472402002c902030400a22e8904b46824182650209220151326822960243650407281720220a06446080c080c100288b0641112504050194b101060249f0089724040c04890741a0a032566020c7412041241018200511005832d20632c0309603000c908080c802052c7220b920136880a005125a282e2d047d88012c420080c1102223f8003f4081f64003920800061801212004140010500041400106),
  (0x68c95294570a519a2828283808080808080ff, 0x50a08),
  (0x68c95294570a91992828283808080808080ff, 0x6504),
  (0x68c95294570a94932828283808080808080ff, 0x50a08),
  (0x68c95294670a51992828283808080808080ff, 0x5541280684801445c8808c8206720062081245080c100522aa0940342400a22e44046410339003104092284060402325e8000f50007a081c2200e104070808068090194100ca0401032004140010500041400106),
  (0x68c952949709519a2828283808080808080ff, 0x6302),
  (0x68c95294970991992828283808080808080ff, 0x13b400),
  (0x68c95294970a51962828283808080808080ff, 0x61820),
  (0x68c95294970a53132828283808080808080ff, 0x6509019430180656a4048a288182090c304401b02005117aa00062a04e280818a824500480061801122004140010500041400106),
  (0x68c95294970a92932828283808080808080ff, 0xc2a08),
  (0x68c95294970b11932828283808080808080ff, 0x9b20305a22144c4800a24e982128989332080060c800718002890201c2b8823cc010ef000e790067c80240888fc0408085133c0831e4119da000ed40399001cc040664040c54100061801122004140010500041400106),
  (0x68c95294970c518e2828283808080808080ff, 0x13b401),
  (0x68c95294970c918d2828283808080808080ff, 0x100e181248c89044b10101884810092ac809392010014455941106218764043b60032c420cda00e6c1071e0833b401fc040eb810636823ec8009f2003920800061801212004140010500041400106),
  (0x68c95294a70951992828283808080808080ff, 0x6302),
  (0x68c95294a70a52932828283808080808080ff, 0x31504),
  (0x68c95294a70c518d2828283808080808080ff, 0xe5a01d7020e3c105d90431b411fc0407360019b40138410625040184880061801212004140010500041400106),
  (0x68c95294c70a51932828283808080808080ff, 0x788304c011850818108c2080290180c40071840064250a2040148a084c942180802920812460824005115600c00ce10c0848c80480300c90019010098030890085120812421184108c103d10181090800c8010a201014bb10019008820444760201b10100f500032820194080061801122004140010500041400106),
  (0x68c95295170a518e2828283808080808080ff, 0xca040140c004140010500041400106),
  (0x68c95295170a918d2828283808080808080ff, 0x6504),
  (0x68c9622c370c531a2828283808080808080ff, 0x30302),
  (0x68c9622c370c55162828283808080808080ff, 0x30302),
  (0x68c9622c370c919c2828283808080808080ff, 0x30302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def b15 : List (Nat × Nat) := [
  (0x68c9622c370c929a2828283808080808080ff, 0x30302),
  (0x68c9622c370c93192828283808080808080ff, 0x30302),
  (0x68c9622c370c94962828283808080808080ff, 0x30302),
  (0x68c9622c370c96132828283808080808080ff, 0x30302),
  (0x68c9622c370c988e2828283808080808080ff, 0x30302),
  (0x68c9622c370d119a2828283808080808080ff, 0x30302),
  (0x68c9622c370d15132828283808080808080ff, 0x30302),
  (0x68c96234370c519c2828283808080808080ff, 0x68c824024642350d5904210628000e30400b0080c1288a208016010182100467260016401948030030910060c19304000512e48082c8c006060830302004140010500041400106),
  (0x68c96234370c529a2828283808080808080ff, 0x149410),
  (0x68c96234370c53192828283808080808080ff, 0x2031600160080c40204c55504eaa023900314d020a68082c8c0164410a200c181820c0c081a04401032004140010500041400106),
  (0x68c96234370c54962828283808080808080ff, 0x8229250026022160044b1000d0010290381806224948090200580211930449182218a704052028000e314809014a868014486021801b08411490294900a298a004c02524019489406900e06030a1200144852a1a3010c00d841c54108152548090100465a9045db002a9a0974c0448113000a2548090940a685cc0c622483010c74c0432a0492b4051250400c915c5017ac0060416438a8235880d2c607c8810500260381084011810182ef000b360869c0814e010181820c0c08014440180c004140010500041400106),
  (0x68c96234370c56132828283808080808080ff, 0x102c5200c304090a004c0203172a00394081ca010180860c0c080061801122004140010500041400106),
  (0x68c96234370c92992828283808080808080ff, 0x31110188482008c010a65d101668a0bf02815914052014060701000d000511010190188880c4241004601213020305000d0005110101900449002242fb000fd1006ea80348090fa040d7500298820b2300591040c0c106060401032004140010500041400106),
  (0x68c96234370c988d2828283808080808080ff, 0x6060801212004140010500041400106),
  (0x68c96234370d11992828283808080808080ff, 0x3181814809066404144490a0a485112228891008510042843010c080c1183030034240486000289400340042844109205a82520240203042008ce640073010398020cc820591800c0c106060401032004140010500041400106),
  (0x68c96234370d14932828283808080808080ff, 0x7312524060320c3980204c8a08928852028016a2000718002897d02044aa1a572036118994509394823cc01089288001c6000a24400b052d04006c20221441018278540c49440815245142405a886002600360400a228104902d41290120110a20038c00144880160101821004673200398080cc820180860c0c080061801122004140010500041400106),
  (0x68c96234570c519a2828283808080808080ff, 0x149410),
  (0x68c96234570c55132828283808080808080ff, 0x14a410),
  (0x68c96234570c91992828283808080808080ff, 0xb2208030920c0c206060401032004140010500041400106),
  (0x68c96234570c94932828283808080808080ff, 0x6061001122004140010500041400106),
  (0x68c9624c370c53162828283808080808080ff, 0x26c11da0048c1425480902044c0c12402030820092fa04081c4919b043135050ba82fb20012f40097300039825b00400f60007a08182820c1408014440180c004140010500041400106),
  (0x68c9624c370c92962828283808080808080ff, 0x6c8c000e249822186ea00975084ba80a5540d66c0401e823e810230112080c25412348113030490a2242702220036044148c080c2080248aaa0a60032d110401c491444249230206e10031093d0823c8810a401833e0059b0414c410182820c1408014440180c004140010500041400106),
  (0x68c9624c370d11962828283808080808080ff, 0x2003210019010184080c11364871809004848664080320c00a09804848010a20085080361001b02e64007301019904132500182820c1408014440180c004140010500041400106),
  (0x68c9624c370d13132828283808080808080ff, 0x678104602240714403032006c08014440680ce60083320212428492144491a00121812468002348011a100813399001cc04049184332080e2a0007a08182820c14080061801122004140010500041400106),
  (0x68c9624c570c91962828283808080808080ff, 0x5592100d8400648a44a09c881038411180288c0064d58094ad047d0204e1140404a43841148941003245a0212491812488300e60948090d5108e4c826d482093a08030920a984c0c2480051208451101293d04200030c062127a104791020400b0d81406c0820e1140404a43841148941003245a0212491812488300e60948090d5108e4c826d482093a08030920a984c0c2480051208451101293d04200030cd8140680862988400c424f4208f2204290061f408162a060014492e208400b0d81401800cb6041148030f4208f350019b8000dc206ec0085d4140e6083021266c10531040014440180c004140010500041400106),
  (0x68c9624c570c93132828283808080808080ff, 0x3c823220c2900610650d034067d0204080c80204c2025203109000e30400b0c9504ec0a0360410040640102610129360501b0208a621003109000e31480302ac12810190100e1800580038c7220432501b8ec00028a163a103910411614503422014188100e0080700102641d41690060558251998181cc0ad00244fc012ec109370841d808079040340600288a2c28b48030034220064300a0c40680c005110101900409948050002893360842ea0b4c410491840c08480061801122004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26775000 in
private theorem ok15 : ∀ p ∈ b15.map Prod.fst, Impossible p :=
  of_valid b15 (by decide +kernel)

private def b16 : List (Nat × Nat) := [
  (0x68c9624c670c51962828283808080808080ff, 0x20252145030c01445140c00289520142c81058f041010a201018af0823f4081b6040080248401241008cf7000eb81059b04207304b600801cc08014440180c004140010500041400106),
  (0x68c9624c670c53132828283808080808080ff, 0x4062011a401018804098cd821f4208db00412461007b00039812480300061801122004140010500041400106),
  (0x68c9624c670c92932828283808080808080ff, 0x8cc200643003604c8830a4018010190080c8022480112113e0840f04932508e4410688822d00245dc0126e10aca824666123070818286180288ab80a15d050051100144be810220092100490402319b04233303a6208248c200061801122004140010500041400106),
  (0x68c9624c670d11932828283808080808080ff, 0x807000289147412d0024cc80839a80a52c20060c40190c00d810121800360404848010a2008509666023370119a828ccc0f99001cc040491843320800061801122004140010500041400106),
  (0x68c96254370c52962828283808080808080ff, 0x30504),
  (0x68c96254370d12932828283808080808080ff, 0x6a08),
  (0x68c96254570c51962828283808080808080ff, 0x168410),
  (0x68c96254570c53132828283808080808080ff, 0x168410),
  (0x68c96254570c92932828283808080808080ff, 0x92208),
  (0x68c96254570d11932828283808080808080ff, 0x94a08),
  (0x68c96254670c52932828283808080808080ff, 0x7302),
  (0x68c96264370c51962828283808080808080ff, 0x20305a008803091006c2224a09688107440801cc08014440180c004140010500041400106),
  (0x68c96264370c53132828283808080808080ff, 0x101880469004062010267a2003d0101e801003d8001cc080061801122004140010500041400106),
  (0x68c96264370c92932828283808080808080ff, 0x45633e00a003d8001e410c10300190c4245200288a98840007181004c00144a90061a0088555040354110914800a22a225003541040918007181004c00144a90061a0088080c204060bd1001e8080f40085310400061801122004140010500041400106),
  (0x68c96264370d11932828283808080808080ff, 0xec800),
  (0x68c96264570c91932828283808080808080ff, 0x7104),
  (0x68c96264670c51932828283808080808080ff, 0x7102),
  (0x68c9628c370c530e2828283808080808080ff, 0x4062c002c1002c040145000d0c002c1002c10019010184080c160c122900a004062010267f0007e8103ec800764105b008000a240140c004140010500041400106),
  (0x68c9628c370c928e2828283808080808080ff, 0x16d401d7020e3c105d90426cc21e6c00735002f88014c420a620828a82000a240140c004140010500041400106),
  (0x68c9628c370c930d2828283808080808080ff, 0xc5809f2404b260300682403406002c900144593208a6210031091d90438b411a5a08a4e8242ce0ab1303f4c000d8c13d20214c410491060c04880061801212004140010500041400106),
  (0x68c9628c370d118e2828283808080808080ff, 0x1db003ae041c78208c9c0f99001cc0406641029282000a240140c004140010500041400106),
  (0x68c9628c570c918e2828283808080808080ff, 0x25e803ae041c7820bb2084d9843cd800e6a005b9002988414c410185040c280800a240140c004140010500041400106),
  (0x68c9628c670c918d2828283808080808080ff, 0x2a881948030300190184900c2449220c002897a40416d400b63001b1825310400061801212004140010500041400106),
  (0x68c96294370c928d2828283808080808080ff, 0x16c400),
  (0x68c96294370d118d2828283808080808080ff, 0x1db003ae041c78208c9c1799001cc040664105a10400061801212004140010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok16 : ∀ p ∈ b16.map Prod.fst, Impossible p :=
  of_valid b16 (by decide +kernel)

private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++ b8.map Prod.fst ++ b9.map Prod.fst ++ b10.map Prod.fst ++ b11.map Prod.fst ++ b12.map Prod.fst ++ b13.map Prod.fst ++ b14.map Prod.fst ++ b15.map Prod.fst ++ b16.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
  rcases hp with hp | h16
  swap; exact ok16 p h16
  rcases hp with hp | h15
  swap; exact ok15 p h15
  rcases hp with hp | h14
  swap; exact ok14 p h14
  rcases hp with hp | h13
  swap; exact ok13 p h13
  rcases hp with hp | h12
  swap; exact ok12 p h12
  rcases hp with hp | h11
  swap; exact ok11 p h11
  rcases hp with hp | h10
  swap; exact ok10 p h10
  rcases hp with hp | h9
  swap; exact ok9 p h9
  rcases hp with hp | h8
  swap; exact ok8 p h8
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
    if !(!(pA.elem 97) && !(pA.elem 98 && pA.elem 100) && !(pA.elem 104 && pA.elem 112) && !((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) then true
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
    if !(!(pA.elem 97) && !(pA.elem 98 && pA.elem 100) && !(pA.elem 104 && pA.elem 112) && !((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) then true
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
private theorem checkK_2_0 : checkKMod 2 4 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_1 : checkKMod 2 4 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_2 : checkKMod 2 4 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_3 : checkKMod 2 4 3 = true := by decide +kernel

private theorem checkK_2 : checkK 2 = true := by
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
      have hk : checkKMod 2 4 r = true := by
        interval_cases r
        · exact checkK_2_0
        · exact checkK_2_1
        · exact checkK_2_2
        · exact checkK_2_3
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && !(pA.elem 98 && pA.elem 100) && !(pA.elem 104 && pA.elem 112) && !((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) = true)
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
    (hfilt : (!((filterPool poolA A).elem 97) && !((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) && !((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112) && !(((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112))) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA2 h0out hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h100 : ofMask 100 = ({2,5,6} : Finset (Fin 7)) := by decide +kernel
  have h104 : ofMask 104 = ({3,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => h0out (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hf12 : ((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [Bool.and_eq_true] at h
      exact hbr.1 ⟨h98 ▸ (elem_filterPool_A 98 (by decide)).mp h.1, h100 ▸ (elem_filterPool_A 100 (by decide)).mp h.2⟩
  have hf34 : ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [Bool.and_eq_true] at h
      exact hbr.2.1 ⟨h104 ▸ (elem_filterPool_A 104 (by decide)).mp h.1, h112 ▸ (elem_filterPool_A 112 (by decide)).mp h.2⟩
  have hf1324 : (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hbr.2.2 (Or.inl ⟨h98 ▸ (elem_filterPool_A 98 (by decide)).mp ha, h104 ▸ (elem_filterPool_A 104 (by decide)).mp hb⟩)
      · exact hbr.2.2 (Or.inr ⟨h100 ▸ (elem_filterPool_A 100 (by decide)).mp ha, h112 ▸ (elem_filterPool_A 112 (by decide)).mp hb⟩)
  have hfilt : (!((filterPool poolA A).elem 97) && !((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) && !((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112) && !(((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112))) = true := by
    rw [hf0, hf12, hf34, hf1324]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 :=
  R38Unit21Proof.solve_all
