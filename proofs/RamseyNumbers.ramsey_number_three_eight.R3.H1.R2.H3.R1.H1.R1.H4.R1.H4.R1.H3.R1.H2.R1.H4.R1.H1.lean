import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H3.R1.H1.lean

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

-- 6-coordinate exact degree-vector subset enumerator on {0,1,2,3,4,5} with O(1) suffix-supply pruning
private lemma countBit_le_of_sublist {xs ys : List Nat} (h : xs.Sublist ys) (b : Nat) :
    countBit xs b ≤ countBit ys b := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons a _ ih => rw [countBit_cons]; omega
  | cons_cons a _ ih => rw [countBit_cons, countBit_cons]; omega

private def genSubsets6Aux : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → List (List Nat)
  | _, _, _, _, _, _, _, _, 0, d0, d1, d2, d3, d4, d5 =>
    if d0 == 0 && d1 == 0 && d2 == 0 && d3 == 0 && d4 == 0 && d5 == 0 then [[]] else []
  | [], _, _, _, _, _, _, _, _ + 1, _, _, _, _, _, _ => []
  | m :: ms, remLen, a0, a1, a2, a3, a4, a5, k' + 1, d0, d1, d2, d3, d4, d5 =>
    if remLen < k' + 1 || a0 < d0 || a1 < d1 || a2 < d2 || a3 < d3 || a4 < d4 || a5 < d5 then []
    else
      let b0 := if m.testBit 0 then 1 else 0
      let b1 := if m.testBit 1 then 1 else 0
      let b2 := if m.testBit 2 then 1 else 0
      let b3 := if m.testBit 3 then 1 else 0
      let b4 := if m.testBit 4 then 1 else 0
      let b5 := if m.testBit 5 then 1 else 0
      let nlen := remLen - 1
      let na0 := a0 - b0
      let na1 := a1 - b1
      let na2 := a2 - b2
      let na3 := a3 - b3
      let na4 := a4 - b4
      let na5 := a5 - b5
      let without := genSubsets6Aux ms nlen na0 na1 na2 na3 na4 na5 (k' + 1) d0 d1 d2 d3 d4 d5
      if b0 ≤ d0 && b1 ≤ d1 && b2 ≤ d2 && b3 ≤ d3 && b4 ≤ d4 && b5 ≤ d5 then
        (genSubsets6Aux ms nlen na0 na1 na2 na3 na4 na5 k' (d0 - b0) (d1 - b1) (d2 - b2) (d3 - b3) (d4 - b4) (d5 - b5)).map (m :: ·) ++ without
      else without

private lemma mem_genSubsets6Aux {pool picked : List Nat}
    {remLen a0 a1 a2 a3 a4 a5 k d0 d1 d2 d3 d4 d5 : Nat}
    (hsub : picked.Sublist pool)
    (hpl : pool.length = remLen)
    (ha0 : countBit pool 0 = a0) (ha1 : countBit pool 1 = a1)
    (ha2 : countBit pool 2 = a2) (ha3 : countBit pool 3 = a3)
    (ha4 : countBit pool 4 = a4) (ha5 : countBit pool 5 = a5)
    (hlen : picked.length = k)
    (h0 : countBit picked 0 = d0) (h1 : countBit picked 1 = d1)
    (h2 : countBit picked 2 = d2) (h3 : countBit picked 3 = d3)
    (h4 : countBit picked 4 = d4) (h5 : countBit picked 5 = d5) :
    picked ∈ genSubsets6Aux pool remLen a0 a1 a2 a3 a4 a5 k d0 d1 d2 d3 d4 d5 := by
  induction hsub generalizing remLen a0 a1 a2 a3 a4 a5 k d0 d1 d2 d3 d4 d5 with
  | slnil =>
    simp only [List.length_nil] at hlen
    simp only [countBit_nil] at h0 h1 h2 h3 h4 h5
    subst hlen; subst h0; subst h1; subst h2; subst h3; subst h4; subst h5
    simp [genSubsets6Aux]
  | cons x h ih =>
    cases k with
    | zero =>
      have hnil := List.length_eq_zero_iff.mp hlen
      subst hnil
      simp only [countBit_nil] at h0 h1 h2 h3 h4 h5
      subst h0; subst h1; subst h2; subst h3; subst h4; subst h5
      simp [genSubsets6Aux]
    | succ k' =>
      have hle_len : k' + 1 ≤ remLen := by
        have := h.length_le; simp only [List.length_cons] at hpl; omega
      have hle0 : d0 ≤ a0 := by have := countBit_le_of_sublist h 0; rw [countBit_cons] at ha0; omega
      have hle1 : d1 ≤ a1 := by have := countBit_le_of_sublist h 1; rw [countBit_cons] at ha1; omega
      have hle2 : d2 ≤ a2 := by have := countBit_le_of_sublist h 2; rw [countBit_cons] at ha2; omega
      have hle3 : d3 ≤ a3 := by have := countBit_le_of_sublist h 3; rw [countBit_cons] at ha3; omega
      have hle4 : d4 ≤ a4 := by have := countBit_le_of_sublist h 4; rw [countBit_cons] at ha4; omega
      have hle5 : d5 ≤ a5 := by have := countBit_le_of_sublist h 5; rw [countBit_cons] at ha5; omega
      have hguard : (remLen < k' + 1 || a0 < d0 || a1 < d1 || a2 < d2 || a3 < d3 || a4 < d4 || a5 < d5) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [List.length_cons] at hpl
      rw [countBit_cons] at ha0 ha1 ha2 ha3 ha4 ha5
      unfold genSubsets6Aux
      simp only [hguard, Bool.false_eq_true, ite_false]
      by_cases hcond : ((if x.testBit 0 then 1 else 0) ≤ d0 &&
                        (if x.testBit 1 then 1 else 0) ≤ d1 &&
                        (if x.testBit 2 then 1 else 0) ≤ d2 &&
                        (if x.testBit 3 then 1 else 0) ≤ d3 &&
                        (if x.testBit 4 then 1 else 0) ≤ d4 &&
                        (if x.testBit 5 then 1 else 0) ≤ d5) = true
      · simp only [hcond, ite_true]
        apply List.mem_append_right
        apply ih <;> first | assumption | omega
      · simp only [hcond]
        apply ih <;> first | assumption | omega
  | cons_cons x h ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hle_len : k' + 1 ≤ remLen := by
        have := h.length_le; simp only [List.length_cons] at hlen hpl; omega
      have hle0 : d0 ≤ a0 := by have := countBit_le_of_sublist h 0; rw [countBit_cons] at ha0 h0; omega
      have hle1 : d1 ≤ a1 := by have := countBit_le_of_sublist h 1; rw [countBit_cons] at ha1 h1; omega
      have hle2 : d2 ≤ a2 := by have := countBit_le_of_sublist h 2; rw [countBit_cons] at ha2 h2; omega
      have hle3 : d3 ≤ a3 := by have := countBit_le_of_sublist h 3; rw [countBit_cons] at ha3 h3; omega
      have hle4 : d4 ≤ a4 := by have := countBit_le_of_sublist h 4; rw [countBit_cons] at ha4 h4; omega
      have hle5 : d5 ≤ a5 := by have := countBit_le_of_sublist h 5; rw [countBit_cons] at ha5 h5; omega
      have hguard : (remLen < k' + 1 || a0 < d0 || a1 < d1 || a2 < d2 || a3 < d3 || a4 < d4 || a5 < d5) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.length_cons] at hpl
      rw [countBit_cons] at ha0 ha1 ha2 ha3 ha4 ha5 h0 h1 h2 h3 h4 h5
      have htake : ((if x.testBit 0 then 1 else 0) ≤ d0 &&
                    (if x.testBit 1 then 1 else 0) ≤ d1 &&
                    (if x.testBit 2 then 1 else 0) ≤ d2 &&
                    (if x.testBit 3 then 1 else 0) ≤ d3 &&
                    (if x.testBit 4 then 1 else 0) ≤ d4 &&
                    (if x.testBit 5 then 1 else 0) ≤ d5) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      unfold genSubsets6Aux
      simp only [hguard, Bool.false_eq_true, ite_false, htake, ite_true]
      apply List.mem_append_left
      refine List.mem_map.mpr ⟨_, ih (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hlen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩

private def genSubsets6 (pool : List Nat) (k d0 d1 d2 d3 d4 d5 : Nat) : List (List Nat) :=
  genSubsets6Aux pool pool.length (countBit pool 0) (countBit pool 1) (countBit pool 2) (countBit pool 3) (countBit pool 4) (countBit pool 5) k d0 d1 d2 d3 d4 d5

private lemma mem_genSubsets6 {pool picked : List Nat} {k d0 d1 d2 d3 d4 d5 : Nat}
    (hsub : picked.Sublist pool) (hlen : picked.length = k)
    (h0 : countBit picked 0 = d0) (h1 : countBit picked 1 = d1)
    (h2 : countBit picked 2 = d2) (h3 : countBit picked 3 = d3)
    (h4 : countBit picked 4 = d4) (h5 : countBit picked 5 = d5) :
    picked ∈ genSubsets6 pool k d0 d1 d2 d3 d4 d5 :=
  mem_genSubsets6Aux hsub rfl rfl rfl rfl rfl rfl rfl hlen h0 h1 h2 h3 h4 h5

private def pMasks : List Nat := [3, 5, 10, 48]
private def base12 : List Nat := [127, 1, 2, 4, 8, 16, 32, 64] ++ pMasks
private def pool6 : List Nat := [67, 69, 73, 81, 97, 70, 74, 82, 98, 76, 84, 100, 88, 104, 112]
private def poolN : List Nat := [19, 35, 13, 21, 37, 25, 41, 49, 14, 22, 38, 26, 42, 50, 28, 44, 52, 56]

private def symFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 5, 4, 6]
  | 2 => ![1, 0, 3, 2, 4, 5, 6]
  | 3 => ![1, 0, 3, 2, 5, 4, 6]
  | _ => id

private def symInvFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 5, 4, 6]
  | 2 => ![1, 0, 3, 2, 4, 5, 6]
  | 3 => ![1, 0, 3, 2, 5, 4, 6]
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
  | 1, m => ((m &&& 32) >>> 1) ||| (m &&& 79) ||| ((m &&& 16) <<< 1)
  | 2, m => ((m &&& 10) >>> 1) ||| (m &&& 112) ||| ((m &&& 5) <<< 1)
  | 3, m => ((m &&& 42) >>> 1) ||| (m &&& 64) ||| ((m &&& 21) <<< 1)
  | _, m => m

private lemma permMaskBit_eq (k : Nat) (hk : k < 4) (m : Nat) (hm : m < 128) :
    permMaskBit k m = permMaskFast (symFun k) m := by
  have h : ∀ j : Fin 4, ∀ x : Fin 128, permMaskBit j.val x.val = permMaskFast (symFun j.val) x.val := by
    decide +kernel
  exact h ⟨k, hk⟩ ⟨m, hm⟩

private def permMasks (k : Nat) (ts : List Nat) : List Nat :=
  sortNat (ts.map (permMaskBit k))

private def base12Val : Nat := 0x6028283808080808080ff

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
  (0x51992634370d192c6028283808080808080ff, 0xd840),
  (0x51992a2c370d192c6028283808080808080ff, 0xd840),
  (0x51992a34370d18ac6028283808080808080ff, 0xd840),
  (0x52a3322c370d162a6028283808080808080ff, 0xe840),
  (0x52a33234370d16296028283808080808080ff, 0xe840),
  (0x61a33234370c961c6028283808080808080ff, 0x12110090480b810004300010500041400106),
  (0x61a33234370d151c6028283808080808080ff, 0xd820),
  (0x61a33254368c961c6028283808080808080ff, 0x30504),
  (0x61a33254370d131c6028283808080808080ff, 0xd820),
  (0x61a5322c370c961c6028283808080808080ff, 0x30302),
  (0x61a5322c370d151c6028283808080808080ff, 0xd820),
  (0x61a5322c370d161a6028283808080808080ff, 0xe840),
  (0x61a53234370c561c6028283808080808080ff, 0x209241018270844384030e052070504201490c043017010400980824904060840119949000028938502328204303041818102e100170400b810004300010500041400106),
  (0x61a53234370d149c6028283808080808080ff, 0xd820),
  (0x61a53234370d16196028283808080808080ff, 0xe840),
  (0x61a54664368b151c6028283808080808080ff, 0x874a0b2648524a1b5090250a4401f0401b0200030c1004c0048c900148240d0880a1202312834243050ce844028503220189408c0102464f810460e043061250846205230c2521100c4a0421440508c242407c1006c08000c3040131408823091109032100149c092003e08036040401301028ca8481000c30c2424a14888806250210840919000c2880a100144a810840244400919200290006182009820051001448048891014268050340481a0300d0104680810361001b0400d808004300010500041400106),
  (0x61a54664370b131c6028283808080808080ff, 0x14211801232014162002938124124212880620260a0084a420098132442002900c81800512f9040c003080061910142a0460502109c2251360c000186440508a0245000c26805001094a2460948052e848001e0301b01000512a04210081315e8011230207e0003d041a0300d0104680810361001b0400d810004300010500041400106),
  (0x61a54664370d160e6028283808080808080ff, 0xe840),
  (0x70931a2c370c961c6028283808080808080ff, 0x30302),
  (0x70931a2c370d151c6028283808080808080ff, 0xd820),
  (0x70951a2c370c561c6028283808080808080ff, 0x30302),
  (0x70951a2c370d149c6028283808080808080ff, 0xd820),
  (0x70991a2c370c551c6028283808080808080ff, 0x30302),
  (0x70991a2c370c949c6028283808080808080ff, 0x30302),
  (0x70991a2c370d149a6028283808080808080ff, 0x30302),
  (0x7099262c368c951c6028283808080808080ff, 0x30302),
  (0x7099262c370c931c6028283808080808080ff, 0x30302),
  (0x7099262c370d131a6028283808080808080ff, 0x30302),
  (0x7099262c370d190e6028283808080808080ff, 0x30302),
  (0x70992634364c561c6028283808080808080ff, 0x140818c0212282821414086060830302004300010500041400106),
  (0x70992634368c551c6028283808080808080ff, 0x140818c0212282821414086060830302004300010500041400106),
  (0x70992634368c949c6028283808080808080ff, 0x140818c0212282821414086060830302004300010500041400106),
  (0x70992634370d119c6028283808080808080ff, 0xd820),
  (0x70992634370d129a6028283808080808080ff, 0x140818c0212282821414086060830302004300010500041400106),
  (0x70992634370d13196028283808080808080ff, 0x140818c0212282821414086060830302004300010500041400106),
  (0x70992634370d188e6028283808080808080ff, 0x31504),
  (0x70992634564c551c6028283808080808080ff, 0x242101208811048024502a1918040e3e4102e36012838178d007e2403008c0f8840c3e1061f042e34117818000144940818d0280681043408086061030302004300010500041400106),
  (0x70992634568c551a6028283808080808080ff, 0xd0090281090c083356008ab404f5800941c0b70413e340187c20c3e085c6822635057818000144940818d0280681043408086061030302004300010500041400106),
  (0x70992634568c949a6028283808080808080ff, 0xfa0008828024120050921f042f030003a8200144940818d0280681043408086061030302004300010500041400106),
  (0x70992634570c531a6028283808080808080ff, 0x51c0601210b9206348052d1c0228f011470180492406029026090110a00484200a120081321f0830f8217818000144940818d0280681043408086061030302004300010500041400106),
  (0x70992634570c919c6028283808080808080ff, 0x3482022140110a004844010a200850be2403f10817818000144940818d0280681043408086061030302004300010500041400106),
  (0x70992634570c929a6028283808080808080ff, 0xd820),
  (0x70992634570c93196028283808080808080ff, 0x110a004824044280220c009048010327818000144940818d0280681043408086061030302004300010500041400106),
  (0x70992634570c988e6028283808080808080ff, 0xb1208),
  (0x70992634570d119a6028283808080808080ff, 0x1e820270400905003d04044180120a0042880143000a1243e1061f042635057818000144940818d0280681043408086061030302004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x70992a2c364c561c6028283808080808080ff, 0x30302),
  (0x70992a2c368c551c6028283808080808080ff, 0x30302),
  (0x70992a2c368c949c6028283808080808080ff, 0x30302),
  (0x70992a2c370d119c6028283808080808080ff, 0xd820),
  (0x70992a2c370d129a6028283808080808080ff, 0x30302),
  (0x70992a2c370d13196028283808080808080ff, 0x30302),
  (0x70992a2c370d188e6028283808080808080ff, 0x30302),
  (0x70992a34564c549c6028283808080808080ff, 0x242101208811088088440241100814be6003008c0f8840c3e1061f042e0480702083810106061030302004300010500041400106),
  (0x70992a34568c549a6028283808080808080ff, 0x1109008828012a100814800a24014240241143e1061f042e0480702083810106061030302004300010500041400106),
  (0x70992a34568c94996028283808080808080ff, 0xc0610401183020c69809ac1820c08181028261a09f6c0061f0830f82149981e6c80136404e0480702083810106061030302004300010500041400106),
  (0x70992a34570c519c6028283808080808080ff, 0x2408492012490212180c20c083160c10d018230206040a09201243020c08141080233e2102e0480702083810106061030302004300010500041400106),
  (0x70992a34570c529a6028283808080808080ff, 0x180c20c08312012406a200352001a8200d404102824004c0c0610401183020c480490188880d48006a080814101208800a2409c4004e02027042011403018418106240249001300c032046220071100c44406a4003504040a0a0114008830024110050c002848e0480702083810106061030302004300010500041400106),
  (0x70992a34570c53196028283808080808080ff, 0xd820),
  (0x70992a34570c92996028283808080808080ff, 0x22140090480885004418012090044840103287c20c3e08526606e0480702083810106061030302004300010500041400106),
  (0x70992a34570c988d6028283808080808080ff, 0x91208),
  (0x70992a34570d11996028283808080808080ff, 0x201181008a002424402302011400885002424008510020640214229981ac1821a03046040c0814124024860418102821004643e1061f042e0480702083810106061030302004300010500041400106),
  (0x70a31a2c370b151c6028283808080808080ff, 0x30302),
  (0x70a32634368b151c6028283808080808080ff, 0x2d090050b3010456740103e08036040ce8232f80038380141410a0a0430304181810361001b0400d808004300010500041400106),
  (0x70a32634370b131c6028283808080808080ff, 0x2071008a020049040608801242008c3838003f0001e8200f40828282019030a0a0430304181810361001b0400d810004300010500041400106),
  (0x70a32634370d160e6028283808080808080ff, 0xe840),
  (0x70a32a2c368b151c6028283808080808080ff, 0x30302),
  (0x70a32a2c370b131c6028283808080808080ff, 0x30302),
  (0x70a32a2c370d160e6028283808080808080ff, 0xe840),
  (0x70a32a34368b149c6028283808080808080ff, 0x50504),
  (0x70a32a34370b129c6028283808080808080ff, 0x50504),
  (0x70a32a34370d160d6028283808080808080ff, 0xe840),
  (0x70a32a4c368b131c6028283808080808080ff, 0x50504),
  (0x70a3322c364b151c6028283808080808080ff, 0x30302),
  (0x70a3322c368b151a6028283808080808080ff, 0x30302),
  (0x70a3322c370a931c6028283808080808080ff, 0x30302),
  (0x70a3322c370b131a6028283808080808080ff, 0x30302),
  (0x70a3322c370b15166028283808080808080ff, 0x30302),
  (0x70a3322c370c960e6028283808080808080ff, 0x30302),
  (0x70a3322c370d150e6028283808080808080ff, 0x30302),
  (0x70a33234362b151c6028283808080808080ff, 0x188820),
  (0x70a33234364b149c6028283808080808080ff, 0x3d0802211007424088440102963e0061f0838b82123b088188486060830302004300010500041400106),
  (0x70a33234368a949c6028283808080808080ff, 0xc14090220a008888010380102960208ada0118f801f4810ea6085d64030f84174904f2e003964018b820181820c0c080ca2006504004300010500041400106),
  (0x70a33234368b149a6028283808080808080ff, 0xc08181049200a1220028880524302882004c0406084011860488400510050c080130101821004602212011051db001f4810ea6086de0038f801a7c00c02303e21030f841c5c108188486060830302004300010500041400106),
  (0x70a33234368b15196028283808080808080ff, 0x40230201140800a2044140c043020305e800da60440c04308013070680b9202fc0a05d841205a1233202245408e0a080051230206100a48203042008cb70204ba102de0034f80187c209990406060830302004300010500041400106),
  (0x70a33234370a531c6028283808080808080ff, 0x81c010148080a40204c66a08f340419a4218f801a7a00c3e1049e823cd800c64206320806060830302004300010500041400106),
  (0x70a33234370a929c6028283808080808080ff, 0x582c059091812400984808850062180310923c0863010c04c1401111004484800a2080c15d8014805240c844022220089090014410182100465bc006ce01267209c7c00f8c805e6402f2301804507c82061f082e3209e5c0062e0806060830302004300010500041400106),
  (0x70a33234370b119c6028283808080808080ff, 0x1a1909010a24960300cc252290c1808630486124e067061038282181030a0c2532505d91805340230520912904c9081096c269818050312c1482648211b0126b2b0030248100a481b011008c0072688048c880524098280149201113201180800a2010a2008508602181018220149080230cac126040c002895360029a02030304181810361001b0400d810004300010500041400106),
  (0x70a33234370b129a6028283808080808080ff, 0x1f3001f9040fc42046060830302004300010500041400106),
  (0x70a33234370b13196028283808080808080ff, 0x189820),
  (0x70a33234370b14966028283808080808080ff, 0xb1300)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x70a33234370b15156028283808080808080ff, 0x91302),
  (0x70a33234370c560e6028283808080808080ff, 0x184820),
  (0x70a33234370c960d6028283808080808080ff, 0x6060801212004300010500041400106),
  (0x70a33234370d148e6028283808080808080ff, 0x31504),
  (0x70a33234370d150d6028283808080808080ff, 0x6060801212004300010500041400106),
  (0x70a33234562b151a6028283808080808080ff, 0x188820),
  (0x70a33234564a949c6028283808080808080ff, 0xc09086040c28049140860603081028210046402303e21030f8410441262e087a6400d1208181840c0c080ca2006504004300010500041400106),
  (0x70a33234564b149a6028283808080808080ff, 0x181210c0818500922b1080c0610205042008c69501181210603081028210046402302011418f80187c20822090028498b8202b10402d4106061030302004300010500041400106),
  (0x70a33234564b15196028283808080808080ff, 0x41e04e500596e400b70204ba1001d0900b5020241c00f048148480882400819010160048890f8413320819901000a246040c6890102d4106061030302004300010500041400106),
  (0x70a33234568a949a6028283808080808080ff, 0x40a40444400a1262e085f0413da200181840c0c080ca2006504004300010500041400106),
  (0x70a33234570a531a6028283808080808080ff, 0x3c0c0642102609008a8804542044180050c0080a404052010267340459a8238f801a7c00d3d0061f0824f411c64206320806061030302004300010500041400106),
  (0x70a33234570a919c6028283808080808080ff, 0x6504),
  (0x70a33234570a929a6028283808080808080ff, 0xd410),
  (0x70a33234570a93196028283808080808080ff, 0x189820),
  (0x70a33234570a94966028283808080808080ff, 0xb1300),
  (0x70a33234570b119a6028283808080808080ff, 0x80b154449c041100f412990814c0c032224150920e0b007060805a8224088819091008c040051140248603080c82802226402301001440883000a18005090205045009218106040a08401186040c0028908f03701045654083b104512122980a0644480089902d440c08180c84804c1202214000a2404058010a1005090042898f80187c20e2e0806061030302004300010500041400106),
  (0x70a33234570b15136028283808080808080ff, 0x91302),
  (0x70a33234570c550e6028283808080808080ff, 0x184820),
  (0x70a33234570c948e6028283808080808080ff, 0x71208),
  (0x70a33234570c950d6028283808080808080ff, 0xe840),
  (0x70a3324c364b131c6028283808080808080ff, 0xa3a0451d02301084c1228709010c04480b05005818044a1019140046880030c02d090081300285808824c041111d8241f8000f84007a040c14100c81830502004300010500041400106),
  (0x70a3324c368a931c6028283808080808080ff, 0x4450022220050b1c2404703020018618084aac80b16505a5a045240a21d0860a02cd4c0102290992853a58032b2823848218245180842a4814384808088880142cc04110220a0d80a60d82448091000c30c042404c24a1a0601d093010440884800a16011140040994f80007c200c14100c81830502004300010500041400106),
  (0x70a3324c368b131a6028283808080808080ff, 0x5093010454f00858a8003e0201e810b110207c200c14100c81830502004300010500041400106),
  (0x70a3324c368b15166028283808080808080ff, 0x15540948091000c30c042402444a9a02c4d4169a8100f820a3a045301230104408848a9a02e02088c04249130450019009110020594f8004898103e10060a0830502004300010500041400106),
  (0x70a3324c368c960e6028283808080808080ff, 0x60a040140c004300010500041400106),
  (0x70a3324c370b13166028283808080808080ff, 0x205980822a7a00244c081f8000f84007a040c14100c81830502004300010500041400106),
  (0x70a3324c370d130e6028283808080808080ff, 0x60a040140c004300010500041400106),
  (0x70a3324c564a931c6028283808080808080ff, 0xf1200),
  (0x70a3324c564b131a6028283808080808080ff, 0x565004252044910260c00061840098100490f110c13060902221a12154c0368f0114302c96421f4023440b0408942001860109497060747808a18164b210c080b02c453504290081335b0038b82107c104ba107530402058402129000c30080b00204c07c040d030920444205840241c0260c00c890800a2102c108024880918342422004c0101600061804252010267c420601141008c08f420869516011803424204c180081300c8a14340cc041101912000a244048c00289100260401240030c181090360a080918700900322810026040125080c4481114023006848557009ab10483e0830104409830010260050c0028480d828202461c02400c8a0400981004942031120445008c01a12155c026ac4120f820c04110260c0110880204c00a180220901f8000f84007a021c0a00e041070202004300010500041400106),
  (0x70a3324c564b15166028283808080808080ff, 0x400510260a214908064182024654423440b0420584400510260a214908064182024600144860424700901810954423400a244048c100495548240205980822380480c0848048895108dc041124088800a244048c4005174428468485f1081804504023001d0900b40cc04112800c8150a00a42404412010160048a00102c04422244c081f8000f84007a021c0a00e041070202004300010500041400106),
  (0x70a3324c568a931a6028283808080808080ff, 0x11140088880444400a180050908ea0b4f80007c201c0a00e041070202004300010500041400106),
  (0x70a3324c568c950e6028283808080808080ff, 0x821182058230b08144830604244108c100491c4c006260470280381041c080800a240140c004300010500041400106),
  (0x70a3324c570a93166028283808080808080ff, 0x2a20880701808850022280081304d28a0b428064a1244c2151084a882200289602088188600143801c060190301106004444010260040b08ea0b4f800a7a00244c081f8000f84007a021c0a00e041070202004300010500041400106),
  (0x70a3324c570c930e6028283808080808080ff, 0x110a008830044180121100409804824389800c4c081e80870280381041c080800a240140c004300010500041400106),
  (0x70a3324c662a931c6028283808080808080ff, 0x188820),
  (0x70a3324c662b131a6028283808080808080ff, 0x188820),
  (0x70a3324c662b15166028283808080808080ff, 0x188820),
  (0x70a3324c664a531c6028283808080808080ff, 0x81c010148080a40204cc7c00e66085ea403008c0f8840c3e1071b043e5200004300010500041400106),
  (0x70a3324c664a929c6028283808080808080ff, 0xf3201),
  (0x70a3324c664b119c6028283808080808080ff, 0x2ea803752017a9009d5807e2102754113a904ac8c0f150818a820004300010500041400106),
  (0x70a3324c664b129a6028283808080808080ff, 0x2ee003f2081f88409d50456460666208004300010500041400106),
  (0x70a3324c664b13196028283808080808080ff, 0x40b042009210049040230ac018a150200289141031c2404a1012004300010500041400106),
  (0x70a3324c664b14966028283808080808080ff, 0x40e10401242009208046244c100061866210004300010500041400106),
  (0x70a3324c664b15156028283808080808080ff, 0x10049141210eac0276600bb200dd4805ea403f10813a904bc4c00ac8205640400289141031c240491302004300010500041400106),
  (0x70a3324c664c560e6028283808080808080ff, 0x184820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x70a3324c668a531a6028283808080808080ff, 0x20092080460220a0028600405202029008133da003d9021ccc10d7c0071f0034f801804607c42061f0838d821004300010500041400106),
  (0x70a3324c668a919c6028283808080808080ff, 0x6504),
  (0x70a3324c668a929a6028283808080808080ff, 0x57c007e4103f10813aa0882212004490da2091aa82ac8c0f150818a820004300010500041400106),
  (0x70a3324c668a93196028283808080808080ff, 0x159011c2404a1012004300010500041400106),
  (0x70a3324c668a94966028283808080808080ff, 0x30104408848044240220a3010440444400816174826ba011dd001ec900b648240ca2006504004300010500041400106),
  (0x70a3324c668b119a6028283808080808080ff, 0x401241008c04424574023010451e84100a187640879304277401d9880acd4046ea03f028159980c02303e21030f841c5c109d504466a0ab2303004300010500041400106),
  (0x70a3324c668b15136028283808080808080ff, 0x2212011051008c001222402300110500405810049080248201197e001bb2008cd414ac82091302004300010500041400106),
  (0x70a3324c668c550e6028283808080808080ff, 0x184820),
  (0x70a3324c668c948e6028283808080808080ff, 0x28a0480908862c1304424012110040a58e841c74109c4c00e24103130430a0914406002e080030c3010914403000a240140c004300010500041400106),
  (0x70a3324c668c950d6028283808080808080ff, 0x28740c0d8080884850e818221200904802450012223e4804b6412b35016c9049c4c00e28205120c18981005c0800a245040c309041840480061801212004300010500041400106),
  (0x70a3324c6709919c6028283808080808080ff, 0x5b4162901870700383085a504705208088500202600850bf2003f1201f8840ac8c0dc242000512282061808480c60806302004300010500041400106),
  (0x70a3324c6709929a6028283808080808080ff, 0x3d6003f2081f8840ac8c0c0c61006302004300010500041400106),
  (0x70a3324c670a53166028283808080808080ff, 0x10148040980234400186180860190840384401c060220c0080a40204c008166b2003190818c820004300010500041400106),
  (0x70a3324c670a92966028283808080808080ff, 0x2059808220028914103004485ea002af800d5c024ae4138f801e9900b4cc07930436e04197420accc0601141f208187c20e2e085a6412b2303004300010500041400106),
  (0x70a3324c670a93156028283808080808080ff, 0x159011c240491302004300010500041400106),
  (0x70a3324c670b11966028283808080808080ff, 0x20028a01180800a2044180085100205820092100490402331f0032e84159980c3e10717042b2303004300010500041400106),
  (0x70a3324c670b13136028283808080808080ff, 0x102c1080248401241008c50a81001448ac81091302004300010500041400106),
  (0x70a3324c670c530e6028283808080808080ff, 0x184820),
  (0x70a3324c670c928e6028283808080808080ff, 0x1fa001f50015a5047e4402b3301804507c82071d0838e821591819c4c00e24103130430a0914406002e080030c3010914403000a240140c004300010500041400106),
  (0x70a3324c670c930d6028283808080808080ff, 0x8850044180220c0090880204c024121c4c00e28205120c18981005c0800a245040c309041840480061801212004300010500041400106),
  (0x70a3324c670d118e6028283808080808080ff, 0x28ac0c110a004848515818221400909002144010a12ccc071d0838e821591819c4c00e24103130430a0914406002e080030c3010914403000a240140c004300010500041400106),
  (0x70a33254362b131c6028283808080808080ff, 0x30504),
  (0x70a33254364b129c6028283808080808080ff, 0x30504),
  (0x70a33254368a531c6028283808080808080ff, 0x30504),
  (0x70a33254368a929c6028283808080808080ff, 0x30504),
  (0x70a33254368b119c6028283808080808080ff, 0x30504),
  (0x70a33254368b129a6028283808080808080ff, 0x30504),
  (0x70a33254368b13196028283808080808080ff, 0x30504),
  (0x70a33254368b14966028283808080808080ff, 0x30504),
  (0x70a33254368b15156028283808080808080ff, 0x30504),
  (0x70a33254368c560e6028283808080808080ff, 0x30504),
  (0x70a33254368c960d6028283808080808080ff, 0x30504),
  (0x70a332543709929c6028283808080808080ff, 0x30504),
  (0x70a33254370b12966028283808080808080ff, 0x30504),
  (0x70a33254370b13156028283808080808080ff, 0x30504),
  (0x70a33254370d128e6028283808080808080ff, 0x30504),
  (0x70a33254370d130d6028283808080808080ff, 0x30504),
  (0x70a33254562a931c6028283808080808080ff, 0x188820),
  (0x70a33254562b131a6028283808080808080ff, 0x188820),
  (0x70a33254562b15166028283808080808080ff, 0x188820),
  (0x70a33254564a531c6028283808080808080ff, 0x177001),
  (0x70a33254564a929c6028283808080808080ff, 0x14024820504d12020018614084920444902220112400144804485f1021dc810b44808c01181028804e140050b3138430e843c94016021080448580822ab804833080198800cc10102421810328c09a00512962024b0110c2861080c4c04110230c009860204840442201111011049a9821f9800e3e00601181f108187c20e2e087a6400d1208004300010500041400106),
  (0x70a33254564b119c6028283808080808080ff, 0x20bc0c203180d40c021290340b30342592302a2c0864280815085808229f0028b94157420a3a50568908016140006180405859049981030a01240585000a16010160c2861360c1689105d82041b8404d609689011002600061805a1206a140270a0150840142c4005115582400a242ec41300461911415224a0cc4806a062a94100b0a00a8420202c008508042880dc0802c0c040a08205100dc101024203710040909008a080460458315204440a84202c280230c201180800a210242040a08024640030c0202c00144a5c80a2e50597022d5482301044058300442200851011049f5001f8840e2a10315040d1208004300010500041400106),
  (0x70a33254564b129a6028283808080808080ff, 0x56208),
  (0x70a33254564b13196028283808080808080ff, 0x26438381830688180230c002064801a4044a1000c300b42408824170a1a00690030a408942011a1000c30a043004838046180220900206406c285c88183b0225d080b13025088918103303060a1112076041810322d09208942f4802800c312242572085974206a4413520498084250a82005490030a4088240102603b1001bc4005a1204618040a0811048010320761040230201141f5001f9040881212ec10377001f8840999040cc808d1202004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x70a33254564b14966028283808080808080ff, 0x2ee003f2081081417c4204ac41091302004300010500041400106),
  (0x70a33254564b15156028283808080808080ff, 0x91202),
  (0x70a33254564c560e6028283808080808080ff, 0x61410),
  (0x70a33254568a531a6028283808080808080ff, 0x9f404c0830502182004c4202a01dc80067401085201fc029f00367401f2808b95045bc402675018045008121020511f408187c208220a0028498d82133a089788244ea0bdc200004300010500041400106),
  (0x70a33254568a919c6028283808080808080ff, 0x6504),
  (0x70a33254568a929a6028283808080808080ff, 0x4450022220111100286001424cd4006688001109002248c542062a081344109a202004300010500041400106),
  (0x70a33254568a93196028283808080808080ff, 0xcc808d1202004300010500041400106),
  (0x70a33254568a94966028283808080808080ff, 0xdb201f9040840a0be2102d9209ed100244c080ca2006504004300010500041400106),
  (0x70a33254568b119a6028283808080808080ff, 0x124e0650708400d23408c1346109a302c4510191142430600c8504005100144a5f00327c01f80c08050c04f8226350559181997040c01185021828109040630006188bb010642800144900145c90a1af0208cd41747200a3d0051c811c14123d083980a040d98991140e0a0836c41cc0606602801fc0188a20077204be0064f8020143013e08ac8c0ccb821c9821a642018023007a0803d0410248000c30409085e241e4850e602801dc8003d0410248000c30409093e0410f520fc42061d482a11a08045040230210190800a200a9159504392242d83092e184a68c08a04240c85010242000c30080b00665048111140848190a00405800a120044caca8212350450a8201113000a25c982169181d708229809180822010a200850a01181008a008141040a23b20431e049ae10453012301044088480441463e0061f0838b821004300010500041400106),
  (0x70a33254568b15136028283808080808080ff, 0x91302),
  (0x70a33254568c550e6028283808080808080ff, 0x61410),
  (0x70a33254568c948e6028283808080808080ff, 0x61410),
  (0x70a33254568c950d6028283808080808080ff, 0x51208),
  (0x70a332545709919c6028283808080808080ff, 0x22f04c023010014549820302063048481b8101028210242017033011040dc2006a14040a08409080142c010a160208800a2536105f4808ba50446ca08d1210f6800df4007e21036d40036a083448200c60806302004300010500041400106),
  (0x70a332545709929a6028283808080808080ff, 0x24162002882050440098400510014481388009c0404e0840228009059008a02004c00890800a24800a210248040a08409097400d302063a40c46aa0a7620894c100d1511204440614404418008908080980143000a127a4045d2823ed001b6a001b50400c61006302004300010500041400106),
  (0x70a33254570a53166028283808080808080ff, 0x6f401fa040840a0be21026e411b5a006321031904091302004300010500041400106),
  (0x70a33254570a92966028283808080808080ff, 0x4830920444800a2f4810dbc0071f00225d052804924ec029f003d32016998083308019809008c010248040a0be2102088500222800890a1f0838b82169904db5000da82091302004300010500041400106),
  (0x70a33254570a93156028283808080808080ff, 0x91202),
  (0x70a33254570b11966028283808080808080ff, 0xfc100102c02e06032120080b00dc0404612000c331f0020dc20489907a4087930426f40117e009558270018400512d9880accc07f0103080d007f004023004092010282f8840822140042850f841c5c10db5000da82091302004300010500041400106),
  (0x70a33254570b13136028283808080808080ff, 0x91302),
  (0x70a33254570c530e6028283808080808080ff, 0x61410),
  (0x70a33254570c928e6028283808080808080ff, 0x61410),
  (0x70a33254570c930d6028283808080808080ff, 0x51208),
  (0x70a33254570d118e6028283808080808080ff, 0x61410),
  (0x70a33254662a531c6028283808080808080ff, 0x188820),
  (0x70a33254662a929c6028283808080808080ff, 0x188820),
  (0x70a33254662b119c6028283808080808080ff, 0x188820),
  (0x70a33254662b129a6028283808080808080ff, 0x188820),
  (0x70a33254662b13196028283808080808080ff, 0x188820),
  (0x70a33254662b14966028283808080808080ff, 0x188820),
  (0x70a33254662b15156028283808080808080ff, 0x188820),
  (0x70a33254664a529c6028283808080808080ff, 0x18f801),
  (0x70a33254664b12996028283808080808080ff, 0xc409200144a7880947810e1c01000c3187404c381203c0902209020709008c0508c10c103201181008a00804653e006ac413c38020018630e80811048022420081963e0061f0838b821619819c1200e082070404004300010500041400106),
  (0x70a33254664b14956028283808080808080ff, 0x310288005129e2024f01128f021c380248982000c3187404c381203c090221128107188144489823040c80f02404058081c24023010014400512aac04d548259304744828a24246060a1172068b3030018630e80a3009980822031240221100244402052c7c00c3e10717042c3303489811c1200e082070404004300010500041400106),
  (0x70a33254664c560d6028283808080808080ff, 0x184820),
  (0x70a33254668a519c6028283808080808080ff, 0x81c402280201184029228384000c314d20408848c7420b648254c607cd800e6900636080e090070410282060c10300ca0806502004300010500041400106),
  (0x70a33254668a529a6028283808080808080ff, 0x805240030c00289200288801301008c80450005093b2043998216f100fc42071b04286b0304424008921b4412c6303e74007388019c4058a840c54101c1200e082070404004300010500041400106),
  (0x70a33254668a53196028283808080808080ff, 0x80a40a844054067360039a400cd202c2c101c1200e082070404004300010500041400106),
  (0x70a33254668a92996028283808080808080ff, 0x2e88000c30805244009808046402300088895e0418f420b6c8061f08283b0304424008921b4412c3303e5c0072c801964058a840c54101c1200e082070404004300010500041400106),
  (0x70a33254668a94956028283808080808080ff, 0x189820),
  (0x70a33254668b11996028283808080808080ff, 0x144850283814600b019060021420081949e0446ca0845613b2a08c9f004a0e11c982065901e0a11004289a380445d01a2cc0eb88100051297c00d708276420ab2505d1c0130484800618a39020202c0040c811050a330320149000c30801301008c002890c10331f0030f841c5c109c1200e082070404004300010500041400106),
  (0x70a33254668b14936028283808080808080ff, 0x1008c080450100a4820119ab801ae104e8e0080c4240030c51c8120028820119008c0012a26c4097330405e209d8882d388219c410a390250a82244431804654c048c04110189200c4300621204424000c30022440882851981900a48006184009808046001448608198b821489811c1200e082070404004300010500041400106),
  (0x70a33254668c548e6028283808080808080ff, 0x31404),
  (0x70a33254668c550d6028283808080808080ff, 0x184820),
  (0x70a33254668c948d6028283808080808080ff, 0x187024048440804640230000a24025448c016602088092440c04c0242200814a39040db2010442463a1071d042d9209659011c540062a0870480382081c10100061801212004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x70a332546709519c6028283808080808080ff, 0x6302),
  (0x70a33254670992996028283808080808080ff, 0x189820),
  (0x70a33254670a52966028283808080808080ff, 0x7ac007d2043d9021489907d0207d81038f801e9900fc4207170420224869904b18c0f9d0018c840c64101c1200e082070404004300010500041400106),
  (0x70a33254670a53156028283808080808080ff, 0x6081c010148024500204c37220dbc007d8022ec411c7c00db90061f0826e41162981f36003190818c820489811c1200e082070404004300010500041400106),
  (0x70a33254670a92956028283808080808080ff, 0x2248011210089080245001222e580132c80bb6003d320169904b0cc0f9700183820489811c1200e082070404004300010500041400106),
  (0x70a33254670b11956028283808080808080ff, 0x40230805243040c100c9001449276011f8012014924ec00403243040c04418001448110a01008c400510220c002444911a0804504023022f00b93804a6420530140110a002142010a263e0061f0838b821489811c1200e082070404004300010500041400106),
  (0x70a33254670b12936028283808080808080ff, 0x1008c2014904023080525008c08045028cc0ed88219390049d80100a49276004029249d80080649d01261008c48950244890024580030c2014902309201140011244005140230000a25ab003d481160208a2d0920c84801124004488044859b801100c94023020114004c2c0641401814804484800a2ccc1082214000a2401124044181b904466a0b008a0f9040db81065d082a3303d4c10100a48006184009808046001448608198b821489811c1200e082070404004300010500041400106),
  (0x70a33254670c528e6028283808080808080ff, 0x31404),
  (0x70a33254670c530d6028283808080808080ff, 0x184820),
  (0x70a33254670c928d6028283808080808080ff, 0x1211009048088500112463a1071d042d3209499819c540062a0870480382081c10100061801212004300010500041400106),
  (0x70a33254670d118d6028283808080808080ff, 0x1038408046104a08a2c1061412182062cd40566602973010242463a1071d042d5209499819c540062a0870480382081c10100061801212004300010500041400106),
  (0x70a33254962b13166028283808080808080ff, 0x188820),
  (0x70a332549649929c6028283808080808080ff, 0x83c0ce4e042210a513818f80c09b1415a4607d3800074a008121011048022420081c6a40972702113818884297c0605a46060e94016a829b5013a70000620c10242022090044840404cd4c10fcc0071f003008c0f8840c3e10717043d3200182880c14100c61006302004300010500041400106),
  (0x70a33254964b12966028283808080808080ff, 0xab408118a20ac4045070228141140848c01186041830206180230a04240030cd4c10d9c02460824040580018600890802059080c406e08402303c210a5620296a0251c82402059808221024214b04e01140462882b101181060801300030c281091802306082420484080490101600061802242008160221131f0030f841c5c1015882060a2030504004300010500041400106),
  (0x70a33254964b13156028283808080808080ff, 0x30206180230c08183018218209081210c0118304121024204024a1f082664103320234480860a2030504004300010500041400106),
  (0x70a332549689919c6028283808080808080ff, 0x6040c300461810306030430412102421802306082420484080497c4205a242050212182880c14100c60806302004300010500041400106),
  (0x70a332549689929a6028283808080808080ff, 0x1124008909005505028828141402280110500142403106140848c011820484011240089090055050288804500220a0028480620c28109180230801302048408049338824c083030182080492c4408c083030412f8840e2a10315040b1500182880c14100c61006302004300010500041400106),
  (0x70a33254968a53166028283808080808080ff, 0x80a40204ca1a060c104ac60198082248019010148040980102cfe000fd0204c6a0a9c303ee10037080860a203050405c2002e080170100b00c004300010500041400106),
  (0x70a33254968a92966028283808080808080ff, 0x40b3010454f00927904e3e0069f003cb20187c2082212004490cb209c542062a08060a2030504004300010500041400106),
  (0x70a33254968a93156028283808080808080ff, 0x189820),
  (0x70a33254968b11966028283808080808080ff, 0x2c430190a00884800186010160026500030c05886032140110900132800991000c30080b0a3505480190040b0162180c85000816004c88110900030c0202c008510042858f80187c20e2e08060a2030504004300010500041400106),
  (0x70a33254968b13136028283808080808080ff, 0x11220441405704e99081008c087c2095504ccc110b118028144140a0800618502123004608121002244088280ae09d32102011810f8412aa0999822162300502882004c000c30a04246008c10242040248cc8206640858a802c440860a2030504004300010500041400106),
  (0x70a33254968c530e6028283808080808080ff, 0x61410),
  (0x70a33254968c928e6028283808080808080ff, 0x61410),
  (0x70a33254968c930d6028283808080808080ff, 0xe840),
  (0x70a33254970992966028283808080808080ff, 0x26480404c01124018510080980102caf020f68103b6003e9021d4c10dbc0071f0034f801fc040c3e107170436d400182880c14100c61006302004300010500041400106),
  (0x70a54664358a531c6028283808080808080ff, 0x12f401979008bd8061f0822f41117904b40601a0208d0102004300010500041400106),
  (0x70a54664358a929c6028283808080808080ff, 0x802626419230688fa040b95044da823760412b48182c8a0130513e04150a14716084ac606a140c00a1603e4081c605894288b4218a03202d28652b02059140260a27c082a1428f8044cbc02656410b450539181a850a3812402b6090028950208ae44060c40c96a085a48425641152302b9101e020926c08b3e041f8048f024814085940822c041202e808c24240b22800a1628506000a24b5411e1c109848c16890a800a4183487c8205c6412ab209db020a5a4141a860098309f0209848c3870429650556a084d8504c2461c092005d0860211152c1200512d68044ac8225e0222b611359080288631f003ad40056a080288485ac220030c50a140a03202051808058020a9005cc1429102048c06e080260c000a25f4081e2c1081e44816450280c8020a90050b013060098289f020a850a3e0112005121004c4bc026564114b820060260048c8401300b2289b06082016016450280d006a184f8104134240142c0151160209000a25f009156a0870e084c246180824c006201054802e60523139590403103000a252f011359080288631f003ad40056a0802884800618a042ca04114d810c5aa2272303183820a03225e0220415297804cb504000a252901895904000c305ac2260232c04124d811456612b4505183810a0340042992f01116b08cbc026564100030c9480c4b504000a242b609e0490340481a014020098b402960209060c180a0520620601054802e48501220402c0050b000a240445000186011110825601028c04c140802601306004444400522052a020924098301004c0260a008888800a4200517c42067c082612a0680504022820118020098d402650208860c240c04c0510900853002e44501220402c0048c8006180051202222008920044852f80187c20b40601a0208d0102004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x70a54664368b148e6028283808080808080ff, 0x291a180950b202898804c01029499246f44023f201f9040de8207d8012995054c886a34434366066321318981634032e410662493101492b40305e422ad20903b08085240209240621200186264434e4426ad00c17908ab48240ec2006212001860802605e412d01806808234040800a240140c004300010500041400106),
  (0x70a54664368b150d6028283808080808080ff, 0x2009864498e0031258030064181ba080320c0048880c85096044742403a1101d082003a88084a202051851913454a2890b0b1d08083d051ba08164c0c93226313021890624b4104c9200bd040814609f045202480c42ca006150208be0112139131ba080c54405e8226d20821c898bd02534a0a08a42d8244d00309e0910139131ba080c5440629202f4113690414cc0c5e4129a505132480229084251008b444005210028811484212888045040230062605240b0074220320c01a451808246805040228100149c0920a848150210a810452c088d12064b00a01a45005832c4016502108da4100c85002829019030042a40524818a48090340190a0050520320600854a580912c0281ba084b0223a1201d0880e84100c544062c112c0481890601492062c1050122c4016602092810840c850012280091100ea2020098308196020900a49002444d8206eaa0832481b2c048e04900c58228104450122044240220a000a24d0180680823404080061801212004300010500041400106),
  (0x70a54664554a531c6028283808080808080ff, 0x64849002071c9821ae081a85060604316d01136a0883104814819b300959904abd004ee40237601804607c42061f0822f4111b904eae0001ce01ab400ba9001c482018a200c504004300010500041400106),
  (0x70a54664558a531a6028283808080808080ff, 0x50c0028480e64017b008f98001ce012f4019f100c3e1045e8223c208004300010500041400106),
  (0x70a54664558a919c6028283808080808080ff, 0x6504),
  (0x70a54664558a929a6028283808080808080ff, 0x3a208),
  (0x70a54664558a93196028283808080808080ff, 0x104a45022260092402301001480152400a910040cbe2043d1821fa800f164018b205e5801e2c1021b4141342405d2002e81029c22011802048c00186016508046900030c0402c016508020640415286829e0209040130018528046020029002a480204c011a4000c30082a401524804600201600409805942f0c10cba100205107120804129000c30100b00204c00289019033e2102a6505389010391001c8200e404004300010500041400106),
  (0x70a54664558a94966028283808080808080ff, 0x6c24028908020582009805109030130188300c40c06026028848006180a242051090310300c2840641268882036120144840c04c032092810e07448050222600c23006080205820098001860e8842011800102c200510111101b090200980402c000c30144240c04c03209402300801440444401029040a0be21023a20868980144c080ca2006504004300010500041400106),
  (0x70a54664562b150e6028283808080808080ff, 0x7410),
  (0x70a54664564b148e6028283808080808080ff, 0x188820),
  (0x70a54664564b150d6028283808080808080ff, 0x31208),
  (0x70a54664568a948e6028283808080808080ff, 0x1028808141200293100595802801419613012b104140822281116130835a0114084200b8153a1040a09808848022227c1204f4481f8021e4610fe00275a0115882028111613083098094082200b810141301109004444010292f402572413fa0013d900fe0204764137a2000328201904800a240140c004300010500041400106),
  (0x70a54664570a530e6028283808080808080ff, 0x11508080a404052010262cc8255e8022f4111b9800dc822990814c82003b8001d41000a240140c004300010500041400106),
  (0x70a54664570a928e6028283808080808080ff, 0x42920400a28b0628288c8a044580824e4510c02300a540430212108460802620118010288081410b584456c22b32096818103211002e080170204428008920088a0ad410c642063208000a240140c004300010500041400106),
  (0x70a54664570a930d6028283808080808080ff, 0x31208),
  (0x70a54664570b118e6028283808080808080ff, 0x202c0c4c22580a1c092061482022142580a031308a0411602111802440c84804428000c30080b002144010a170a08000a240140c004300010500041400106),
  (0x70a54664654a529c6028283808080808080ff, 0x2654158030406212060a1021110080a402242339012c5020608193b0091d904d3e004ee403008c0f8840c3e104e6413b9400b3c0059c80018a200c504004300010500041400106),
  (0x70a54664658a519c6028283808080808080ff, 0x224c061090260a00c225008c0400520402300285801038020293004898024402144010a17c420472c13c282058a040c10300ca0806502004300010500041400106),
  (0x70a54664658a529a6028283808080808080ff, 0x1f3001f9040ee5003720100051248a0630060b72801b900848a06300608401309140c600c10c122201180400a2002890402300ba2000512c0c18010149a06040483268c8299888b8b0410e845e0482305410c046580844c0412000c30401301008c5081c305411a06086023202029468137e20433a209331117160821d08b80844c0412598808401301008c48a06340c1181288c1504301190101481089980824a04110120c8a5288d03046818130048981288c15043011902016000a240844c010a601150be2043e1821022a24ba101628200844c00289020160080a40030c031090e114120058c012460091008530006180051204226038140100b00405200a120050c3e21026630358a020389001c4100e202004300010500041400106),
  (0x70a54664658a53196028283808080808080ff, 0x204c0202901150804098040520081951608000a243a408004300010500041400106),
  (0x70a54664658a92996028283808080808080ff, 0x788100415200289020163090a1e300348016184888046890e85131981800c32c640580824582120111401c28408838a0421300490c2460012380402c000c32744131e0490028921a517090a0c1424604a2340c118024941830874248f102009849a5013f1801a400b0c66060030cb19010c10321f0232d411c8026302509a060940842600921848c060e08012380402c000c30174040b8121e2022c109000a243040cc041202016000a243040c00a920111400061804444011210040ca7c0831e8419f800cbe0061f0823c410004300010500041400106),
  (0x70a54664658a94956028283808080808080ff, 0xc018408046144c10d64043c04805124004888144840030c05109030130788103c408030a101904808888c018408046144c10d64043c0480620c020160006180a212060260289200c824044440091100814be21023c41068980144c080ca2006504004300010500041400106),
  (0x70a54664662b148e6028283808080808080ff, 0x148820),
  (0x70a54664662b150d6028283808080808080ff, 0x148820),
  (0x70a54664664b148d6028283808080808080ff, 0x188820),
  (0x70a54664668a948d6028283808080808080ff, 0x2070940882200510220a3e0302bd009de004300608401303d209fe0009ec807f010279209032880194100061801212004300010500041400106),
  (0x70a54664670a528e6028283808080808080ff, 0x13099408220462201150813099408220462201014a5a8236e00203982005c100061966202b3101602111802440714403826010148c04640750403982602090130992e01203a28602090054500605809d0691ac0c02e08040520018601884a980240e8480398401c13281045808240302c2400b180248c0122044280101481106004542020290089080449066303b7400532102990400730218a080c403000a240140c004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x70a54664670a530d6028283808080808080ff, 0x8d10080a404052010260bd046990814c82003b8001cc080061801212004300010500041400106),
  (0x70a54664670a928d6028283808080808080ff, 0xc582002e040885002228005c080888802248011211ccc04e641253303c64206320800061801212004300010500041400106),
  (0x70a54664670b118d6028283808080808080ff, 0x88500441810ec0d8520413d05e049030a410609100160c108490c103201180005121004c040230080b09002c309110168a06092148092c04122400b180248103846d0c092c60f84300c0182046120c12204013148092e104160209180248210920804612cc0c110a0088301004c04023019090316081820600144bd1043f208180460300682900a580824600920c1030190900885000289010160042840214429981f0a0800061801212004300010500041400106),
  (0x70c34634370b0e0e6028283808080808080ff, 0xf410),
  (0x70c34654368b0e0e6028283808080808080ff, 0x30504),
  (0x70c3466435898e1a6028283808080808080ff, 0x1888a018e800030c0101c0a514c0809850124930163424081e8080aa120018602a060203080482c280912b980578c00b47000541402a0a0188880223202026000c30040700143000a120bd8045cc132e20928a814bc02000a240f44040061632125e21062349017b008b98261d412f0303781419454081f011c00820824904060800a25c080297c004bd001286040fc0007a0870220381081c0820004300010500041400106),
  (0x70c34664364b0e0e6028283808080808080ff, 0x1f0401f01008844044120842301f8002029210a4809d8440061926018e44803624038010410182ec0403604081e821c0880e042070208000a240140c004300010500041400106),
  (0x70c34664368a8e0e6028283808080808080ff, 0x84054200308a02440302c0222800d0c362112945029780472280191404307021830908423002c2431288684810852400f8200030c1004c420320088a0622129504472280191404307021830900584862510d090210a480842300f8200030c1004c04061020305c08020222801111011091c0880e042070208000a240140c004300010500041400106),
  (0x70c3466437098e0e6028283808080808080ff, 0x12580c101490058480f6112a090e84803424081f8000f80803c067002084292010492001860406082b21a3d405655016d02166890a1b4139a0468c541062424d0902e04010406102092427a0903d8403f0000f018312901894403f000429203128810a480058482b21bd0900e0041040609a120494308189840c58412849050122021a400d0c0080980a82800186080260040700404c04428250c081e821c0880e042070208000a240140c004300010500041400106),
  (0x70c3466455498e1a6028283808080808080ff, 0x21140028480404c391041c88081f8000f41007a0270220381081c0820004300010500041400106),
  (0x70c34664564a8e0e6028283808080808080ff, 0x1911414088b6810a46a1329109011113e010a3150418906342809c892220098422c26c02340f424315041890634280802e04102880814173a0069d042322282811153a084088880b84833a088754148d426d0a02291090c4c201f0100030c03c0c01f0400f8202108c0661003310002e080170208144085213810054e8210101c000c30a04449024846a82b44c0c02e058d045468a2d020880a098034300442201111011048722083910103d0401e809c0880e042070208000a240140c004300010500041400106),
  (0x70c34664568a8d0e6028283808080808080ff, 0x4450022220111100486002424e45003628038010410282ec04003d011b0405c0880e042070208000a240140c004300010500041400106),
  (0x70c3466457098d0e6028283808080808080ff, 0x800c21004c02914100184400a208141080260801441028200b09140889204840030c052280120b0080980780c03e02342808604242108c03e0202b10002c240030c1004c040a2042920200980241602214011060200980241602214004848024304a18103d0401e809c0880e042070208000a240140c004300010500041400106),
  (0x70c3466465298e1a6028283808080808080ff, 0x40700805204029010132970226b411a7c00eb2106e6043538211fa00d2e0845e8233740019a0870220381081c0820004300010500041400106),
  (0x70c3466465494e1a6028283808080808080ff, 0x1008ce00410c10327c0123e209bd800fc4206e61033f001bb100bd8805e8603f4081021241d8826768009430219a0870220381081c0820004300010500041400106),
  (0x70c3466465498e196028283808080808080ff, 0x422802111082b040ec1014a49984a08c6411f80811e2400d98266c4131e00c0028970020a0f01a294931e2402216084013020292001860f98046cc13362098f402478030609200ec040028970020820119be0010f282b84c0e7c800632021e20270220381081c0820004300010500041400106),
  (0x70c34664654a4e166028283808080808080ff, 0x4ed00276010736003990403104866811c0880e042070208018a200c504004300010500041400106),
  (0x70c346646588ce1a6028283808080808080ff, 0x1429269430811a481056090830430484080460c1e02550100030c0540c02f042ab00b1d8059540431240876c023a6099d104cec02000a241008ce00415ec006768009430219a0870220381081c0820004300010500041400106),
  (0x70c34664662a8e0e6028283808080808080ff, 0x148820),
  (0x70c34664664a4e0e6028283808080808080ff, 0x166810c40a231204b80104114840804602211017051080c4a0411045210801441008c0442201014b9d0034e82172181f0220381081c082018a080c403000a240140c004300010500041400106),
  (0x70c34664664a8e0d6028283808080808080ff, 0x1c340421092182421cd80142484210921824203214018848400a24006101114008889c0082081c204023100184005120101c100288201180884402222022091e6402f13011ba08b44c0cc6411c0880e04207020800061801212004300010500041400106),
  (0x70c34664668a4d0e6028283808080808080ff, 0x4600b0048497a021ad410bf080780105f8081a7410b90c0fd9001ec2007610170220381081c082018a080c403000a240140c004300010500041400106),
  (0x70c34664668a8d0d6028283808080808080ff, 0xf9201),
  (0x70c346646708ce0e6028283808080808080ff, 0x202926a58071240380104c49020442844213380104400a26248102214008288041424a18170220381081c082018a080c403000a240140c004300010500041400106),
  (0x70c3466467094d0e6028283808080808080ff, 0x1008c10149352c0221058200980018602a090110a002424044187b0009d8405fc001fa100fd0205c8607ec8004a18170220381081c082018a080c403000a240140c004300010500041400106),
  (0x70c3466467098c8e6028283808080808080ff, 0x14a820),
  (0x70c3466467098d0d6028283808080808080ff, 0x148a00434444aa1a2514c080981f50146a81b24c0dd20246b0193980c1ad045aa602005121ba048dc825568222f4110ba82b44c0d6a600957005a90400909128609c0880e04207020800061801212004300010500041400106),
  (0x70c34664670c870d6028283808080808080ff, 0x33208),
  (0x70c3466495498e166028283808080808080ff, 0xb6100030c0142c016120108a00404c04222010130020582f60102c0609d8264e4122d5054c2814b403000a25c080297c004bd000e44040fc0007a0270220381081c0820004300010500041400106),
  (0x70c3466496498e0e6028283808080808080ff, 0x8438403c0c0c0a20401300030c09d09b4a80820b0801702082c13224081f0100fc00082c104024842119c080201119000c30040700404c044121c88081e809c0880e042070208000a240140c004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x70c3466496898d0e6028283808080808080ff, 0x2101501058402026642140058a0d081201212210e101f80007c1003e02084230628253341199608b42c0da0707f028018144005c10401300030c0162842032004a45080a8e4044000c304013010092082c204f04c02e052d00ce45001494081e018c8a0232146b43408058a0d081201212210e1002e082009800186342c0c678223028807e0001f0400f808100921084609d41460425c08020121800909011051c0880e042070208000a240140c004300010500041400106),
  (0x70c3466497098b0e6028283808080808080ff, 0x340608026020124088500202601a03040130100920441801013004059d8800ec0407600081e809c0880e042070208000a240140c004300010500041400106),
  (0x70c34664a4c94e1a6028283808080808080ff, 0x33410),
  (0x70c34664a5298e166028283808080808080ff, 0x4029010130100a402038020260040b2f4022fa0113d208ddc007e2103730811fa00fe02047c8233740019a0870220381081c0820004300010500041400106),
  (0x70c34664a5494e166028283808080808080ff, 0xe0401700208068192f00917904d3e0065f00367201a3c10810920ce4133b40019a0870220381081c0820004300010500041400106),
  (0x70c34664a5498e156028283808080808080ff, 0x82480412101d809ac8410f282b84c0e7c8003c410319010f1010108a00404c3190470220381081c0820004300010500041400106),
  (0x70c34664a588ce166028283808080808080ff, 0x70200b801040340c1c2282a0920648605052200186020160100b00030c01b9002a1401506010484c24220040b056c132b2094a281001449504900102c00186020160708a05352019a1000dc82564120a8506248102f08128a05c08020028904121380104531240542454e084aaa0a551250402c01050802058041446a181cec022f60033b40019a0870220381081c0820004300010500041400106),
  (0x70c34664a6298e0e6028283808080808080ff, 0x31410),
  (0x70c34664a6494e0e6028283808080808080ff, 0x31410),
  (0x70c34664a6498e0d6028283808080808080ff, 0x642408026000a251e40407620420290118a11e084018190080e21014830418046281cd043e81028438410944005c084013000512400610dd047010841048404412010130c6411c0880e04207020800061801212004300010500041400106),
  (0x70c34664a688ce0e6028283808080808080ff, 0x31410),
  (0x70c34664a6894d0e6028283808080808080ff, 0x31410),
  (0x70c34664a6898c8e6028283808080808080ff, 0x31410),
  (0x70c34664a6898d0d6028283808080808080ff, 0x210e0880144c981207e804102b01d881080a801212210e1042510104841004c471030e60240e40c749014d901000a2473410769008dd4046e823c0802044142b48242ea0bc0880e04207020800061801212004300010500041400106),
  (0x70c34664a68c870d6028283808080808080ff, 0x32410),
  (0x70c34664a7094b0e6028283808080808080ff, 0x31410),
  (0x70c34664a7098b0d6028283808080808080ff, 0x3f401),
  (0x70c34a2c370b0e0e6028283808080808080ff, 0x30302),
  (0x70c34a34370b0e0d6028283808080808080ff, 0x6060801212004300010500041400106),
  (0x70c34a6435894e1a6028283808080808080ff, 0x51504),
  (0x70c34a6435898e196028283808080808080ff, 0x3ea003f4081080c27c42052860451504004300010500041400106),
  (0x70c34a64358a4e166028283808080808080ff, 0x1004c4ac826568112b408e80810ad824c68100340c002894ad023a0104634103124818d02006818005121004c040608203086340401a120088c8c6808034240111902016359080ac0484a28100144810898ac2400402c0088c806818634209710874021020308101820241902a12008a8804542009940080e0c6840634040028900d030044640102c17308ab0840184240030c004300010500041400106),
  (0x70c34a64358a8e156028283808080808080ff, 0x7d4007e8103f1081004300010500041400106),
  (0x70c34a64362b0e0e6028283808080808080ff, 0x188840),
  (0x70c34a64368a4e0e6028283808080808080ff, 0x1008c080450000c3309025408440350918c03062a08a4212640a63244340686184812c041150211301044802c880460011510068600b04c024190088ca810485910d1890918c0301609806a12020290bc8444ec226b209001860802619221a03430c04112403120118180842e80424023020114007c120350918c03062a082108c521090bc8444ec226b2090018608026020308101820101c010148110902f2094a28118d04000a240140c004300010500041400106),
  (0x70c34a64368a8e0d6028283808080808080ff, 0x2901185012284054602108425101028c054180111108014800512080c2599020c4850624301888902a0c28104974405b720055141301084800c22005201114008888005121004c01054840130101820814600c8a12a6056e008950147402821015180842480a10220a011091fc001e7400c02283e8103cc841b740053a0800061801212004300010500041400106),
  (0x70c34a64368b0c8e6028283808080808080ff, 0x5200b0190a005450012910080c880149d00848406460210900185400c480460000c304013010184f9040f2a084110902f209d74006b88031d080735002928214940800a240140c004300010500041400106),
  (0x70c34a64368b0d0d6028283808080808080ff, 0x52504),
  (0x70c34a64370d070d6028283808080808080ff, 0x80c2080263a1101808426848134241011060501242809101212009051ec801e6420f3208466600334101990400c83002e0403412002890090300061801212004300010500041400106),
  (0x70c34a6455298e1a6028283808080808080ff, 0x80520101c0101308014845d05077800f98045ec033e2015f100a62c0e0114010282fa0408050c05e8223e209b3c0059d0028f040bc30031a022e08092860463410004300010500041400106),
  (0x70c34a6455494e1a6028283808080808080ff, 0x94202),
  (0x70c34a6455498e196028283808080808080ff, 0x37a00fd020420511f108104228732106970426b411b74005b90012860433208004300010500041400106),
  (0x70c34a64554a4e166028283808080808080ff, 0x1ac0518b0192d08222c0640102c29a900310481088980842c04116021082c866535200241900d0c0108894082424e82e021082c8665352024e828120c80686008444288925cc086a70437b00134a82dae002d68014b82031a022d080818a200c504004300010500041400106),
  (0x70c34a645588ce1a6028283808080808080ff, 0x94302),
  (0x70c34a6455898d196028283808080808080ff, 0x5e900fd0207e2103b92005c104250c0806a2003504004300010500041400106),
  (0x70c34a64558a4d166028283808080808080ff, 0xbc200),
  (0x70c34a64558a8c966028283808080808080ff, 0x82b134006100144b8d200aaa10a9c10fd02055c422b8210a00626b80455c822bb20133a80c0230020511f20810222263a1068f0422f4111d90491d41774400b8208004300010500041400106),
  (0x70c34a64558a8d156028283808080808080ff, 0x222801111008888024300018600488804849f9001f8840ee48028d040b8208004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x70c34a64558a8e136028283808080808080ff, 0x420e84a824281048902420091602094a01140800c200186040a0880148c55045c10103106018818041520121601114000a2401124054240088c802864800c2080c6402301e018ab82402891118903060a18322286a88291d4158aa080223220052306408c4118220a801119402280801481018c08144040a09832080a850312120c88a1504a0902420412901114008888b82100018600d8c006c50902425c10801054a5c8212e4089d10451541060b2090242110581012c020505008a08046040228020510800c2972083154138300847c05054240105481d8200ec0802e8202a0a3010840ec08020a901741301085408240542402a0a0150a00242c0222801111000a24ac144560a202a0c015051ac84132a82b90515582880a828a0c114e8822a68423a60932a828e0921c828a6e41031218144c08c4850c5504022220044880224802038e3c00d1e08783040b8208004300010500041400106),
  (0x70c34a64562a8e0e6028283808080808080ff, 0x188840),
  (0x70c34a64562b0d0e6028283808080808080ff, 0x188840),
  (0x70c34a64564a4e0e6028283808080808080ff, 0x148820),
  (0x70c34a64564a8e0d6028283808080808080ff, 0x31208),
  (0x70c34a64564b0c8e6028283808080808080ff, 0x148820),
  (0x70c34a64564b0d0d6028283808080808080ff, 0x31208),
  (0x70c34a64568a4d0e6028283808080808080ff, 0x5a10118d01000a240140c004300010500041400106),
  (0x70c34a64568a8c8e6028283808080808080ff, 0x1ce801),
  (0x70c34a64568a8d0d6028283808080808080ff, 0x31208),
  (0x70c34a645708ce0e6028283808080808080ff, 0x94302),
  (0x70c34a6457094d0e6028283808080808080ff, 0x94202),
  (0x70c34a6457098c8e6028283808080808080ff, 0x37a00fd020601181f208104428732104d68238a840c5410250c0800a240140c004300010500041400106),
  (0x70c34a6457098d0d6028283808080808080ff, 0x31208),
  (0x70c34a64570a4b0e6028283808080808080ff, 0x18c840),
  (0x70c34a64570a8a8e6028283808080808080ff, 0x2948460c8440111120030820504200988046000a922918400170400186648808d4846800c20152408026201141008a01004c040a2020504b23031890603211002e080030c01111502093f4003ea801fa040fb02079d003f2081e5410822140088a06d410a642053208000a240140c004300010500041400106),
  (0x70c34a64570a8b0d6028283808080808080ff, 0x31208),
  (0x70c34a64570b098e6028283808080808080ff, 0x3101240c8480121900a510080b0800c2081410802609704a2149025a12eb0840a6a08b421000186402303101252c01810a48005c10401300030c0814110029358822ad411e14805020918520808830614820220c00424402124e14102d082000a240140c004300010500041400106),
  (0x70c34a64570c870d6028283808080808080ff, 0x31208),
  (0x70c34a6465294e1a6028283808080808080ff, 0x73400),
  (0x70c34a6465298e196028283808080808080ff, 0x809808052020260080e0100a401032fb000fd0206ec80189840004300010500041400106),
  (0x70c34a6465494e196028283808080808080ff, 0x1f0181e4c80602108108883040c0028963e0065e0222f411a7c00d8e087780839c8413da00c02283f01038d841a5c109ad046f480094302004300010500041400106),
  (0x70c34a64654a4e156028283808080808080ff, 0x2f6003f8081f8840de900018a200c504004300010500041400106),
  (0x70c34a646588ce196028283808080808080ff, 0xa9a0a635109540402a12015051c4802e20811c9040e4810005120402c4ac840006192b4119d20471200989204724100402c1c902000a2544124d6420d8e08457823ab8009540802a142810491a02cc042102a140150600a8280412900c848006180805871809a50c10e48203242802126000c30064240242c00a920014498a6065002c008196ac80356020943040018600c848e4808032220190902a14281049c48026248167210738482c53030402c0105100206404142e6c00e361078908094302004300010500041400106),
  (0x70c34a6465894d196028283808080808080ff, 0x30108408058001865020900484940824c04211400b0068240242400819250d037808285b03ce420af48054a607ad800d690063610158410ac2024a1811c901006a2003504004300010500041400106),
  (0x70c34a64658a4c966028283808080808080ff, 0x20160040640203200816298c0f5d001ae200c34202b0808e28085100c004300010500041400106),
  (0x70c34a64658a4d156028283808080808080ff, 0x1d1900e048100488a810480030cf8801f9400ef60033b0091d904e3e0057a403008c0f8840ae48254a607ad800d69006361015840472404004300010500041400106),
  (0x70c34a64658a4e136028283808080808080ff, 0x8aa00405200289290908c48600c24804226021130080a43a609561011c9040e48103040c002890080e25c421c180460c824b8843830087240818206001449832080ea1017308b45415584200c212001860e9824108980c212521211c9040c486072408182060090b000a240a8300541403084800618020380202900449002245c1820004300010500041400106),
  (0x70c34a64658a8c956028283808080808080ff, 0x31f003f4081f8840e3a10402451c38215c904eae003564003c410004300010500041400106),
  (0x70c34a64662a4e0e6028283808080808080ff, 0x188840),
  (0x70c34a64662a8e0d6028283808080808080ff, 0x188840),
  (0x70c34a64662b0c8e6028283808080808080ff, 0x188840),
  (0x70c34a64662b0d0d6028283808080808080ff, 0x188840),
  (0x70c34a64664a4e0d6028283808080808080ff, 0x148820),
  (0x70c34a64664b0c8d6028283808080808080ff, 0x148820),
  (0x70c34a64668a4c8e6028283808080808080ff, 0xda04088480202901b4081105004052010197e80079d002af201fc040f2a0854c60627413d74006b88015c4058684018a080c403000a240140c004300010500041400106),
  (0x70c34a64668a4d0d6028283808080808080ff, 0x529011c90100061801212004300010500041400106),
  (0x70c34a64668a8c8d6028283808080808080ff, 0x1ce801),
  (0x70c34a646708ce0d6028283808080808080ff, 0x140c9310064c4122c6620523083a94003041804622001448a96092a018c40297a004c02e09a9012ee400f1200b88204724101820c55281062c1000512aa1820109322541a72410312180c582000a2402038e5410caa08254060c4122a0412730048a9608a5302954104881618920588052a0412012493280b32a0304a1241c90816a4100c5220101c2cc8251a606a941315a09ca80638920001702002891c902076812ab012392040c582060818ab411599049c9012d482194a40392081c902062c103040c021260220c000a2408850ee400e2014b01085408240442801050808289c48404a182250c080061801212004300010500041400106),
  (0x70c34a6467094c8e6028283808080808080ff, 0x1a6012a04120221416a4105142402514023093c4807794004a182005c1000619a62020441869804a5c02580842a04121400b0084840203217a08f3a004d6822a6303d740062a103150409430218a080c403000a240140c004300010500041400106),
  (0x70c34a6467094d0d6028283808080808080ff, 0x14a820),
  (0x70c34a6467098c8d6028283808080808080ff, 0x809980842002890b5064aaa0a93303d18095020901184803222044280080c9286043d409062162ac04862c103040c55a08ad4c016a4118a840c5410250c100061801212004300010500041400106),
  (0x70c34a64670a4a8e6028283808080808080ff, 0x18c840),
  (0x70c34a64670a4b0d6028283808080808080ff, 0x18c840)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x70c34a64670a8a8d6028283808080808080ff, 0x97301fa040fc82056a600088300111472a0856641293303a64205320800061801212004300010500041400106),
  (0x70c34a64670b098d6028283808080808080ff, 0xad41169282805c0800a24400a4022260101600a490210920642440228008898800c2f6008f8024f5a021408240109224cc14a6a0821092080460c582000a241d40df4009f0a00b84205ec01156a0894d41002e09ad010a041200849185209e80130461270a00b84205ec01156a08a4cc14a6a09ad010960280c5822810480222c044280014480424808830529010c103126607c282052904148c100061801212004300010500041400106),
  (0x70c34a64670c470d6028283808080808080ff, 0x184840),
  (0x70c34a8cc5298e0e6028283808080808080ff, 0x101c020148100a40404c2b90497d0043e8221f20929a08035c001aa09a0880d042068208000a240140c004300010500041400106),
  (0x70c34a8cc5494e0e6028283808080808080ff, 0x3c1201e01808f80885d8442e4335f0018f804c5c826b680072620a04220241300686002232a041229280b410041108cd004106d84402e080170202124005c10108a00030c02121021110a6821a0880d042068208000a240140c004300010500041400106),
  (0x70c34a8cc5498e0d6028283808080808080ff, 0x407002038040a90310300485800512e740097d007990821f411af400579000c024808450020260cc8201aa09a0880d04206820800061801212004300010500041400106),
  (0x70c34a8cc588ce0e6028283808080808080ff, 0x1e4800),
  (0x70c34a8cc5894d0e6028283808080808080ff, 0xb9410e72100178200c21806906005c1000618a4a02998188d40cf1908bc090470482502112e50420944401218502090e2445400c421242005c081209804248400610802880486140824d0041682009686069c2084e10114d040a6809a0880d042068208000a240140c004300010500041400106),
  (0x70c34a8cc5898c8e6028283808080808080ff, 0x800c20804c100290066480434400b82000c3154424054440202618049100184202a804129000c30201300404c4006110029004065f2801f9040e8220341081a082006a0803403000a240140c004300010500041400106),
  (0x70c34a8cc5898d0d6028283808080808080ff, 0x1d80c831110086880404c300c22003080809860184a240678060340104601820804c0014483e8121f2094fa00a75802a841b208228f4207928023c8800ec40319903115153ac00601224a2a2264808624500905206222010d1008098024300121207d04532411a0880d04206820800061801212004300010500041400106),
  (0x70c34a8cc58a4b0e6028283808080808080ff, 0xb9410e7210002e080030c5a50118060900184200a20804c0c08c80061924830c6422f02411c120940844b9410d02090e6045400c401426005c0812098800c21005150209340105a08025a181a70808a6809a0880d042068208000a240140c004300010500041400106),
  (0x70c34a8cc58a8a8e6028283808080808080ff, 0xd410),
  (0x70c34a8cc58a8b0d6028283808080808080ff, 0x400e24ca0a68108809248049210c40c820918801c4300c238240a41044200a230091302510100b0005127048103b0101d08972821b9210ac4c0d3240460122292141490303e8121b609400617c820476412041520402c63a10436c120c41863282a8cc0d3a8201f411022220080b132411a0880d04206820800061801212004300010500041400106),
  (0x70c34a8cc64b070d6028283808080808080ff, 0x148820),
  (0x70c34a8cc68a870d6028283808080808080ff, 0x10ba06b92089c80c478063c0300e0902d0401180610225101009804424180610201300884802228011113d9003dc801fc040f3210741101a0840d041000c83002e0403412002890090300061801212004300010500041400106),
  (0x70c34a8cc709870d6028283808080808080ff, 0x2214011060100981d80c81d5000aa84400a440061040260110a00404cf6400f72004be803f8081e642087d04741101a0840d041000c83002e0403412002890090300061801212004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst, b5.map Prod.fst, b6.map Prod.fst, b7.map Prod.fst, b8.map Prod.fst, b9.map Prod.fst, b10.map Prod.fst]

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
  exact nomatch hl

set_option maxRecDepth 65536 in
private def certTree : SetTree := buildTreeAux 20 allReps

set_option maxRecDepth 65536 in
private theorem certTree_all : certTree.All Impossible :=
  buildTreeAux_all 20 allReps allReps_impossible

private def cntSpecial (p6 : List Nat) : Nat :=
  (if p6.elem 67 then 1 else 0) + (if p6.elem 76 then 1 else 0) + (if p6.elem 112 then 1 else 0)

private lemma elem_filterPool_6 {S : Finset (Finset (Fin 7))} (m : Nat) (hm : m ∈ pool6) :
    (filterPool pool6 S).elem m = true ↔ ofMask m ∈ S := by
  constructor
  · intro h
    have hmem := List.mem_of_elem_eq_true h
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  · intro h
    exact List.elem_eq_true_of_mem (List.mem_filter.mpr ⟨hm, decide_eq_true h⟩)


-- Fast O(log N) precomputed DegTree lookup on poolN (replaces repeated genSubsets6 traversals!)
private def degMask (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + 8 * (if m.testBit 1 then 1 else 0) +
  64 * (if m.testBit 2 then 1 else 0) + 512 * (if m.testBit 3 then 1 else 0) +
  4096 * (if m.testBit 4 then 1 else 0) + 32768 * (if m.testBit 5 then 1 else 0)

private def degKey : List Nat → Nat
  | [] => 0
  | m :: ms => degMask m + degKey ms

private lemma degKey_eq (ms : List Nat) :
    degKey ms = countBit ms 0 + 8 * countBit ms 1 + 64 * countBit ms 2 +
      512 * countBit ms 3 + 4096 * countBit ms 4 + 32768 * countBit ms 5 := by
  induction ms with
  | nil => simp [degKey, countBit_nil]
  | cons m ms ih =>
    simp only [degKey, degMask, countBit_cons]
    omega

private inductive DegTree where
  | empty : DegTree
  | node : Nat → List (List Nat) → DegTree → DegTree → DegTree

private def DegTree.insert (k : Nat) (v : List Nat) : DegTree → DegTree
  | .empty => .node k [v] .empty .empty
  | .node k' vs l r =>
    if k < k' then .node k' vs (l.insert k v) r
    else if k' < k then .node k' vs l (r.insert k v)
    else .node k' (v :: vs) l r

private def DegTree.lookup (k : Nat) : DegTree → List (List Nat)
  | .empty => []
  | .node k' vs l r =>
    if k < k' then l.lookup k
    else if k' < k then r.lookup k
    else vs

private lemma DegTree.mem_lookup_insert (k k0 : Nat) (v : List Nat) (t : DegTree) :
    (k0 = k → v ∈ (t.insert k v).lookup k0) ∧
    (∀ u ∈ t.lookup k0, u ∈ (t.insert k v).lookup k0) := by
  induction t with
  | empty =>
    constructor
    · intro h; subst h; simp [DegTree.insert, DegTree.lookup]
    · intro u hu; simp [DegTree.lookup] at hu
  | node k' vs l r ihl ihr =>
    constructor
    · rintro rfl; unfold DegTree.insert
      by_cases h1 : k0 < k'
      · simp only [h1, ite_true, DegTree.lookup]; exact ihl.1 rfl
      · by_cases h2 : k' < k0
        · simp only [h1, h2, ite_false, ite_true, DegTree.lookup]; exact ihr.1 rfl
        · simp only [h1, h2, ite_false, DegTree.lookup, List.mem_cons, true_or]
    · intro u hu; unfold DegTree.insert
      by_cases h1 : k < k'
      · simp only [h1, ite_true]; unfold DegTree.lookup at hu ⊢
        split_ifs at hu ⊢
        · exact ihl.2 u hu
        · exact hu
        · exact hu
      · by_cases h2 : k' < k
        · simp only [h1, h2, ite_false, ite_true]; unfold DegTree.lookup at hu ⊢
          split_ifs at hu ⊢
          · exact hu
          · exact ihr.2 u hu
          · exact hu
        · have heq : k = k' := by omega
          subst heq
          simp only [h1, ite_false]; unfold DegTree.lookup at hu ⊢
          split_ifs at hu ⊢
          · exact hu
          · exact hu
          · exact List.mem_cons_of_mem v hu

private def buildDegTreeAux : List (List Nat) → DegTree → DegTree
  | [], t => t
  | xs :: rest, t => buildDegTreeAux rest (t.insert (degKey xs) xs)

private lemma mem_buildDegTreeAux (ls : List (List Nat)) (t : DegTree) (u : List Nat) (k : Nat) :
    (u ∈ ls ∧ degKey u = k → u ∈ (buildDegTreeAux ls t).lookup k) ∧
    (u ∈ t.lookup k → u ∈ (buildDegTreeAux ls t).lookup k) := by
  induction ls generalizing t with
  | nil =>
    constructor
    · rintro ⟨hu, _⟩; exact nomatch hu
    · intro hu; exact hu
  | cons x rest ih =>
    constructor
    · rintro ⟨hu, hk⟩
      rcases List.mem_cons.mp hu with rfl | hrest
      · exact (ih (t.insert (degKey u) u)).2 ((DegTree.mem_lookup_insert (degKey u) k u t).1 hk.symm)
      · exact (ih (t.insert (degKey x) x)).1 ⟨hrest, hk⟩
    · intro hu
      exact (ih (t.insert (degKey x) x)).2 ((DegTree.mem_lookup_insert (degKey x) k x t).2 u hu)

private def treeN : DegTree := buildDegTreeAux (chooseList poolN 4) .empty

private lemma mem_treeN {pN : List Nat} (hsub : pN.Sublist poolN) (hlen : pN.length = 4) :
    pN ∈ treeN.lookup (degKey pN) :=
  (mem_buildDegTreeAux (chooseList poolN 4) .empty pN (degKey pN)).1
    ⟨mem_chooseList hsub hlen, rfl⟩


private lemma countP_inList {pool : List Nat} (hnd : pool.Nodup) (hlt : ∀ m ∈ pool, m < 128)
    {T : Finset (Finset (Fin 7))} (_hsub : (T.filter (fun t => (6 : Fin 7) ∈ t)) ⊆ (pool.map ofMask).toFinset)
    (ms : List Nat) (S : Finset (Finset (Fin 7)))
    (hS : ∀ m ∈ pool, ms.elem m = decide (ofMask m ∈ S))
    (hS6 : ∀ t ∈ S, (6 : Fin 7) ∈ t)
    (hSpool : S ⊆ (pool.map ofMask).toFinset) :
    (filterPool pool (T.filter (fun t => (6 : Fin 7) ∈ t))).countP (fun m => ms.elem m) = (T ∩ S).card := by
  have hmap_nd : ((filterPool pool (T.filter (fun t => (6 : Fin 7) ∈ t))).map ofMask).Nodup := by
    apply List.Nodup.map_on _ (filterPool_nodup hnd _)
    intro x hx y hy heq
    exact ofMask_lt_inj (hlt x (List.mem_of_mem_filter hx)) (hlt y (List.mem_of_mem_filter hy)) heq
  have hfilt_nd : (((filterPool pool (T.filter (fun t => (6 : Fin 7) ∈ t))).filter (fun m => ms.elem m)).map ofMask).Nodup :=
    hmap_nd.sublist (List.Sublist.map _ List.filter_sublist)
  have hset : (((filterPool pool (T.filter (fun t => (6 : Fin 7) ∈ t))).filter (fun m => ms.elem m)).map ofMask).toFinset = T ∩ S := by
    ext t
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, filterPool, decide_eq_true_eq, mem_inter, mem_filter]
    constructor
    · rintro ⟨m, ⟨⟨hmP, htT, _⟩, hms⟩, rfl⟩
      rw [hS m hmP, decide_eq_true_eq] at hms
      exact ⟨htT, hms⟩
    · rintro ⟨htT, htS⟩
      obtain ⟨m, hmP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hSpool htS))
      refine ⟨m, ⟨⟨hmP, htT, hS6 _ htS⟩, ?_⟩, rfl⟩
      rw [hS m hmP, decide_eq_true_eq]; exact htS
  rw [← hset, List.toFinset_card_of_nodup hfilt_nd, List.length_map, List.countP_eq_length_filter]

private lemma elem_filterPool6 {pool : List Nat} {T : Finset (Finset (Fin 7))} (m : Nat) (hm : m ∈ pool)
    (h6 : (6 : Fin 7) ∈ ofMask m) :
    (filterPool pool (T.filter (fun t => (6 : Fin 7) ∈ t))).elem m = true ↔ ofMask m ∈ T := by
  constructor
  · intro h
    have hmem := List.mem_of_elem_eq_true h
    exact (mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hmem).2)).1
  · intro h
    exact List.elem_eq_true_of_mem (List.mem_filter.mpr ⟨hm, decide_eq_true (mem_filter.mpr ⟨h, h6⟩)⟩)

private def checkPair (p6 : List Nat) : Bool :=
  if !(decide (p6.countP (fun m => ([84, 100, 88, 104] : List Nat).elem m) = 0)) then true
  else
  if !(decide (2 ≤ cntSpecial p6)) then true
  else
  let c0 := countBit p6 0
  let c1 := countBit p6 1
  let c2 := countBit p6 2
  let c3 := countBit p6 3
  let c4 := countBit p6 4
  let c5 := countBit p6 5
  if !(c0 ≤ 3 && c1 ≤ 3 && c2 ≤ 4 && c3 ≤ 4 && c4 ≤ 4 && c5 ≤ 4) then true
  else
    (treeN.lookup (149787 - degKey p6)).all fun pN =>
      certTree.mem (canonPack (p6 ++ pN)).2

private def checkAllMod (n rem : Nat) : Bool :=
  (chooseList pool6 5).zipIdx.all fun x =>
    if x.2 % n == rem then checkPair x.1 else true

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
set_option maxHeartbeats 90000000 in
private theorem checkAll_0 : checkAllMod 4 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_1 : checkAllMod 4 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_2 : checkAllMod 4 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_3 : checkAllMod 4 3 = true := by decide +kernel

private theorem checkAll_ok : (chooseList pool6 5).all checkPair = true := by
  refine all_of_mod _ _ 4 (by omega) fun r hr => ?_
  interval_cases r
  · exact checkAll_0
  · exact checkAll_1
  · exact checkAll_2
  · exact checkAll_3

private lemma base12_in_target (k : Nat) (hk : k < 4) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base12, ofMask m ∈
      (insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {1, 3}, {4, 5}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 1}, {0, 2}, {1, 3}, {4, 5}} : Finset (Finset (Fin 7))) := by decide +kernel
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
private lemma pools_card_three : ∀ m ∈ pool6 ++ poolN, (ofMask m).card = 3 ∧ m < 128 := by decide +kernel
private lemma pools_nodup : (pool6 ++ poolN).Nodup := by decide +kernel

set_option maxRecDepth 65536 in
private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro T
  dsimp only
  intro hTcard hT3 hdeg hsubP hex hbr hch
  let T6 := T.filter (fun t => (6 : Fin 7) ∈ t)
  let TN := T.filter (fun t => (6 : Fin 7) ∉ t)
  have hT_eq : T6 ∪ TN = T := by ext t; simp only [T6, TN, mem_union, mem_filter]; tauto
  have hT_disj : Disjoint T6 TN := Finset.disjoint_left.mpr fun t h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have h6_pool : T6 ⊆ (pool6.map ofMask).toFinset := by
    have hEq : (((univ : Finset (Fin 7)).powersetCard 3).filter
        (fun t => (6 : Fin 7) ∈ t ∧ (({{0, 1}, {0, 2}, {1, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)) =
        (pool6.map ofMask).toFinset := by decide +kernel
    rw [← hEq]
    intro t ht
    obtain ⟨htT, h6t⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT3 t htT⟩, h6t, hsubP t htT⟩
  have hN_pool : TN ⊆ (poolN.map ofMask).toFinset := by
    have hEq : (((univ : Finset (Fin 7)).powersetCard 3).filter
        (fun t => (6 : Fin 7) ∉ t ∧ (({{0, 1}, {0, 2}, {1, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)) =
        (poolN.map ofMask).toFinset := by decide +kernel
    rw [← hEq]
    intro t ht
    obtain ⟨htT, h6t⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT3 t htT⟩, h6t, hsubP t htT⟩
  have hnd6 : pool6.Nodup := by decide +kernel
  have hndN : poolN.Nodup := by decide +kernel
  have hlt6 : ∀ m ∈ pool6, m < 128 := by decide +kernel
  have hltN : ∀ m ∈ poolN, m < 128 := by decide +kernel
  let p6 := filterPool pool6 T6
  let pN := filterPool poolN TN
  have hPdeg6 : (({{0, 1}, {0, 2}, {1, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (6 : Fin 7) ∈ p)).card = 0 := by decide +kernel
  have hT6card : T6.card = 5 := by have h := hdeg 6; rw [hPdeg6] at h; dsimp only [T6]; omega
  have hTNcard : TN.card = 4 := by
    have hsum : T6.card + TN.card = T.card := by rw [← card_union_of_disjoint hT_disj, hT_eq]
    omega
  have hl6 : p6.length = 5 := (filterPool_length hnd6 hlt6 h6_pool).trans hT6card
  have hlN : pN.length = 4 := (filterPool_length hndN hltN hN_pool).trans hTNcard
  have hdeg_split (a : Fin 7) :
      countBit p6 a.val + countBit pN a.val = (T.filter (fun t => a ∈ t)).card := by
    rw [filterPool_countBit hnd6 hlt6 h6_pool a, filterPool_countBit hndN hltN hN_pool a,
        ← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hT_disj),
        ← filter_union, hT_eq]
  have hPdeg0 : (({{0, 1}, {0, 2}, {1, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg1 : (({{0, 1}, {0, 2}, {1, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg2 : (({{0, 1}, {0, 2}, {1, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg3 : (({{0, 1}, {0, 2}, {1, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg4 : (({{0, 1}, {0, 2}, {1, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg5 : (({{0, 1}, {0, 2}, {1, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (5 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit p6 0 + countBit pN 0 = 3 := by have h1 := hdeg 0; rw [hPdeg0] at h1; have h2 : countBit p6 0 + countBit pN 0 = (T.filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0; omega
  have hd1 : countBit p6 1 + countBit pN 1 = 3 := by have h1 := hdeg 1; rw [hPdeg1] at h1; have h2 : countBit p6 1 + countBit pN 1 = (T.filter (fun t => (1 : Fin 7) ∈ t)).card := hdeg_split 1; omega
  have hd2 : countBit p6 2 + countBit pN 2 = 4 := by have h1 := hdeg 2; rw [hPdeg2] at h1; have h2 : countBit p6 2 + countBit pN 2 = (T.filter (fun t => (2 : Fin 7) ∈ t)).card := hdeg_split 2; omega
  have hd3 : countBit p6 3 + countBit pN 3 = 4 := by have h1 := hdeg 3; rw [hPdeg3] at h1; have h2 : countBit p6 3 + countBit pN 3 = (T.filter (fun t => (3 : Fin 7) ∈ t)).card := hdeg_split 3; omega
  have hd4 : countBit p6 4 + countBit pN 4 = 4 := by have h1 := hdeg 4; rw [hPdeg4] at h1; have h2 : countBit p6 4 + countBit pN 4 = (T.filter (fun t => (4 : Fin 7) ∈ t)).card := hdeg_split 4; omega
  have hd5 : countBit p6 5 + countBit pN 5 = 4 := by have h1 := hdeg 5; rw [hPdeg5] at h1; have h2 : countBit p6 5 + countBit pN 5 = (T.filter (fun t => (5 : Fin 7) ∈ t)).card := hdeg_split 5; omega
  have h67 : ofMask 67 = ({0,1,6} : Finset (Fin 7)) := by decide +kernel
  have h76 : ofMask 76 = ({2,3,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hm67 : p6.elem 67 = true ↔ ({0,1,6} : Finset (Fin 7)) ∈ T := by
    rw [elem_filterPool_6 67 (by decide), h67]; simp [T6]
  have hm76 : p6.elem 76 = true ↔ ({2,3,6} : Finset (Fin 7)) ∈ T := by
    rw [elem_filterPool_6 76 (by decide), h76]; simp [T6]
  have hm112 : p6.elem 112 = true ↔ ({4,5,6} : Finset (Fin 7)) ∈ T := by
    rw [elem_filterPool_6 112 (by decide), h112]; simp [T6]
  have hcnt_eq : cntSpecial p6 = (T ∩ ({{0,1,6}, {2,3,6}, {4,5,6}} : Finset (Finset (Fin 7)))).card := by
    have hne1 : ({0,1,6} : Finset (Fin 7)) ≠ {2,3,6} := by decide +kernel
    have hne2 : ({0,1,6} : Finset (Fin 7)) ≠ {4,5,6} := by decide +kernel
    have hne3 : ({2,3,6} : Finset (Fin 7)) ≠ {4,5,6} := by decide +kernel
    have hcard : (T ∩ ({{0,1,6}, {2,3,6}, {4,5,6}} : Finset (Finset (Fin 7)))).card =
        (if ({0,1,6} : Finset (Fin 7)) ∈ T then 1 else 0) +
        (if ({2,3,6} : Finset (Fin 7)) ∈ T then 1 else 0) +
        (if ({4,5,6} : Finset (Fin 7)) ∈ T then 1 else 0) := by
      have hsub : T ∩ ({{0,1,6}, {2,3,6}, {4,5,6}} : Finset (Finset (Fin 7))) =
          ({{0,1,6}, {2,3,6}, {4,5,6}} : Finset (Finset (Fin 7))).filter (fun t => t ∈ T) := by
        ext x; simp [and_comm]
      rw [hsub]
      by_cases a : ({0,1,6} : Finset (Fin 7)) ∈ T <;>
      by_cases b : ({2,3,6} : Finset (Fin 7)) ∈ T <;>
      by_cases c : ({4,5,6} : Finset (Fin 7)) ∈ T <;>
      simp [Finset.filter_insert, Finset.filter_singleton, a, b, c, hne1, hne2, hne3]
    rw [hcard]; unfold cntSpecial
    have e1 : (if p6.elem 67 = true then 1 else 0) = if ({0,1,6} : Finset (Fin 7)) ∈ T then 1 else 0 := by
      by_cases h : ({0,1,6} : Finset (Fin 7)) ∈ T
      · rw [if_pos (hm67.mpr h), if_pos h]
      · have hf : p6.elem 67 = false := Bool.eq_false_iff.mpr (fun ht => h (hm67.mp ht))
        rw [if_neg (by rw [hf]; decide), if_neg h]
    have e2 : (if p6.elem 76 = true then 1 else 0) = if ({2,3,6} : Finset (Fin 7)) ∈ T then 1 else 0 := by
      by_cases h : ({2,3,6} : Finset (Fin 7)) ∈ T
      · rw [if_pos (hm76.mpr h), if_pos h]
      · have hf : p6.elem 76 = false := Bool.eq_false_iff.mpr (fun ht => h (hm76.mp ht))
        rw [if_neg (by rw [hf]; decide), if_neg h]
    have e3 : (if p6.elem 112 = true then 1 else 0) = if ({4,5,6} : Finset (Fin 7)) ∈ T then 1 else 0 := by
      by_cases h : ({4,5,6} : Finset (Fin 7)) ∈ T
      · rw [if_pos (hm112.mpr h), if_pos h]
      · have hf : p6.elem 112 = false := Bool.eq_false_iff.mpr (fun ht => h (hm112.mp ht))
        rw [if_neg (by rw [hf]; decide), if_neg h]
    omega
  have hfilt : decide (2 ≤ cntSpecial p6) = true := by simp only [decide_eq_true_eq]; omega
  have hS_cnt : p6.countP (fun m => ([84, 100, 88, 104] : List Nat).elem m) = (T ∩ ({{2,4,6},{2,5,6},{3,4,6},{3,5,6}} : Finset (Finset (Fin 7)))).card :=
    countP_inList hnd6 hlt6 h6_pool [84, 100, 88, 104] {{2,4,6},{2,5,6},{3,4,6},{3,5,6}} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hchild : decide (p6.countP (fun m => ([84, 100, 88, 104] : List Nat).elem m) = 0) = true := by
    simp only [decide_eq_true_eq]; omega
  have hp6_ok := List.all_eq_true.mp checkAll_ok p6 (mem_chooseList (filterPool_sublist pool6 T6) hl6)
  unfold checkPair at hp6_ok
  dsimp only at hp6_ok
  simp only [hchild, Bool.not_true, Bool.false_eq_true, ite_false] at hp6_ok
  have hle : (countBit p6 0 ≤ 3 && countBit p6 1 ≤ 3 && countBit p6 2 ≤ 4 && countBit p6 3 ≤ 4 && countBit p6 4 ≤ 4 && countBit p6 5 ≤ 4) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hfilt, hle, Bool.not_true, Bool.false_eq_true, ite_false] at hp6_ok
  have hdk : degKey pN = 149787 - degKey p6 := by rw [degKey_eq pN, degKey_eq p6]; omega
  have hpN_mem : pN ∈ treeN.lookup (149787 - degKey p6) := hdk ▸ mem_treeN (filterPool_sublist poolN TN) hlN
  have himp : Impossible (canonPack (p6 ++ pN)).2 := SetTree.mem_all certTree_all (List.all_eq_true.mp hp6_ok pN hpN_mem)
  obtain ⟨k, hk, _, hpack⟩ := canonPack_spec (p6 ++ pN)
  rw [hpack] at himp
  let ts := p6 ++ pN
  have hts_sub : ts.Sublist (pool6 ++ poolN) := (filterPool_sublist pool6 T6).append (filterPool_sublist poolN TN)
  have hts_nd : ts.Nodup := pools_nodup.sublist hts_sub
  have hts_len : ts.length = 9 := by simp only [ts, List.length_append, hl6, hlN]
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
  have hts_mem_T : ∀ x ∈ ts, ofMask x ∈ T := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · have : ofMask x ∈ T6 := by rw [← filterPool_toFinset T6 h6_pool]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, h1, rfl⟩)
      exact (mem_filter.mp this).1
    · have : ofMask x ∈ TN := by rw [← filterPool_toFinset TN hN_pool]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, h2, rfl⟩)
      exact (mem_filter.mp this).1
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
    · exact base12_in_target k hk T _ h1
    · obtain ⟨x, hx, heq⟩ := List.mem_map.mp (mem_sortNat.mp h2)
      rw [← heq, permMaskBit_eq k hk x (pools_card_three x (hts_sub.subset hx)).2, permMaskFast_eq k hk x, ofMask_permMask]
      refine mem_image.mpr ⟨ofMask x, ?_, rfl⟩
      exact mem_insert_of_mem (mem_union_right _ (hts_mem_T x hx))
  · intro i j hij
    rw [rows_pack21 hms_len hms_lt i, rows_pack21 hms_len hms_lt j] at hij
    have heq := ofMask_lt_inj (hms_lt _ (List.getElem_mem _)) (hms_lt _ (List.getElem_mem _)) hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hms_nd).mp heq)
  · exact himp

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 :=
  R38Unit21Proof.solve_all
