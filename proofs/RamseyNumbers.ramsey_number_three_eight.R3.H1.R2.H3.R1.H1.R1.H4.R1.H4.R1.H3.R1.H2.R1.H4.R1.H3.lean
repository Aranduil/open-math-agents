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
  (0x5499262c370d192a6028283808080808080ff, 0xb840),
  (0x54992a2c370c98ac6028283808080808080ff, 0x30302),
  (0x54992a2c370d18aa6028283808080808080ff, 0x30302),
  (0x54992a2c370d19296028283808080808080ff, 0x30302),
  (0x54992a34370d18a96028283808080808080ff, 0xb840),
  (0x54992a4c368c98ac6028283808080808080ff, 0x50504),
  (0x54992a4c370d18a66028283808080808080ff, 0x50504),
  (0x54992a4c370d19256028283808080808080ff, 0x50504),
  (0x54a3322c370c962a6028283808080808080ff, 0xd840),
  (0x54a33254368c562a6028283808080808080ff, 0x30504),
  (0x54a33254368c96296028283808080808080ff, 0x30504),
  (0x54a33254370c56266028283808080808080ff, 0x30504),
  (0x54a33254370c96256028283808080808080ff, 0x30504),
  (0x54a33254370d14a66028283808080808080ff, 0x30504),
  (0x54a33254370d15256028283808080808080ff, 0x30504),
  (0x54a33254370d16236028283808080808080ff, 0xe840),
  (0x54a5322c370c562a6028283808080808080ff, 0x30302),
  (0x54a5322c370c96296028283808080808080ff, 0x30302),
  (0x54a5322c370d15296028283808080808080ff, 0x30302),
  (0x54a53254368c56296028283808080808080ff, 0x30504),
  (0x54a53254370c56256028283808080808080ff, 0x30504),
  (0x54a53254370d14a56028283808080808080ff, 0x30504),
  (0x61a9322c370c951c6028283808080808080ff, 0xe840),
  (0x61a9322c370c961a6028283808080808080ff, 0xd820),
  (0x61a9322c370d151a6028283808080808080ff, 0xb410),
  (0x61a93254364c561c6028283808080808080ff, 0x30504),
  (0x61a93254368c551c6028283808080808080ff, 0x30504),
  (0x61a93254368c561a6028283808080808080ff, 0x30504),
  (0x61a93254368c949c6028283808080808080ff, 0x30504),
  (0x61a93254368c96196028283808080808080ff, 0x30504),
  (0x61a93254370c531c6028283808080808080ff, 0x30504),
  (0x61a93254370c56166028283808080808080ff, 0x30504),
  (0x61a93254370c929c6028283808080808080ff, 0x30504),
  (0x61a93254370c96156028283808080808080ff, 0x30504),
  (0x61a93254370d119c6028283808080808080ff, 0xd820),
  (0x61a93254370d129a6028283808080808080ff, 0x30504),
  (0x61a93254370d13196028283808080808080ff, 0x30504),
  (0x61a93254370d14966028283808080808080ff, 0x30504),
  (0x61a93254370d15156028283808080808080ff, 0x30504),
  (0x61a93254370d16136028283808080808080ff, 0xe840),
  (0x61a93254370d188e6028283808080808080ff, 0x30504),
  (0x61a93254370d190d6028283808080808080ff, 0x30504),
  (0x61b1322c368c951c6028283808080808080ff, 0x30302),
  (0x61b1322c368c961a6028283808080808080ff, 0x30302),
  (0x61b1322c370c931c6028283808080808080ff, 0x30302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x61b1322c370c96166028283808080808080ff, 0x30302),
  (0x61b1322c370d131a6028283808080808080ff, 0x30302),
  (0x61b1322c370d15166028283808080808080ff, 0x30302),
  (0x61b1322c370d190e6028283808080808080ff, 0x30302),
  (0x61b13254368c531c6028283808080808080ff, 0x30504),
  (0x61b13254368c56166028283808080808080ff, 0x30504),
  (0x61b13254368c929c6028283808080808080ff, 0x30504),
  (0x61b13254368c96156028283808080808080ff, 0x30504),
  (0x61b13254370d12966028283808080808080ff, 0x30504),
  (0x61b13254370d13156028283808080808080ff, 0x30504),
  (0x70a91a2c370a949c6028283808080808080ff, 0x30302),
  (0x70a91a2c370b149a6028283808080808080ff, 0x30302),
  (0x70a91a2c370b15196028283808080808080ff, 0x30302),
  (0x70a9262c364b151c6028283808080808080ff, 0x30302),
  (0x70a9262c368b151a6028283808080808080ff, 0x30302),
  (0x70a9262c370a931c6028283808080808080ff, 0x30302),
  (0x70a9262c370b131a6028283808080808080ff, 0x30302),
  (0x70a9262c370b15166028283808080808080ff, 0x30302),
  (0x70a9262c370c960e6028283808080808080ff, 0x30302),
  (0x70a9262c370d150e6028283808080808080ff, 0x30302),
  (0x70a92a2c362b151c6028283808080808080ff, 0x30302),
  (0x70a92a2c364b149c6028283808080808080ff, 0x30302),
  (0x70a92a2c368a949c6028283808080808080ff, 0x30302),
  (0x70a92a2c368b149a6028283808080808080ff, 0x30302),
  (0x70a92a2c368b15196028283808080808080ff, 0x30302),
  (0x70a92a2c370a531c6028283808080808080ff, 0x30302),
  (0x70a92a2c370a929c6028283808080808080ff, 0x30302),
  (0x70a92a2c370b119c6028283808080808080ff, 0x30302),
  (0x70a92a2c370b129a6028283808080808080ff, 0x30302),
  (0x70a92a2c370b13196028283808080808080ff, 0x30302),
  (0x70a92a2c370b14966028283808080808080ff, 0x30302),
  (0x70a92a2c370b15156028283808080808080ff, 0x30302),
  (0x70a92a2c370c560e6028283808080808080ff, 0x30302),
  (0x70a92a2c370c960d6028283808080808080ff, 0x30302),
  (0x70a92a2c370d148e6028283808080808080ff, 0x30302),
  (0x70a92a2c370d150d6028283808080808080ff, 0x30302),
  (0x70a92a34362b149c6028283808080808080ff, 0x50504),
  (0x70a92a34368b14996028283808080808080ff, 0x50504),
  (0x70a92a34370a529c6028283808080808080ff, 0x50504),
  (0x70a92a34370b12996028283808080808080ff, 0x50504),
  (0x70a92a34370b14956028283808080808080ff, 0x50504),
  (0x70a92a34370c560d6028283808080808080ff, 0x50504),
  (0x70a92a34370d148d6028283808080808080ff, 0x50504),
  (0x70a92a4c362b131c6028283808080808080ff, 0x50504),
  (0x70a92a4c364b129c6028283808080808080ff, 0x50504)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x70a92a4c368a531c6028283808080808080ff, 0x50504),
  (0x70a92a4c368a929c6028283808080808080ff, 0x50504),
  (0x70a92a4c368b119c6028283808080808080ff, 0x50504),
  (0x70a92a4c368b129a6028283808080808080ff, 0x50504),
  (0x70a92a4c368b13196028283808080808080ff, 0x50504),
  (0x70a92a4c368b14966028283808080808080ff, 0x50504),
  (0x70a92a4c368b15156028283808080808080ff, 0x50504),
  (0x70a92a4c368c560e6028283808080808080ff, 0x50504),
  (0x70a92a4c368c960d6028283808080808080ff, 0x50504),
  (0x70a92a4c3709929c6028283808080808080ff, 0x50504),
  (0x70a92a4c370b12966028283808080808080ff, 0x50504),
  (0x70a92a4c370b13156028283808080808080ff, 0x50504),
  (0x70a92a4c370d128e6028283808080808080ff, 0x50504),
  (0x70a92a4c370d130d6028283808080808080ff, 0x50504),
  (0x70a9322c362b151a6028283808080808080ff, 0x30302),
  (0x70a9322c364a949c6028283808080808080ff, 0x30302),
  (0x70a9322c364b149a6028283808080808080ff, 0x30302),
  (0x70a9322c364b15196028283808080808080ff, 0x30302),
  (0x70a9322c368a949a6028283808080808080ff, 0x30302),
  (0x70a9322c370a531a6028283808080808080ff, 0x30302),
  (0x70a9322c370a919c6028283808080808080ff, 0x6504),
  (0x70a9322c370a929a6028283808080808080ff, 0xd410),
  (0x70a9322c370a93196028283808080808080ff, 0x30302),
  (0x70a9322c370a94966028283808080808080ff, 0x30302),
  (0x70a9322c370b119a6028283808080808080ff, 0x30302),
  (0x70a9322c370b15136028283808080808080ff, 0x30302),
  (0x70a9322c370c550e6028283808080808080ff, 0x30302),
  (0x70a9322c370c948e6028283808080808080ff, 0x30302),
  (0x70a9322c370c950d6028283808080808080ff, 0xe840),
  (0x70a93234562a949a6028283808080808080ff, 0x40a404444022220050c0028480f81002e0803e4001ea000f840181840c0c080ca2006504004300010500041400106),
  (0x70a93234564a94996028283808080808080ff, 0xf500),
  (0x70a93234570a519a6028283808080808080ff, 0xaa8456001c1810605489b16303f48107a402391040e140807c10026090190840113204418008510028600982400899026090110a001424044181810605489a0f80203c81008510080a40fc0007a8003e1001e8206040c181840c0c080ca0806502004300010500041400106),
  (0x70a93234570a91996028283808080808080ff, 0x6504),
  (0x70a93234570a94936028283808080808080ff, 0x924a2d381449c0b2533035001632904d900b064058320263000e162600b120802e8202d408188600a032064220190481106004444008910081481f0800f410181840c0c080ca2006504004300010500041400106),
  (0x70a9324c562a931a6028283808080808080ff, 0x2228011110088880143000a1263e0061f0838b82123a829c0a00e041070202004300010500041400106),
  (0x70a9324c564a531a6028283808080808080ff, 0x12c142c0414022508168180454240d1ca002a0e818090228804600d0908604240030c024193000e0130600884400a18010148080a40204cc7c00c3e107150818a82006a821c0a00e041070202004300010500041400106),
  (0x70a9324c564a919c6028283808080808080ff, 0x6504),
  (0x70a9324c564a929a6028283808080808080ff, 0xd404),
  (0x70a9324c564a93196028283808080808080ff, 0xf1200),
  (0x70a9324c564a94966028283808080808080ff, 0x189820),
  (0x70a9324c564b119a6028283808080808080ff, 0xb504),
  (0x70a9324c564b15136028283808080808080ff, 0xb504),
  (0x70a9324c564c550e6028283808080808080ff, 0x44220220901104804842024111c4c006260470280381041c080800a240140c004300010500041400106),
  (0x70a9324c568a919a6028283808080808080ff, 0x6504),
  (0x70a9324c5709919a6028283808080808080ff, 0x4023020114054648400542808c80286190822ea044b5023440125008c0100491012300c218011320038c0220c00809800512010a20050c0110a1e9021d4c10fb40071f0030f841e6c00636080e050070208301090c08480c60806302004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x70a9324c570a91966028283808080808080ff, 0x6504),
  (0x70a9324c570a93136028283808080808080ff, 0x4048c0028910123000a2402348011a1000c33370026d41169504e4e800022480204c49d041c02408013020092102c800144820318700902004c00448840125008c080450019030082a4088500028900449011060a9431c142262608c022450e843968096020a3530436e041a742034c8241a8240c430064220190301106004444010260111431f0030f841c5c109c0a00e041070202004300010500041400106),
  (0x70a9324c570c918e6028283808080808080ff, 0x6904044280221400908802144010a11c4c006260470280381041c080800a240140c004300010500041400106),
  (0x70a93254362a531c6028283808080808080ff, 0x30504),
  (0x70a93254362a929c6028283808080808080ff, 0x30504),
  (0x70a93254362b119c6028283808080808080ff, 0x30504),
  (0x70a93254362b129a6028283808080808080ff, 0x30504),
  (0x70a93254362b13196028283808080808080ff, 0x30504),
  (0x70a93254362b14966028283808080808080ff, 0x30504),
  (0x70a93254362b15156028283808080808080ff, 0x30504),
  (0x70a93254364a529c6028283808080808080ff, 0x30504),
  (0x70a93254364b12996028283808080808080ff, 0x30504),
  (0x70a93254364b14956028283808080808080ff, 0x30504),
  (0x70a93254364c560d6028283808080808080ff, 0x30504),
  (0x70a93254368a519c6028283808080808080ff, 0x30504),
  (0x70a93254368a529a6028283808080808080ff, 0x30504),
  (0x70a93254368a53196028283808080808080ff, 0x30504),
  (0x70a93254368a92996028283808080808080ff, 0x30504),
  (0x70a93254368a94956028283808080808080ff, 0x30504),
  (0x70a93254368b11996028283808080808080ff, 0x30504),
  (0x70a93254368b14936028283808080808080ff, 0x30504),
  (0x70a93254368c548e6028283808080808080ff, 0x30504),
  (0x70a93254368c550d6028283808080808080ff, 0x30504),
  (0x70a93254368c948d6028283808080808080ff, 0x30504),
  (0x70a932543709519c6028283808080808080ff, 0x6302),
  (0x70a93254370992996028283808080808080ff, 0x30504),
  (0x70a93254370a52966028283808080808080ff, 0x30504),
  (0x70a93254370a53156028283808080808080ff, 0x30504),
  (0x70a93254370a92956028283808080808080ff, 0x30504),
  (0x70a93254370b11956028283808080808080ff, 0x30504),
  (0x70a93254370b12936028283808080808080ff, 0x30504),
  (0x70a93254370c528e6028283808080808080ff, 0x30504),
  (0x70a93254370c530d6028283808080808080ff, 0x30504),
  (0x70a93254370c928d6028283808080808080ff, 0x30504),
  (0x70a93254370d118d6028283808080808080ff, 0x30504),
  (0x70a93254562a531a6028283808080808080ff, 0x3c0c2004c010148080a40204c8f420ddc0071f0036740133a80c022804092010282f9040c3e1041104401430c5c1099d0444ea0a1e303004300010500041400106),
  (0x70a93254562a919c6028283808080808080ff, 0x6504),
  (0x70a93254562a929a6028283808080808080ff, 0x11140088880444400a18005093350019a200002890170101108402242c542062a081344109a202004300010500041400106),
  (0x70a93254562a93196028283808080808080ff, 0xf9800fc820420511f108133208344808cc808d1208004300010500041400106),
  (0x70a93254562a94966028283808080808080ff, 0x1980828406142028b3011008a2844f10c95416cc823800c8c4510244c08030980205270a0866030034e061018c2810c1002601d8200ed00045240170300b818061420102901904820505008c013049017030c0831008c02004c081240006181028210242008148088880102c044117c42040ca2006504004300010500041400106),
  (0x70a93254562b119a6028283808080808080ff, 0x14d0133020c18103016a05080a205422028488042891e043fa004bd08243c6060142413e029c060802860014240772003f80016a091e0438405171202007a08021440202c0170300cc18604182004c0806484f80ae109003f0200f4100ce082049000186081210205051e043c041400914900150102820442100850800a24014240441147a107ea0038f801804507d02061f0838d821004300010500041400106),
  (0x70a93254562b15136028283808080808080ff, 0x66410),
  (0x70a93254564a519c6028283808080808080ff, 0xd1208),
  (0x70a93254564a529a6028283808080808080ff, 0x4542020290089080b82406702002896482098741334183f8042b05031c2109f408132e089c0611254106040c081411258341a244201922004c000c300c42402a2208141017048421486040c020290120c804490800a806e800271001384009c101024202708040909008c0804500120c8110880143004412158820ac4040d504004300010500041400106),
  (0x70a93254564a53196028283808080808080ff, 0x17a80fc820420511f108117282e2a10315040d1208004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x70a93254564a92996028283808080808080ff, 0x28f0226008c100c92002a000a24400980018600e8482418490228400540040cb53043f3001c7c00837400198400cc108046008121020511f108104422011110044910f841c5c10f4c801a24100d504004300010500041400106),
  (0x70a93254564a94956028283808080808080ff, 0x91208),
  (0x70a93254564b11996028283808080808080ff, 0x1f5001),
  (0x70a93254564b14936028283808080808080ff, 0x9c20d05a88244830a012446e117a104a44c0989c12d4a08e240815880800a2460418302064cc40e266072b500c04141c06108dc22666102b108018848006180bd001024202f040118a039185bb008d990475210aa91850772002d50015a80067401024240228201180400980018601884800a242048408144040a080506401124014190221100224408824fb000fd0204ac4100b504004300010500041400106),
  (0x70a93254564c548e6028283808080808080ff, 0x61410),
  (0x70a93254564c550d6028283808080808080ff, 0x51208),
  (0x70a93254568a519a6028283808080808080ff, 0x188820),
  (0x70a93254568a91996028283808080808080ff, 0x6504),
  (0x70a93254568a94936028283808080808080ff, 0x188820),
  (0x70a932545709519a6028283808080808080ff, 0x6302),
  (0x70a93254570991996028283808080808080ff, 0xf6800fd02044090810288f8840b448200c60806302004300010500041400106),
  (0x70a93254570a51966028283808080808080ff, 0x42e11402e600c03200991606093d81036c09111e8281fc001da0003b040b5248300c8118480102c00b9800e830030986041828049181030403240611204418010148042840ec400762040228201180102829a049fa4011828186040c28049244833e81022370510248000c302050420484fc800fc42040ca0806502004300010500041400106),
  (0x70a93254570a53136028283808080808080ff, 0xf9004c202c01fc006041828049181030403240051203f804022804092010282f9040c3e1041106001122c5c109b90444ea0a17303004300010500041400106),
  (0x70a93254570a91956028283808080808080ff, 0x6504),
  (0x70a93254570a92936028283808080808080ff, 0x49504181060a01246040c100c90014480ba080cc20066200330104092005d04100c9181030a01249022204612013090082a4204900442801114000a240112404418402300076040cc108046000144840908102880814108124201181008c010242040a202050405d040621803211002864088300028901111004490011220112163e0061f0838b821004300010500041400106),
  (0x70a93254570b11936028283808080808080ff, 0x851004284021420089200448bf8003008a0fa040f32003190818c820004300010500041400106),
  (0x70a93254570c518e6028283808080808080ff, 0x61410),
  (0x70a93254570c918d6028283808080808080ff, 0x51208),
  (0x70a93254662a519c6028283808080808080ff, 0x14e0838405153810e0d8938084884051008930190a00030c201490368201b0906c093080466020a01da014e84127181c1b12701091080a201126032140006184029206d04036120d81261008c0768053a1049c60706c498405103b100c2860c102806909000c30403241008c00a16010148020700c032c840642028982030400980081c0071301a4241008c20149000c3065a0a0ec40064280300c80c8a00405203089034848006182019203089040230028580103802029028488080a401c4c36809836120201182618287c2083b10201141008c002029008510080a40a84406909000c30403240a8440308904023002858088420081c010148042840882278840345020e090070410282060c10300ca0806502004300010500041400106),
  (0x70a93254662a529a6028283808080808080ff, 0xba201038289622c1b1164380965411e9140b4c8248b832c5219231410c1030201184029281626e020a21014502c4dc04147c020d25418e409303382000c302011865611c45103008c815410802a218206019c080c42445e11380c102251008a880214c4d18104b1358a426892337090903cc0b11440c023218206019c09005440a848031090089200448401c44022a100144811045654110310940b1364188980828d4811fc82045a6060f302c45100c10300ce04802a200e2202a120110440224802029402282ca823650132304903cc0b114403070418206019c090054401c4405424000c300c425008a004411008920080a40142400a1862a10315040f1400788401c1200e082070404004300010500041400106),
  (0x70a93254662a53196028283808080808080ff, 0x204c020290048e0046842019206e800270901aa05080c2c04140c103201140800a801416008130080a401032f90401c1200e08207040406c200360801b0040d012004300010500041400106),
  (0x70a93254662a92996028283808080808080ff, 0x3e410267411081c2108349a4c12f0420718098c1c1004484e1412182060c103040324041520112100144802a48c10920804602251116606cb202001863048496084804c2487881800c31824240dd001820603540a101858082848016013090110840224204411001c60006190f103b280983cc081ba003040c06a8142030b0105004c240442100890802065008c0870a1e020a0082a4010324801601309002a49008c00442101114000618022420222263e0061f0838a840c54101c1200e082070404004300010500041400106),
  (0x70a93254662a94956028283808080808080ff, 0x189820),
  (0x70a93254662b11996028283808080808080ff, 0x30484920058088420018600850bc012780828480160101629a4054d01295881000c301a4240a84400a9219504c1e6058082804421008508020643040c0202c0040c900151f5001c7c00c3e10601141f4080c6c101c1200e082070404004300010500041400106),
  (0x70a93254662b14936028283808080808080ff, 0x244c118007009144044a20260921014410384081c14022810015004838b005982609210144802a2081c24022810015004838b10898c7417e010600512b340883a9021014410384081c12002a0090700a03204524024510032880624800a19402300080b00051202226008149a8c1230704b3208d9804e166072b102c0414000c32463040bc2005a8142460b1b0428da09081c1057036c430723182031a2040e10207040483807504018860443840bd0005a814203081228402052074242002a2166072b102c041478024f01090201920310c08871007a098e840c80620d11104438804c2c075100228a2101440b502c04240050c800a240444c01029351824ccc2188a2007520011130122840bc1005a8142028b01050048380541802a140138600914205a81200a88150a008a28840516020a18007004838012a200f0c00889804058c0414420288078600444c0202c0120e01228808944050190260900c4304029220149040230006192318205e1002d40a1230580828158c103a88016a040143200289011132101858082804514040230090701008c20149000c33e21038d821804604022800c4240ea400241c0189080061804c2c0804642030a0118004c2c012a153a103e21038d8210310902c44b0105009824048a10081480224801122075200120e00c4840030c0261604023210185008c00261600950a9d081f1081c6c10818848162258082804c12024508110840205200892022088805240030c2004c04023000a243040cfa0401c1200e082070404004300010500041400106),
  (0x70a93254664a52996028283808080808080ff, 0x2c09022090044900405202c09022090080a4022420081963e0061f0838b821239819c1200e082070404004300010500041400106),
  (0x70a93254664c548d6028283808080808080ff, 0x4842024110221101108804822010291c540062a0870480382081c10100061801212004300010500041400106),
  (0x70a93254668a51996028283808080808080ff, 0x188820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x70a93254670951996028283808080808080ff, 0x6302),
  (0x70a93254670a51956028283808080808080ff, 0x4d431046124b810a1f80217d0136a088cb41427a0bf8080076800806480c22408830020290085081d8804d431046124b810a1f80217d0136a088cb41427a0bf8080076800806480c22408830020290085081d881008c08045043e104e090070410282060c10300ca0806502004300010500041400106),
  (0x70a93254670a52936028283808080808080ff, 0x100c900144827a0a08c24008927200c12720809d0449c0603a1202011964093002895b10442e6076c013c9c020174100ba0820192046120044918007193804b2049e4e8012741046282c04141b024c1184801124080466a6087e41020dc208046040228008aa00051249c823000e0022440405236a08808531a641247303e441053a103d204366013a380983a1229c02493b000091600ec130105003b0223981f22082d80a230704b6208e4e80002244040520018601884802c700454400916004491800709380cc04146a6086dc0834e84069904a448a00c4240405201121008920805240030c2004c04023000a243040ccdc00811540080a400512008920220c31f0030f841c5c109c1200e082070404004300010500041400106),
  (0x70a93254670c518d6028283808080808080ff, 0x104248207081038228b041850486081841092080461c540062a0870480382081c10100061801212004300010500041400106),
  (0x70a932549629919c6028283808080808080ff, 0x3ea003990226260618103060825e580062c067060838301008822c6c10b44841a241050212182880c14100c60806302004300010500041400106),
  (0x70a932549629929a6028283808080808080ff, 0x5c0c00e220c10481145060418b8a08c68c0ca043001424030a246850c1d281808280112110b16601140800a8102421002618b018e1404290290188300448401424020267c40877204399821fa800fc82071f003f108104411636087150818a820182880c14100c61006302004300010500041400106),
  (0x70a93254962a53166028283808080808080ff, 0x80a40204c01c06022088080a40204c0081660e08060a2030504004300010500041400106),
  (0x70a93254962a92966028283808080808080ff, 0xa05045021230046181060cb8085021202222000c304ba0a3018210242040248409080445008049402282011818f8010442100890a1f0838a840c541002cc0860a2030504004300010500041400106),
  (0x70a93254962a93156028283808080808080ff, 0x189820),
  (0x70a93254962b11966028283808080808080ff, 0x140a08a0424e5808180c108121020125008a0fa040822108042850f841c6c1082cc0860a2030504004300010500041400106),
  (0x70a93254962b13136028283808080808080ff, 0xa05045021230046199020603042048408049140a08a04246008c00a191990206030420484080494023020114199821fb000fc42071f003f4081c7420822088022458b8203320802cc0860a2030504004300010500041400106),
  (0x70a932549649519c6028283808080808080ff, 0x6302),
  (0x70a93254964992996028283808080808080ff, 0x278278082800a9118103062245f3001ccc10c4608be81038f801f8840e2e087a7001d3200c6420022090020658c820182880c14100c61006302004300010500041400106),
  (0x70a93254964a52966028283808080808080ff, 0x189820),
  (0x70a93254964a53156028283808080808080ff, 0x2d09008d100468408844020290048a0080a40204cc7c00c3e1045ca0b8a840c541034482060a2030504004300010500041400106),
  (0x70a93254964a92956028283808080808080ff, 0x449002242011210048a002445d3200c1c1034482060a2030504004300010500041400106),
  (0x70a93254964b11956028283808080808080ff, 0x6040c3004618103060304100921820947e007ab000204840202c0085100061801222044124ba107ea0038f801804507d02061f0838d821ea90034482060a2030504004300010500041400106),
  (0x70a93254964b12936028283808080808080ff, 0x181030c01186040c180c10c1048409086008c18209081210201259b801eb40018106060305008a0102420402490015004838048a100650802458088240202c000c300448401124044226a6087ec003f1081c7c00fd02071d083d6200c5c1015882060a2030504004300010500041400106),
  (0x70a93254964c528e6028283808080808080ff, 0x61410),
  (0x70a93254964c530d6028283808080808080ff, 0x71410),
  (0x70a932549689519a6028283808080808080ff, 0x6302),
  (0x70a93254968991996028283808080808080ff, 0x188820),
  (0x70a93254968a51966028283808080808080ff, 0x188820),
  (0x70a93254968a53136028283808080808080ff, 0x188820),
  (0x70a93254968a91956028283808080808080ff, 0x6504),
  (0x70a93254968a92936028283808080808080ff, 0x188820),
  (0x70a93254968b11936028283808080808080ff, 0x188820),
  (0x70a93254968c518e6028283808080808080ff, 0x61410),
  (0x70a93254968c918d6028283808080808080ff, 0x188820),
  (0x70a93254970951966028283808080808080ff, 0x6302),
  (0x70a93254970991956028283808080808080ff, 0xee800f64083910407a411c7c00fe02058a6120610c0202643e105a242007b0003c8200a490110a00634000911636085a241050212182880c14100c60806302004300010500041400106),
  (0x70a93254970992936028283808080808080ff, 0x18f801),
  (0x70a9462c370b150e6028283808080808080ff, 0x7410),
  (0x70a94654358a531c6028283808080808080ff, 0x30504),
  (0x70a94654358a929c6028283808080808080ff, 0x30504),
  (0x70a94654368b148e6028283808080808080ff, 0x30504),
  (0x70a94654368b150d6028283808080808080ff, 0x30504),
  (0x70a94654370b128e6028283808080808080ff, 0x30504),
  (0x70a94654370b130d6028283808080808080ff, 0x30504),
  (0x70a94664554a531a6028283808080808080ff, 0x405204222021110028600142487c808374025f0032f40117a80c3e1045e822d02806810434080818a200c504004300010500041400106),
  (0x70a94664558a919a6028283808080808080ff, 0x6504),
  (0x70a94664564a948e6028283808080808080ff, 0x301051b4089f9040702882101885022280460340280a0445b408939181e90230801454082206212031090050640e9400282602211008889080c48405206cc0c1584430218c40260c4c20006180ed0006610033043010914082200b81014130110880444401029340a01a0410d02020328201904800a240140c004300010500041400106),
  (0x70a94664570a918e6028283808080808080ff, 0x6504),
  (0x70a94664a529919c6028283808080808080ff, 0x404c0402902014808098010383ca088c10601422569210709085b48067a4020610cd2904d28c0fd24013d401f88408f5045c24100e700052820294080c60806302004300010500041400106),
  (0x70a94664a529929a6028283808080808080ff, 0x8052020260089201ca8006144020260050c002849b5004de800de4044f28237d0019ea008f5407e21023d4110ea82f0a0800c61006302004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x70a94664a549519c6028283808080808080ff, 0x6302),
  (0x70a94664a54992996028283808080808080ff, 0x50210a801840620cc241200890b850805152004612402300209080152404228141490108a00404ca042101883309048c02280241600890802065f1021e8c10fcc007e210263303f1c0078c803850403c410709010f10100c61006302004300010500041400106),
  (0x70a94664a54a52966028283808080808080ff, 0x2c501122849f408187c20c02300209209143020f18c02300209082009820051004c89428185043258806300888020587c4113a3088085300c42402248e142002111072a0a617020099140230156093c28400338130088818824084440112401014be2043d1821f9800f8e007c6403f108171904f0a08018a200c504004300010500041400106),
  (0x70a94664a54a53156028283808080808080ff, 0x1c1820),
  (0x70a94664a589519a6028283808080808080ff, 0x6302),
  (0x70a94664a58991996028283808080808080ff, 0x1004c258615e03081b50328a09259414a22243040c9ca08ce48440c219ac209c5901d0cc0e1642749212da04204121078808e1210309097d020778101bd001f88408f10400c60806302004300010500041400106),
  (0x70a94664a58a51966028283808080808080ff, 0x6011110028980444400a2008167d020552c120fe001ea08880a48184240030cd4904aa5826ec00647303ba041d5840b72800a140c48a06300a0a3c18231430140640270c08014409c3004e060134c009064400a2008167d0206ec1023d41108242041240ac244014380099100613281045b940050a06304c1182418c02822005104064840130104900824214d4141cc800e3021820c030920184840224c0018603084836a0a0224c0610906d0368c6061350ddc8042c5020608303040c2b1818040b080144104908046002706040130014380402c008930026440184ca041143b10601180400a201126004c92011802009800816100288209201048429a8294cc141c6040030c06109021130080a40844c06109019140006180805802029018448080a402144fc800fc42040ca0806502004300010500041400106),
  (0x70a94664a58a53136028283808080808080ff, 0x11a2000c30148880a40c06109010148080a40204cdf000cf90042ea0a3a410004300010500041400106),
  (0x70a94664a58a91956028283808080808080ff, 0x6504),
  (0x70a94664a58a92936028283808080808080ff, 0x3c410),
  (0x70a94664a62a530e6028283808080808080ff, 0x31410),
  (0x70a94664a62a928e6028283808080808080ff, 0x31410),
  (0x70a94664a62a930d6028283808080808080ff, 0x148820),
  (0x70a94664a62b118e6028283808080808080ff, 0x31410),
  (0x70a94664a64a528e6028283808080808080ff, 0x31410),
  (0x70a94664a64a530d6028283808080808080ff, 0x8d10080a4040520102607d4043ca0a375001ba0862a10315040e120803b8001cc080061801212004300010500041400106),
  (0x70a94664a64a928d6028283808080808080ff, 0xe604400a20a0680c1c10401301019221d818c1031c7401c0a206150147101191c42f1600a00616020a12085807302a0411762087e4102a360960141033080190a00cc048046003301201180104900824200583002e040445000b810111100449002242e14103848200061801212004300010500041400106),
  (0x70a94664a64b118d6028283808080808080ff, 0x42880405852d0410ec0c0ee000760800b062921228520408c300542150208b48090052480112663a10534a0a531130202c2d5044a6606b54097094029582580504104840662402a10900150400a20824240228201180d113002924008933490403040c054211404c8080b10ec41ce410461110b4a09cc8210398147901634a09a4048a0411022110110480405818a8814c44c608303040cec41082248b01050052480112614cc0e34a0918444039815020880889808844010a200850800a254a840a54103848200061801212004300010500041400106),
  (0x70a94664a68a518e6028283808080808080ff, 0x31410),
  (0x70a94664a68a918d6028283808080808080ff, 0x6504),
  (0x70a94664a709518e6028283808080808080ff, 0x6302),
  (0x70a94664a709918d6028283808080808080ff, 0xc60801212004300010500041400106),
  (0x70a94a2c358a949c6028283808080808080ff, 0x30302),
  (0x70a94a2c370b148e6028283808080808080ff, 0x30302),
  (0x70a94a2c370b150d6028283808080808080ff, 0x30302),
  (0x70a94a54358a529c6028283808080808080ff, 0x30504),
  (0x70a94a54368b148d6028283808080808080ff, 0x30504),
  (0x70a94a54370b128d6028283808080808080ff, 0x7208),
  (0x70a94a64554a519c6028283808080808080ff, 0xa504),
  (0x70a94a64554a529a6028283808080808080ff, 0x10148108880844400a18005090d2a0b498201b1040d880818a200c504004300010500041400106),
  (0x70a94a64554a53196028283808080808080ff, 0xf9800fc820420511f1081e14102c482018a200c504004300010500041400106),
  (0x70a94a64558a519a6028283808080808080ff, 0xc242061090211300267041484481140c086000e300844c06109000c3002264011321e0282408a004498011320402c0f08081c6040030c06109021130080a4b92090b981fc4207e2043d18218f420821130184240645000186020160080a40611216a48821130044980030c20a4203990201141008c0e0c11b002328f00542822fc040c7a1060f40617303d40440f08080f205008c020a420812302051010282032a00f01407802407122071812408a0044980030c061090211300c8a008058010a2010148028480143087c208f08200ca0806502004300010500041400106),
  (0x70a94a64558a91996028283808080808080ff, 0x6504),
  (0x70a94a64558a94936028283808080808080ff, 0x1135031c1240e88081c6800a702c04140220e00f2800143200891028908144240c04c0620c031030180980a21200186028908144240c40c030a101904808889135031c1240e88081c6800a702c04140220e00f2800c4180402c000c30144240c04c032090050c80888801122010290e88200ca2006504004300010500041400106),
  (0x70a94a64562a948e6028283808080808080ff, 0x18286180848840510c08608096180828a22420852104819861430a00620280ca8104988a20074a001d84002e080205200b81068d0c040a431302936089354168984144c100760824292234a074e500001866229030109118433c00643050901d820c008c481112408a0801480a83026a828dd043310401a3430102906cc0d81099481820018662288301091980828405106cc0e10184e14802005262288330404017041898149b046068661a343a06180130c1214911a50300b82468c0e9ca014c504cc0602408a2101441018ca628201d8400e43144484a2602502113114403021800186602120caa0ae142026a828294881406540824262c202a140044b126491001866228823c1829022884051085240401300030c20052115494366074082405291005c08040a40e94004524040a08c2940214841810c0089601406401612200520081484292008a480814140228201180020520282618509062824902280d1a1d3a1028886008a4800b810160b01d28180828a04120130900a0980884201029022088040a4044440328201904800a240140c004300010500041400106),
  (0x70a94a64564a948d6028283808080808080ff, 0x31208),
  (0x70a94a64570a518e6028283808080808080ff, 0xca040140c004300010500041400106),
  (0x70a94a64570a918d6028283808080808080ff, 0x6504),
  (0x70a94a64a529519c6028283808080808080ff, 0x6302),
  (0x70a94a64a52992996028283808080808080ff, 0x10130100a401032e24101454100c61006302004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x70a94a64a54a52956028283808080808080ff, 0x112400890804484012280091160e08018a200c504004300010500041400106),
  (0x70a94a64a58951996028283808080808080ff, 0x6302),
  (0x70a94a64a58a51956028283808080808080ff, 0x838734113382899e020a0110705043029382cb60407cc000224c001860f18401ce011624387520c5890f5a401a920807f0043f0040449820098001865020925a12043d05fc04003f4002c18410192082480412123d0823d411a822255810b87040c002c5090c0054e0a08480112c0038c000c30108990f203876208406484013010490082420399001c6040224c00186030848108980c242a822255810b87040c002c5090c0054e0a08480c218061090044b000e300030c0612401684a810491e2411e9088f1840a08480844c06124030848044983041804616041240110703041804226030920044980030c011260802600061803b02080c90583081b060400a4082425020923d0831e241e4c1085cc0ca08480c24200914004888044980c212042260c1060608181019280450041242011810f2038762083604a01180104840b0c10802601cc800e3021820c020160044980030c061090211301849001222020290309400061808058009110101480c22404052010a243e1040ca0806502004300010500041400106),
  (0x70a94a64a58a52936028283808080808080ff, 0x51504),
  (0x70a94a64a62a528e6028283808080808080ff, 0x31410),
  (0x70a94a64a62a530d6028283808080808080ff, 0x8d10080a4040520102640228020921f20801ba800dd04011045c282003b8001cc080061801212004300010500041400106),
  (0x70a94a64a62a928d6028283808080808080ff, 0x55014191c4388a20055042270c68104999013c11413c1041e01083d411109440802603aa225c504910e1993030060a4c1628a04226440cf10444f0404509141410c0a0849121c3874a0c3850f010500a84818b0472308689809080c251b0495301201180f048000b0602210802e040445000b810111100449002242c542062a0800061801212004300010500041400106),
  (0x70a94a64a62b118d6028283808080808080ff, 0x64898a92122912414a10218a886020a0150880524801126001449926420224c29a82b24c840e890052488742494b4101520924848c04246020a3906400d032022263810a1424503741003a88008932a4a0940824e489082a110a6a0ad1320028293928254b41152504c4510492140688a005248a508149212149091489206001602a11060818101920824809032201180c002c054220c10302032410490400547a20854905037410524245224829420407510c041401d82062a20005120202c3c02202032410490600463000b284305248485242414d4140a4913505100b060d1140a0848104840449242030a011800fc04108490c10302032408924840610903420118010490200520c544281048005120202c0085080428804c2c02829001448080b00524829a82805c136a022b5411a44903000b29420580828a04120221080428408822a542052a0800061801212004300010500041400106),
  (0x70a94a64a64a528d6028283808080808080ff, 0x7202),
  (0x70a94a64a68a518d6028283808080808080ff, 0x188820),
  (0x70a94a64a709518d6028283808080808080ff, 0x6302),
  (0x70c3522c358a8e1a6028283808080808080ff, 0x30302),
  (0x70c3522c370a8e0e6028283808080808080ff, 0x30302),
  (0x70c3522c370b0d0e6028283808080808080ff, 0x30302),
  (0x70c3525435894e1a6028283808080808080ff, 0x30504),
  (0x70c3525435898e196028283808080808080ff, 0x30504),
  (0x70c35254358a4e166028283808080808080ff, 0x30504),
  (0x70c35254358a8e156028283808080808080ff, 0x30504),
  (0x70c35254362b0e0e6028283808080808080ff, 0x30504),
  (0x70c35254364b0e0d6028283808080808080ff, 0x30504),
  (0x70c35254368a4e0e6028283808080808080ff, 0x30504),
  (0x70c35254368a8e0d6028283808080808080ff, 0x30504),
  (0x70c35254368b0c8e6028283808080808080ff, 0x30504),
  (0x70c35254368b0d0d6028283808080808080ff, 0x30504),
  (0x70c3525437094e0e6028283808080808080ff, 0x30504),
  (0x70c3525437098e0d6028283808080808080ff, 0x30504),
  (0x70c35254370b0a8e6028283808080808080ff, 0x30504),
  (0x70c35254370b0b0d6028283808080808080ff, 0x30504),
  (0x70c35254370d070d6028283808080808080ff, 0x30504),
  (0x70c352645548ce1a6028283808080808080ff, 0xc504),
  (0x70c3526455498d196028283808080808080ff, 0x1ea403f40817a104fc480020511f10804a1811c482006a2003504004300010500041400106),
  (0x70c35264554a4d166028283808080808080ff, 0x405204222021110048600242415a82ad080818a200c504004300010500041400106),
  (0x70c35264558a8d136028283808080808080ff, 0x3504),
  (0x70c35264562a8d0e6028283808080808080ff, 0x188840),
  (0x70c35264564a4d0e6028283808080808080ff, 0x1ac4410728160208a8105006c12054180291100906404542044220090c3588820e502c04115020a00d8240a4440241900909011088040525a10103941000a240140c004300010500041400106),
  (0x70c35264564a8c8e6028283808080808080ff, 0x400611002a004a44800c2200540080cb9d002f3201e5410fc88020118010288f9040022110088898e8403910403941000a240140c004300010500041400106),
  (0x70c35264564a8d0d6028283808080808080ff, 0xe404),
  (0x70c352645708cd0e6028283808080808080ff, 0x94302),
  (0x70c35264570a898e6028283808080808080ff, 0x6b2106d10418e802180493428231c8040e5020720914829120484800c2064227402082050506492029a4014d0a1016050228481211002a10018410282c04210090c8a461052302b40180c4c200061820098308160c0248190880504c2905201ec13a0104053422811424090880150800c208141602108042480212210a4854928581490502284812461920ba01041028220054740208a41489024218049040a0b0108402124028266b2107e41022149080450402301a141030218064220058490018405058081410802600f2182149003c86084230604241018c1004c40230020511008a078904da208062610024320018600848a810500212406218039048188600c844010920090c808888044500368200849011061ce801e5410e3a10000a240140c004300010500041400106),
  (0x70c35264a4a8ce1a6028283808080808080ff, 0xc302),
  (0x70c35264a4c8ce196028283808080808080ff, 0x17b001fc040988223e2102632103190400c848186080c302004300010500041400106),
  (0x70c35264a4c94d196028283808080808080ff, 0x76900fe020420909f108176104f96003ca401c484006184030c0806a2003504004300010500041400106),
  (0x70c35264a528ce166028283808080808080ff, 0x9c10219a04031410068180c502004300010500041400106),
  (0x70c35264a5294d166028283808080808080ff, 0x15840433404004300010500041400106),
  (0x70c35264a5298c966028283808080808080ff, 0x2ee003f4081804607c82071508145820004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x70c35264a5298d156028283808080808080ff, 0x2b1c0158c800c7400121851e0847c82201228729048794151a607c1820004300010500041400106),
  (0x70c35264a5298e136028283808080808080ff, 0x10fc01e2d0003f8003f8039d1014ea8087d4053a603008a0082487d02071b08201122a3c108f90443aa0a8d303004300010500041400106),
  (0x70c35264a548ce156028283808080808080ff, 0xc504),
  (0x70c35264a5494c966028283808080808080ff, 0x3b50131b1000dc801088804248c7420d1e08476822672090da82f9a003cc401c4840004300010500041400106),
  (0x70c35264a5494d156028283808080808080ff, 0x1c5800),
  (0x70c35264a5494e136028283808080808080ff, 0x1002a006c45808423104420030808484c53024006100144a87843008c0629810014490018410490082421c90425c0928c943b3104016c0b0108540828d60a0a61410e482003624310140048b0108a00030c02121004490108898f801a7c00e361068f043c4840004300010500041400106),
  (0x70c35264a5498c956028283808080808080ff, 0xa3c10fd020482511008c0200547c820402450e520951981f8e003c6401c18201e20818c8087880863208004300010500041400106),
  (0x70c35264a54a4b156028283808080808080ff, 0x316048062480202c4c0c21c8220841180c4121004c0120c804058802c820944216c0c4013163821192122705014a606e52085212400c49004058941821820c200b200b42404d220212c00c49004058048320142603104900185008c001426402301001842009808248041210080a4084440101600488b830409c500062880314100661003302004300010500041400106),
  (0x70c35264a588cc966028283808080808080ff, 0x17b001),
  (0x70c35264a588cd156028283808080808080ff, 0x209201048446720a7190128a8094504063220090c00061802424ce420dec004d64138f801a7c00d020a201140400a8fc040e3610697043e9800f49000048a1d2411c1820004300010500041400106),
  (0x70c35264a588ce136028283808080808080ff, 0x4144020a10105080224801122fd000a1060a01141f8081a54101aa0200b209858020018661440ad401185840004300010500041400106),
  (0x70c35264a5894d136028283808080808080ff, 0x3504),
  (0x70c35264a5898c936028283808080808080ff, 0x1fa001),
  (0x70c35264a58a4b136028283808080808080ff, 0xa13009064800c20824250212300144200983510c830860100b00ac0c00a1902b03040130801c41004c0201600286400512056060120c815848801c44006160028900388200980402c0050c800a24080580241902b030d5413538214a981de802002864200980028902113008a88048321004c00a131001842029208248041211584100310c350260c90c0a628a535043510c830860100b0801c41004c0090e00645008058018860050c800a24800c210149744216b600b7a0041004c02113008a840405205622100a8840130048320142620030a8744004544354066560092a6077a0109d20865440a8744001432c00515e801128a0400512392021c8030805442029208248041210040580ac24082480080b100389008c0400614022800405801122fe0008f9047f4003f8081561080308480660803302004300010500041400106),
  (0x70c35264a58a8a936028283808080808080ff, 0x3302),
  (0x70c35264a628ce0e6028283808080808080ff, 0x31410),
  (0x70c35264a6294d0e6028283808080808080ff, 0x31410),
  (0x70c35264a6298c8e6028283808080808080ff, 0x31410),
  (0x70c35264a6298d0d6028283808080808080ff, 0x188840),
  (0x70c35264a62a4b0e6028283808080808080ff, 0x31410),
  (0x70c35264a62a8a8e6028283808080808080ff, 0x31410),
  (0x70c35264a62a8b0d6028283808080808080ff, 0x188840),
  (0x70c35264a62b098e6028283808080808080ff, 0x31410),
  (0x70c35264a648ce0d6028283808080808080ff, 0x63208),
  (0x70c35264a6494c8e6028283808080808080ff, 0x31410),
  (0x70c35264a6494d0d6028283808080808080ff, 0x5020a080151c02a080450402280209201048446981fb0806ca4100ac200462800b143894000170200289469012340480544c06191014160066443040ca041402b40bd84027241062981d948201584008c5005222005c0800a251a404e240131280b010854a2250462800b1438940001702002894690123404872404c042102209004848088448d0120151301864405058019910c1032810500ad02f61009c90418a607652080561002314014888017020028946901389004c4a020442201092008485c4840529042948080061801212004300010500041400106),
  (0x70c35264a6498c8d6028283808080808080ff, 0x3e8102400a8f9040f2a085ca4134c840a641018c8200061801212004300010500041400106),
  (0x70c35264a64a4a8e6028283808080808080ff, 0x31410),
  (0x70c35264a64a4b0d6028283808080808080ff, 0x14a820),
  (0x70c35264a64a8a8d6028283808080808080ff, 0x63208),
  (0x70c35264a64b098d6028283808080808080ff, 0x849004244400a8c10c129480b14204212821084906d41402e0883b03c44a0294808152400a904054815020a3f8003f5001ed400fc8207b4103ce8017a900fd0207990838a840c54102948200061801212004300010500041400106),
  (0x70c35264a64c470d6028283808080808080ff, 0x32410),
  (0x70c35264a688cc8e6028283808080808080ff, 0x31410),
  (0x70c35264a688cd0d6028283808080808080ff, 0x148820),
  (0x70c35264a68a498e6028283808080808080ff, 0x31410),
  (0x70c35264a68a898d6028283808080808080ff, 0x148820),
  (0x70c35264a708ca8e6028283808080808080ff, 0x31410),
  (0x70c35264a708cb0d6028283808080808080ff, 0x17a004ad0122106093a02694112a7410de8082b5040dd0030560660208a85019848444a0890c54400d4180284c0028901ac101106004144010165ec005f2022b94117d8009ed0047e802953023d8049ac8243ea03f80811da0885d4140061801212004300010500041400106),
  (0x70c35264a709498e6028283808080808080ff, 0x31410),
  (0x70c35264a709898d6028283808080808080ff, 0x1ce801),
  (0x70c3622c35898e1a6028283808080808080ff, 0x30302),
  (0x70c3622c358a8e166028283808080808080ff, 0x30302),
  (0x70c3622c364b0e0e6028283808080808080ff, 0x30302),
  (0x70c3622c368a8e0e6028283808080808080ff, 0x30302),
  (0x70c3622c368b0d0e6028283808080808080ff, 0x30302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x70c3622c37098e0e6028283808080808080ff, 0x30302),
  (0x70c3622c370b0b0e6028283808080808080ff, 0x30302),
  (0x70c3625435894e166028283808080808080ff, 0x30504),
  (0x70c3625435898e156028283808080808080ff, 0x30504),
  (0x70c3625436894e0e6028283808080808080ff, 0x30504),
  (0x70c3625436898e0d6028283808080808080ff, 0x30504),
  (0x70c36254368b0a8e6028283808080808080ff, 0x30504),
  (0x70c36254368b0b0d6028283808080808080ff, 0x30504),
  (0x70c3626454c8ce1a6028283808080808080ff, 0x63410),
  (0x70c3626455298d166028283808080808080ff, 0x26500030c042a20220c80b08808052012180040b008099c884031a022e08092860463410004300010500041400106),
  (0x70c362645548ce166028283808080808080ff, 0xc504),
  (0x70c3626455494d166028283808080808080ff, 0x94202),
  (0x70c3626455498c966028283808080808080ff, 0xd6024831030108a00404c010190080c80205973021a9c10dec007d4022ea411e5c00dae006d68034b82135a08fc82038504094302004300010500041400106),
  (0x70c3626455498d156028283808080808080ff, 0x108a008444042220090c00061801222012127d40076a402b53015a904fc42029504094302004300010500041400106),
  (0x70c3626455498e136028283808080808080ff, 0x102a40590ca0418000c30102a4084500101c055435204840242c021a4000c30040700815204228010130086900404c02c86000c30040700e80c46c82da904013a0940830002890310316a603ac14102c86302149286106240c28119602108604243050c4812100d8a006a18022320018602054818818084440101c0101300224401124d6420831030102a40845000289004490c40618f801a7c00e361069704294302004300010500041400106),
  (0x70c362645588cd166028283808080808080ff, 0x94302),
  (0x70c3626455898d136028283808080808080ff, 0x3504),
  (0x70c36264558a8b136028283808080808080ff, 0xd8198082200a19031120188300c40c018860044880621808058808e2604608028640051240061040a0826308801c48046054c28426308400b0022220044880405953821bf000fb0045d8822b8210e3c00fc42069f003cc841a3c10dba002dc8006e410fc0402e08200660803302004300010500041400106),
  (0x70c3626456298d0e6028283808080808080ff, 0x188840),
  (0x70c36264562a8b0e6028283808080808080ff, 0x188840),
  (0x70c362645648ce0e6028283808080808080ff, 0x63410),
  (0x70c3626456494d0e6028283808080808080ff, 0x94202),
  (0x70c3626456498c8e6028283808080808080ff, 0x7d02050018402852e64209d48249aa0bc2810614090220908016002852804504102b100185808420601602209004065f2080e1410250c0800a240140c004300010500041400106),
  (0x70c3626456498d0d6028283808080808080ff, 0x31208),
  (0x70c36264564a4b0e6028283808080808080ff, 0x1d2181200580120c8080a588144a041872a087e8101c48026240902211389080634045a10118d04000a240140c004300010500041400106),
  (0x70c36264564a8a8e6028283808080808080ff, 0xc1520420310604300030c8405260a80a909404c484c150142029002e09ec08139b00005c1002c25105a5c44a0620510a4a44902487224890129042920800c20152402fc00421181018c00b09101290e4420302128c0960c4c20042580030c1004c632907c8123c0812c04214202908016003432029a2005c1000618c2a1248124240908e68218894008ac21012900549008c30840525020c100388400b00642800d4880a688801c4202d12c8c0e10149f008200b82000c30e4404404a43805119684462218801c4045a4348c0e10149f220039104085210e4404404a418906200308054901028208144040a2020505008a046521c202910018402a428045023290e1014802a4280450040a202050580842481210088a004445008a080450040a20205049330399904fc88000445192208c910152308019820017040018624a80ab005a20098a60421c80606241801704015215480b4e405002228f9004240908e44101018c044a10802629810892a024812140230020510800c201521000c309aa0b48424c0421032140088a004444c61228c0862b4242d2303a9091f32403982080c850c40a25020c002e080884402222000c300444408824fa040f3a00795043f2080a642053208000a240140c004300010500041400106),
  (0x70c36264564a8b0d6028283808080808080ff, 0x31208),
  (0x70c36264564b098e6028283808080808080ff, 0x36848205109258308ac2333044da821f480084052402280801606483030a18290848150441028804c1c085210c903060038e90c0b33044da821080a4804501002c0090703130872a08e225031420940830c40a25020c0150440884404412620512810600a8220442200848804249f2081e7400f32107e81018a840c54102d082000a240140c004300010500041400106),
  (0x70c362645688cd0e6028283808080808080ff, 0x63410),
  (0x70c36264568a898e6028283808080808080ff, 0x1ce801),
  (0x70c362645708cb0e6028283808080808080ff, 0x148820),
  (0x70c362645709898e6028283808080808080ff, 0x148820),
  (0x70c36264a4a8ce166028283808080808080ff, 0xc302),
  (0x70c36264a4c8ce156028283808080808080ff, 0x72410),
  (0x70c36264a4c94c966028283808080808080ff, 0x4c901009804248010190080c802059f201179208fcc006e6803f2081e14101c5040186100c302004300010500041400106),
  (0x70c36264a4c94d156028283808080808080ff, 0x52410),
  (0x70c36264a4c94e136028283808080808080ff, 0x72410),
  (0x70c36264a5298b156028283808080808080ff, 0x48a0024449c340de020e721077a003cd80193904e364040f600ad301fc040e361051a607e9800e44201c90400661003302004300010500041400106),
  (0x70c36264a5494b156028283808080808080ff, 0x4248021210080b002445f80117c208fe8007f01037a400c2c201c90400661003302004300010500041400106),
  (0x70c36264a588cb156028283808080808080ff, 0x63600c050983040c28218600288062480844c400610412108016000512020a2270920e41103008c2821860028820908400b000289020160024456b0090402c478114084980320c082421002c0082880122201016672106f6003f80117c208e3e0069f003008a0fc040e36106970437a400f4c001c90400661003302004300010500041400106),
  (0x70c36264a5894b136028283808080808080ff, 0x105300849001122c08c10050c8100b00414c0212440471005099808220422601053008490800c2002897c420497842801c42821840230036a0b4b8213ca08c586160e309160c52821801e8800e2880844c020a640230100185160c52821801e8800e2880844c020a6402300084900424217304a10a0800a24400b0020a600c8a08016010484008910080b3f0022f8411561087e8007f01037a400561041c90400660803302004300010500041400106),
  (0x70c36264a5898a936028283808080808080ff, 0x3302),
  (0x70c36264a6294b0e6028283808080808080ff, 0x31410),
  (0x70c36264a6298a8e6028283808080808080ff, 0x31410),
  (0x70c36264a6298b0d6028283808080808080ff, 0x188840)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x70c36264a6494a8e6028283808080808080ff, 0x31410),
  (0x70c36264a6494b0d6028283808080808080ff, 0xe5410b020ca810618082204422008c900464404248a7410838c12101885043004618402300209094e8210718242031011861080c4046184023020114050430182063c504581065f2081991428412108016140830044220080b14a41072404529011c90400061801212004300010500041400106),
  (0x70c36264a6498a8d6028283808080808080ff, 0x1a4a4104618005c114248463202318094988341c60940830c042102209008689a4a4104618005c114248463202318094988341c60940830c042102209008099ce801539808088a395042a720943981e3a1000061801212004300010500041400106),
  (0x70c36264a688ca8e6028283808080808080ff, 0x31410),
  (0x70c36264a688cb0d6028283808080808080ff, 0x8d243021263a40c30908809832a0418022888046440424c011920bc8251a6060e20c64c18084a2002e04200980028952b0821019180822420621410c2011805208c308190c02302fa034b82142d81d020c042510c98308406460208908188504301094440230201140f1411f90409002c004058c0832c24225020c00d6089590378809a54c08a3827008c05082c0c5048601182128800b8108026000a243040c359049dd005e2822af201d64208d9414e48080202c17904da2080040580492279840a003090e6078e8404a2823c4244e48082109208248041210110908d2430710660210809244023240442401050804058041440ba829c90400061801212004300010500041400106),
  (0x70c36264a689498e6028283808080808080ff, 0x31410),
  (0x70c36264a689898d6028283808080808080ff, 0x88b2810610660d07b04005c082da0a06b0465c01b2c80c1c419808424b482b0214a810a006b0460ca1fa4100a4a09680285a8a00088b15a48380842010920101339d003ac84157900a5d4052e6028f3010441472a0855a4121750543981e3a1000061801212004300010500041400106)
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
  if !((decide (p6.countP (fun m => ([84, 100, 88, 104] : List Nat).elem m) = 1) && decide (1 ≤ p6.countP (fun m => ([69, 74] : List Nat).elem m)))) then true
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
private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have hSm : p6.countP (fun m => ([69, 74] : List Nat).elem m) = (T ∩ ({{0,2,6},{1,3,6}} : Finset (Finset (Fin 7)))).card :=
    countP_inList hnd6 hlt6 h6_pool [69, 74] {{0,2,6},{1,3,6}} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hchild : (decide (p6.countP (fun m => ([84, 100, 88, 104] : List Nat).elem m) = 1) && decide (1 ≤ p6.countP (fun m => ([69, 74] : List Nat).elem m))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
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

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 :=
  R38Unit21Proof.solve_all
