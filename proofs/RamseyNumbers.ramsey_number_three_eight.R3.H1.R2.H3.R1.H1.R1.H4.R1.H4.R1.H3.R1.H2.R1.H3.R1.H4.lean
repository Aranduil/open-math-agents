import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
  (0x61a54664564b151c6028283808080808080ff, 0xc9521010a96381161d0864b823644114b811542850e3411a1c099c48081a81867411e52803294101d0914084202c140014480b03005a120320600854802858005124c292cd08401484843a1303026016848028585022200289502109b28420f40402c180048c8148489a505389080040e2a14040030c07a020109480061804058002890050b0048a00244407a020109480061804058002890050b011048024500442272240391041342083890403f0001f0800f410004300010500041400106),
  (0x61a54664568b151a6028283808080808080ff, 0x1228009110048880143000a127e080420505f8081be10056080a684100f840004300010500041400106),
  (0x61a54664570a931c6028283808080808080ff, 0xaf400),
  (0x61a54664570b131a6028283808080808080ff, 0x6d031e04826025100f05140822032220220c004098a102c07c044bd007812054084274c10cb910400a252e8417885003e0200f01800512a04211402a2204841028886229880263013080f820a045001911011060800a40028943114c40131001c45084601e0a28104406444044182840b3812054084274c10cb91041f01000512102467c820420511000c2032241b40c781209809440641400144942819c0902a0421502089d30426503964c906025110721b5430326819f02412810854082251c060320a000a24a140c6009103e0800c88808830010260050c002848a350555a02022140110600780c97a00b40c081e80800512032064d08095e801342088918103f0001f0800f410004300010500041400106),
  (0x61a54664570b15166028283808080808080ff, 0x8144040a0a20484d10a050a50502300006182009800289502109d28432e41155a104b8147e2102d118040846040a2200184af4009a104344c00a26040fc00044280091401f0800f410004300010500041400106),
  (0x61a54664570c960e6028283808080808080ff, 0x44280220c389201c48209910403d04000a240140c004300010500041400106),
  (0x61a54664570d150e6028283808080808080ff, 0x1e2a00f142068a903454101e0a00c058ea48054280a20484302185a904a0f41681085c09020561002b010110a0048480122863a10799042af40055a0855080800a240140c004300010500041400106),
  (0x61a54664662b151c6028283808080808080ff, 0x127811cd082ac941534a0ab880d1b20209584d3301a066124d086f60c02b06040da0848a121808c8a06440da0805291140ca00cc2404252880a6340c21a0218f3401870a1816120084a4024449a904e4941526a0b9210d02c18490849620180d2125ba0001f0400061805818e448000144962811c81021b2085221029104148802004300010500041400106),
  (0x61a54664664b149c6028283808080808080ff, 0x247025c810431c090370201a819c8102931012c5041628103040c002890160600f4200030c0102902211391201c8820004300010500041400106),
  (0x61a54664668a949c6028283808080808080ff, 0x6704143a21a06412a51818c124000618c01824aa82b00608609201008c1e904af4021fa002f92013d900ac5203f0102792095ea005ac8000ca2006504004300010500041400106),
  (0x61a54664668b149a6028283808080808080ff, 0x1a818005120018648884a04124200980804650220a8104408848044140f4827f2003f82019f100fe02067841362303b71005a880a4c404b1404004300010500041400106),
  (0x61a54664668b15196028283808080808080ff, 0xa0441080a480061800512800610c1220048883040c93a08d0604840131408820804672e0071f003e920174c10cf81063d0833d20197900fe02061f08208828e4c10cf0826da40036410004300010500041400106),
  (0x61a54664670a531c6028283808080808080ff, 0x81c010148080a40204c57a008bd045768014c840004300010500041400106),
  (0x61a54664670a929c6028283808080808080ff, 0x6849304c1403211200184088500081c30068180248e942164e10bc580000a24b1408600c12400b002070400a280061080a49e2c00304901004c00144922818c01824aa82840231d2842c0124b5021022140088a00444434a098c121000a24b1408600c230060820118b1404a958000144a0018542a0206610033100198080cc1087460dc8a05629018e841e91800bd0459b04209828a7401d3840e8c60637209a1501032110088880030cca482822140088a0c01220081c0bd0446e033ca10364a81d28c0c5e033b400d9b1044d8031da80312308ca282ac501000a243040cb51012850a0088a1c0940b502174a402a5600378091b904d3a104130514084201121008922e64037230139904af50015a82112302004300010500041400106),
  (0x61a54664670b119c6028283808080808080ff, 0xe148000144962811c2102891810361001b0400d810004300010500041400106),
  (0x61a54664670b129a6028283808080808080ff, 0x1905c10202c00144808899000c2480161002892aa0abd40056a0830060b20b82c018218248080a4813048062181004c01016000a240444c80061080a48080b1000c21004c001448801441008c68c82d0208b81208e982160a821808c81288808c4404c12000c312324a0444c800610c122000a24d982168c12ac5200609200444c8006110028800a24c0124a4049448c12d4104800a404a28000c3013048088500441830060bf01023e2094ca828f50413a8096a202294a22c5041a0608c0944890a2305410c0464062180202c14a51162820c09440202c00853244425c090460a821808c800618e98210441825813644424b52091b904a554165282794445b51012f50015a820954446009100144808898022480112124649408899000c218244001449b3042d182558a400c124008899000c2200510014498024948092891825a8209001480030cb5101025140130480885000a120050c2ec403623039310449880a24604b1404004300010500041400106),
  (0x61a54664670b13196028283808080808080ff, 0x4b504724a0b366009b10452608000a2436408004300010500041400106),
  (0x61a54664670b14966028283808080808080ff, 0x3a808c0c491809440642400613381204e982191109144c2000618c0122600c1100288801441008ce04813a6085802440883000816588c0e950812620258a02344c01a22089100c004300010500041400106),
  (0x61a54664670b15156028283808080808080ff, 0x885004418746403d300375201b8980fc420402451c98219a9048d9041a260051302004300010500041400106),
  (0x61a54664670c560e6028283808080808080ff, 0x2214011061c4900e2081512102890414480218a080c403000a240140c004300010500041400106),
  (0x61a54664670c960d6028283808080808080ff, 0x110a0088300441801211009049ec801b9900dc4c06a2607c4900e241048c8200061801212004300010500041400106),
  (0x61a54664670d148e6028283808080808080ff, 0xa044108026009050400a28006130060ba92009484404418080a480061820098080465022088014404848010297f00079d003f4201bb100fd02079904362303b74005b8802cc4054a84018a080c403000a240140c004300010500041400106),
  (0x61a54664670d150d6028283808080808080ff, 0x175201),
  (0x61a54664964b131c6028283808080808080ff, 0x47044ce24100f41007a040160a00c8180051202c0c000c3268420c0124044127204100b031a220dc40a21c4822200a4512223091403a142810840582802c0c008d10110880204c50a064d08080c81800512e408103e0200061871210e44807220801f8000f840004300010500041400106),
  (0x61a54664968a931c6028283808080808080ff, 0x3054a228284a1428880291c4822810840640c044142ac827a060770303bc1011c48081f00807c04001860c08494e8080204cc7c00add004088a18e8415aa08abe0015e8000f840004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x61a54664968b131a6028283808080808080ff, 0x3e0201903228484302189a1080c084800619c0902688813a40a65c4830ea4117904d02108110511054203206450908046842f20960092502108110500405888029019140028480204c97104b4540122a080f840004300010500041400106),
  (0x61a54664968b15166028283808080808080ff, 0x97420ba60855f000a35059a1080c08480061883d0503e08624432684200c85003e08000c30080b0a350507e00001449428180f810064285228081f00807c0457c002bd0015e0100030c1810929d01268405c090250a14285033812046922951a82f40c0f0128534210682813004894281830212001861b48268108540822044140040b0110910c34903a120350300586002152078060c0848114840425200186300492810854082204c120321401109004058012280040b0048880f840004300010500041400106),
  (0x61a54664968c960e6028283808080808080ff, 0x20038804c500261861061264410302182a981f3280291501c4880108460402499b042ab00ce208103d0101e01873211991040c0860a54240f044a4501012110098a002058c20a23120881d8800c04c045114c8900a006404844a0421710412644203161018109000c338820850032026184c8842644103161018109000c301109008828e248071208000a240140c004300010500041400106),
  (0x61a54664970b13166028283808080808080ff, 0x1c060220c0080b00204cc04c2001448409193420207c1050220a81085408221004c0300e00c8300640c01c060220c0040980102cfc040abd0001f8000f840004300010500041400106),
  (0x61a54664970d130e6028283808080808080ff, 0x1c09801004c2bc02281085c0902e04c00802610014808c240242400813009051fc001d7800f3a0075d002bb401fc0408221431d083cc8215ca08abd00000a240140c004300010500041400106),
  (0x61a54664a62b131c6028283808080808080ff, 0x24c610c0328c44221b08498305b2405258a0200a0b00f0180da10069093260a4c24500585002c14010948084a40204c001860160600f810005125ba00722403902043641058a085221029104148802004300010500041400106),
  (0x61a54664a64b129c6028283808080808080ff, 0x370401b81102282600c23006082032540882a04410412116281005828002890160600061942a0252306c988087a82158112033060230c314609c230293028016140024652624050a062850a330a08b140800289000c3285405c810402c180221100207008824e44807220824c410b1410004300010500041400106),
  (0x61a54664a68a531c6028283808080808080ff, 0x20700405202029008130ea4226d21055904add004ea8226f2011ba088bc826da400b1410004300010500041400106),
  (0x61a54664a68a929c6028283808080808080ff, 0x612225682400e14b1920b145040682632648781240d0520874a08bc0655a8100051257804f0240aa52060a22858a04702409a0a416a30131b089ac841d64032e841002893258865c0922f04970b102530112908871610001860bc824ea822d0504682820111400061804444b5900022120044906b208a550052a10294404b1410004300010500041400106),
  (0x61a54664a68b119c6028283808080808080ff, 0x2c3212068300610190a0005120824240030804284240c8600d03a6087e0303c2180482122a04b40428461212120682410918024820098009190b422281045c2104301192842312211940842a04110048c804288800a4a9181c4940bf0103ca300a518103604000a2410484a0441708408006194290258a080361001b0400d808004300010500041400106),
  (0x61a54664a68b129a6028283808080808080ff, 0x91404),
  (0x61a54664a68b13196028283808080808080ff, 0x135411811c2300610401300030c309090c023000a2436408e8c8070240bd3003e9201f9040cbc807e220210484f88408220a3930432e209b69000d9041a2a0091504004300010500041400106),
  (0x61a54664a68b14966028283808080808080ff, 0xe982197420000c32c54058c84558a0801894000618602320310c00a0ca1d08b42b03e048270240a810440984404c063a60841304962303b71005a880a4c404b1404004300010500041400106),
  (0x61a54664a68b15156028283808080808080ff, 0x36410),
  (0x61a54664a68c560e6028283808080808080ff, 0x31410),
  (0x61a54664a68c960d6028283808080808080ff, 0x38920008828e241048c8200061801212004300010500041400106),
  (0x61a54664a709929c6028283808080808080ff, 0xbd400),
  (0x61a54664a70b12966028283808080808080ff, 0x180244c0122200510220c002058374093390489d827942063d40860982080a4882519c811281141001448006196a20248a060c1063b0204104844ca82c90a42444249140c06a06000c3060831f8003f5001898a22d4404005120824230060a78823f90017ca00fe0206c4606bd4001ea084988224c404b1404004300010500041400106),
  (0x61a54664a70b13156028283808080808080ff, 0x11a2000c31001480051208242104a0a380a620098600c253600a8340441288a04210f104e6c500005120824240030a2c48403a0c0212902214004099f0281011a200813000618904249f020c7a1067e003cb80197c008d90200c8193e40197900fe02061f08201228e4c10c9c8257c80036410004300010500041400106),
  (0x61a54664a70d128e6028283808080808080ff, 0x31410),
  (0x61a54664a70d130d6028283808080808080ff, 0x60ac10046880204ce04820220c2f202279411b3900fe0206810858e841e04810120a3990423b41193904db48000061801212004300010500041400106),
  (0x61a94a8cc54a531c6028283808080808080ff, 0x103802029010148040985f4010fa08ac482018a200c504004300010500041400106),
  (0x61a94a8cc58a531a6028283808080808080ff, 0x184840c212052220050c0080a404052010266788043e8239a209004300010500041400106),
  (0x61a94a8cc58a919c6028283808080808080ff, 0x6504),
  (0x61a94a8cc58a929a6028283808080808080ff, 0x4450022220111100286001424dd10068a803444051a208004300010500041400106),
  (0x61a94a8cc58a93196028283808080808080ff, 0xc818041520028918049200184800a8010264003088014860124008197c6007e2403f2081cd900fc4207c30439a209dc9000391001c8200e404004300010500041400106),
  (0x61a94a8cc58a94966028283808080808080ff, 0x2344811a20205124028908144240c04c0620c031030180980a21200186028908144240c40c030a1019048088891a2408d1010310601449008058001860288481809806412022220081480ca2006504004300010500041400106),
  (0x61a94a8cc62b150e6028283808080808080ff, 0x7410),
  (0x61a94a8cc64b148e6028283808080808080ff, 0x8a480141300c4240254240054000c3020130200a22005240071040145001c434411300231001518c04dd050145882002c240504c03109000c30080b0028320102948a048c03080ac120804c000c33414040741200b813442218011968102904414a8c0ed1101681048b104045242285111621003b080188480061810098904415a0600040a408844b44805a208000a240140c004300010500041400106),
  (0x61a94a8cc64b150d6028283808080808080ff, 0x1a2088c0304c002c4801c450b02003880a850052180230c2d0300b1280300c20120e142064c002c052124007100c0986018490441180608090700524800b810101620018410098b9401818130c030860122600462c480a410841048c800610014499105168180300c2482208c0304800a807424008548c0248005120202c482108150a00a424012280091101d0900215230092001448080b120842054280290901104802450044226d4802d1201688208a9042c48200061801212004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x61a94a8cc68a948e6028283808080808080ff, 0xaaa0b323030018658240ac12046018260046448a0940510a0282904414e8809a20180884801029011113f1003f8201fc040ee880351401a88200328201904800a240140c004300010500041400106),
  (0x61a94a8cc70a530e6028283808080808080ff, 0x45420202901014804099db001f5400f6a004be803f8081f441087d045b68012c84003b8001d41000a240140c004300010500041400106),
  (0x61a94a8cc70a928e6028283808080808080ff, 0x190880170400b0900892002e080445000186008908088881f411f5400fc0a0744501f8081f441097504375001ba200d150068880800a240140c004300010500041400106),
  (0x61a94a8cc70a930d6028283808080808080ff, 0x885004418682a021f0825d411f8140ac4a03f01034e841f441087d04726413b92005890401d4100061801212004300010500041400106),
  (0x61a94a8cc70b118e6028283808080808080ff, 0x110a008830b148058840800a240140c004300010500041400106),
  (0x61b14a8cc549929c6028283808080808080ff, 0xc50a18185101b0a00172202e0c1804880905920842702902440618084860124040a9031030028580845006206020548108a0005120081c43a504044851e140300926c810a240a45d4044d828b4508018e08c042403106021140044840404c6ea003450400c61006302004300010500041400106),
  (0x61b14a8cc589919c6028283808080808080ff, 0xc4862410849101830092026060188a00103801229155424aa6121d3094cc080261401b8118a8432ea043450201881800512030860085081b019208423009202614000a240c40c041290085080809962900b10813450400c60806302004300010500041400106),
  (0x61b14a8cc589929a6028283808080808080ff, 0x2800c8c0309000c220052400308201318e84106228031110188180a0520402c028860080980a0520510903103000a240c44405109018510080980620c0202600890a34410c142060a083050100c61006302004300010500041400106),
  (0x61b14a8cc58a53166028283808080808080ff, 0x9cc1105e02001448148191c20268a026920093982298818001864d280800a240a40c8e101345013490040380c004300010500041400106),
  (0x61b14a8cc58a92966028283808080808080ff, 0x8d101145030c26406012200991460848c0244013220028918443140064d140828a063010c0100b00184c02222000c3338823e182191111482088044906110c0402c14c136344040051228a06028848c2640601220099115541634480a003268a023450818086004444008163750013a8211a208004300010500041400106),
  (0x61b14a8cc58a93156028283808080808080ff, 0x80061100292866098c0535001958cc00c2604c04306021201054804688023420018663210d20070a0032904212c48098084802344011a163210d20070a0032904212c4809808480030ca7420b010c0104a40640c80061100292866080415203206008d08100b18c851a1d8054cc071d0825b2095001958cc00c2604c043060212000c30104a40204cf8c00fc420402451e18218d9048391001c8200e404004300010500041400106),
  (0x61b14a8cc62b130e6028283808080808080ff, 0x4423080148202a802129000c3020131f1081c7420b4520182150510a8e0446a800c805058800b0d04484a8c080e610042520018604026085119288808006101d101f104314542b14064501486641a6182d961818120e0050580545000b820101600061804252b51804a8c09510606882430092008132d12016810268a084a2102510412880203a0801c03000a240140c004300010500041400106),
  (0x61b14a8cc64b128e6028283808080808080ff, 0x14047002242d04095a05029028804838866219a2088b2a0b3230368a02252061604512084201121010163998038cc4187620fa300191840017040018648a808604640030c4801c345011400656810404422022092d1201688208b10434504000a240140c004300010500041400106),
  (0x61b14a8cc64b130d6028283808080808080ff, 0xcaa08d2941402e040051250914008d13010a40505290421602148040998581264610180493410240760860212655044110483103802829008d1004099208424801c2800c98084804838a9502cd6802a460b4a3046461001d8218086006418a5282c94c0f6a401b5010b40824548080c81968900b44104548200061801212004300010500041400106),
  (0x61b14a8cc68a530e6028283808080808080ff, 0x8a840405202029008130b6413ec8019f100c7c807f0103e88210f904ef200378400d141003b8001d41000a240140c004300010500041400106),
  (0x61b14a8cc68a928e6028283808080808080ff, 0x36112411040504c8006130128002e08017020442400892002e08044500018600890808889dd001f6400f72005a2901f8081f4410b75002554012a8409510134504000a240140c004300010500041400106),
  (0x61b14a8cc68a930d6028283808080808080ff, 0x654244201301128887c20d7c007d9003ce801af400cec8063e40360980a7480fe0206410854e841b04810220a3d10431b209dc90001d4100061801212004300010500041400106),
  (0x61b14a8cc68b118e6028283808080808080ff, 0xa8a1000c204414000c313a412c0484081491644340e424dd00803b0812c4340061804058fc080ce8c04229204b505b51804a8c08190a00725002a280141300e424dd0086884401d8409621b6a300810c1482208401452a302b1420032140110900030c0202c00851004285f8801f5400fe0207d104362900b108134504000a240140c004300010500041400106),
  (0x61b14a8cc709928e6028283808080808080ff, 0x5826001b0186018450049582601a2900601820804c10029140125a80123009202214011061f8801fc040b7500351040d141003184018c0800a240140c004300010500041400106),
  (0x62c34a8cc5894e1a6028283808080808080ff, 0x1e0900f04407806013841053410004300010500041400106),
  (0x62c34a8cc5898e196028283808080808080ff, 0x782403c1101e0180004300010500041400106),
  (0x62c34a8cc62b0e0e6028283808080808080ff, 0x1e8100),
  (0x62c34a8cc68a4e0e6028283808080808080ff, 0x3c1201e0880f00c014d04000a240140c004300010500041400106),
  (0x62c34a8cc68a8e0d6028283808080808080ff, 0x3c1201e0880f00c00cc8200061801212004300010500041400106),
  (0x62c34a8cc70d070d6028283808080808080ff, 0x1ec801),
  (0x62c3528cc5298e1a6028283808080808080ff, 0x203804029020148080991f4018ea8087d0461aa0a72208004300010500041400106),
  (0x62c3528cc5494e1a6028283808080808080ff, 0x4228021110108880143000a127d2007e8403f40817b100392801c840472208004300010500041400106),
  (0x62c3528cc5498e196028283808080808080ff, 0x73200),
  (0x62c3528cc54a4e166028283808080808080ff, 0x2904400d09000618100980081640031200188200a2c62800310481088804052c60a01c882018a200c504004300010500041400106),
  (0x62c3528cc588ce1a6028283808080808080ff, 0x3b41186a22c95410e6a00633202d404461141304a0722100541402f040150a00030c0402c00144a308900805800899000c3130424530243d8088ed044b4c12ac30301a063688201089924124c432429048818c90722208c2241480a20989a0051205418021130a4050b43032d40429048815090a082200a1800509349201a4840391046105030820984102004300010500041400106),
  (0x62c3528cc5898d196028283808080808080ff, 0x8e2020209486242566821a74100311400484873120c00a100d04804848010322d9049c4822bc011ce801b1c10f70805ba402712208e220732105b84135e800af2003e480006a2003504004300010500041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x62c3528cc58a4d166028283808080808080ff, 0x2b2413a43030018656482748607a6900001861c084a4d208b43037a10152e010178091b404061095ae0063e80202430b1c10c79046b70015b400004300010500041400106),
  (0x62c3528cc58a8c966028283808080808080ff, 0x100b002032010190040b13c422da210ac904c7d0053c822db2010fa0896c825f44011c410004300010500041400106),
  (0x62c3528cc58a8d156028283808080808080ff, 0x88a004444022220090c000618024247c900364821c3400e18208e208184880c241061202004300010500041400106),
  (0x62c3528cc58a8e136028283808080808080ff, 0xa8305a089c601307c823a5500c00a2495413682839c1408e22060070230118180c8c00e002a0c00286404c24041290105480446408058022284003101509027823290440802880061852028f2c00a94c0db06139c5001911802a1200286452028ce0a016a020c2604722100018602a0601d8200a83000289471022c704232212c00a249541238090a08420018602a0a338281a18208e2201480a00224801122d0c8068440a3882072208004300010500041400106),
  (0x62c3528cc62a8e0e6028283808080808080ff, 0x4003110018472280301c27c2207e0303a8180c00c25020b0401441149000b82000c3020525044840804c7b04064aa0aac3030282c7e200570606fa200a04164a04900686002858e0886a4094a8109926c05561818d504c00618020388a8241c88800986003430b5410c1d41402c254380c191097a0c038221a90252a042649b01558606354138a8240c08c80986003430b5410d0c43402c254380cf41801c8840644240030c2900c14d04281099801440282600d0c00888804450745003a080b51201a81028aa08455010e4410a8840544102a200800a240140c004300010500041400106),
  (0x62c3528cc62b0d0e6028283808080808080ff, 0x319882a8703c6424f3a006dd003cc841301140090c2d504355209aba0055c021d1400e8202d44806a040a2a820a8840544102a200800a240140c004300010500041400106),
  (0x62c3528cc64a4e0e6028283808080808080ff, 0x29204b00288088445044140031200188200a250411022110080a5ec80196a80c3541758a01a8900d44201c882000a240140c004300010500041400106),
  (0x62c3528cc64a8e0d6028283808080808080ff, 0x53208),
  (0x62c3528cc64b0c8e6028283808080808080ff, 0x28520202c000c3011089691050462835a800e660005450a4a82b88c0cae42217611aa904f3a005ae403cc8417541095c825ec401a8900d442045504000a240140c004300010500041400106),
  (0x62c3528cc64b0d0d6028283808080808080ff, 0x15c064080b10874505418029110088980884402924005830c0445087453011102a0c00a4900a444022260221100486002424709819c4808ae812174190028915c8279d003cc841b5410bd480351201a88404a9041c48200061801212004300010500041400106),
  (0x62c3528cc68a4d0e6028283808080808080ff, 0x368101b04ab601004052c22a06114081105002430b5410c5d0460ea0afc200745003a208000a240140c004300010500041400106),
  (0x62c3528cc68a8c8e6028283808080808080ff, 0xfa200),
  (0x62c3528cc68a8d0d6028283808080808080ff, 0xf9200),
  (0x62c3528cc708ce0e6028283808080808080ff, 0x692400110a184140c208261040800a240140c004300010500041400106),
  (0x62c3528cc7094d0e6028283808080808080ff, 0x1ec801),
  (0x62c3528cc7098c8e6028283808080808080ff, 0x20054023090006181009808a48682600d524345905e2482455100110a14d00c5540128210a8901980142ee800fb2007d5003f0281391407e020799082b2303aea003ea001f4400aa8203910145501000a240140c004300010500041400106),
  (0x62c3528cc7098d0d6028283808080808080ff, 0x382a00110a00242402026282300d70431b4118f2201c4880c0541f0281389407e0207990836a8210fa08b54826bd0015e4007c9001c48200061801212004300010500041400106),
  (0x62c3528cc70a4b0e6028283808080808080ff, 0x14b808c00c104524178404102925640156c022850180030c0804c5ec007d9003ea801bd400c7d00741301f8081d64800220c2d50431d411ada002b210000a240140c004300010500041400106),
  (0x62c3528cc70a8a8e6028283808080808080ff, 0x102920804c682603003818c94006218011143412800883090492682410a443032212b5410fc0a04c4501f808159181bea001f4400e2a00714104550422a808622203110418880800a240140c004300010500041400106),
  (0x62c3528cc70a8b0d6028283808080808080ff, 0x885004418382a01411806b8218ea089c4880c0541f0281389407e0206d50421f4117c9001c48200061801212004300010500041400106),
  (0x62c3528cc70b098e6028283808080808080ff, 0x1ea801),
  (0x62c3528cc70c870d6028283808080808080ff, 0x1ec801),
  (0x62c35294c5294e1a6028283808080808080ff, 0xec41252018aa026ab0c0d4124408052f2420792400ec41252018aa026ab0c0d41245e4840f248003a048100a40030c06109632507192060ea02ce420cc541538480334044e1011cd000e604033410004300010500041400106),
  (0x62c35294c5298e196028283808080808080ff, 0x404c040290101300407008052008197d2007e810253208004300010500041400106),
  (0x62c35294c5494e196028283808080808080ff, 0x254c0d53204a950294212460130138240185290412670108c005801522629819480627480920824ce0211800b004858015226298194c840064240030c01b9000549251808c48420028973210402a440051220151040a4840149f00c10db0885d847c9080624242990800c848c6c419c8412991000548800a24042420422838648400a240242c0342900a160030a4a0924c42822501495b2038c941d4c8067210406e40015244a981948060108a00203830016354808a405004242008190ed045ae40053208004300010500041400106),
  (0x62c35294c54a4e156028283808080808080ff, 0x53208),
  (0x62c35294c588ce196028283808080808080ff, 0x461120a40500a848054140090b000a240805830016294c0d304a0520283001602016036c235a2092990800c848006199c8414a981c9049241048520280081936c80349201a4840299046105030820984102004300010500041400106),
  (0x62c35294c5894d196028283808080808080ff, 0xdd200),
  (0x62c35294c58a4c966028283808080808080ff, 0x402c0080c8040640102c6d90096c825bc40161820004300010500041400106),
  (0x62c35294c58a4d156028283808080808080ff, 0x264a0a95303398900084c800a251840c904221c80a010e89801422801c01151008a840844c4e009021130184900c2420fa08e74807194825b20971c10e31900006189c210c00a20090c308a800844c022a20090c00061894212c00a2254c0d384040c248020291ce085384800454202029001448048480122800911479045ba400d9208004300010500041400106),
  (0x62c35294c58a4e136028283808080808080ff, 0xce0a01480a0150500a828061210090b000a240203802029004490022445a808d0c80000c3138421a1104004300010500041400106),
  (0x62c35294c58a8c956028283808080808080ff, 0xdb200),
  (0x62c35294c62a4e0e6028283808080808080ff, 0x2509412842404258741815021331108802858064286a24001104404052d44206a0408e68005201819a081cc02000a240140c004300010500041400106),
  (0x62c35294c62a8e0d6028283808080808080ff, 0x53208)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62c35294c62b0c8e6028283808080808080ff, 0x1019482093502091500c021292a8c0f502040030c0202c58203011084ca3032b90885d846aa413ce80177400b5c80799082ea8212b904b788019d401a8900d442045504000a240140c004300010500041400106),
  (0x62c35294c62b0d0d6028283808080808080ff, 0xb0406600508090700243030016022108080b05701900b8105d0640d81808822d4081334808ae812174190028915c8279d0036e801e6420daa085ba401a8900d44202548200061801212004300010500041400106),
  (0x62c35294c64a4e0d6028283808080808080ff, 0x53208),
  (0x62c35294c64b0c8d6028283808080808080ff, 0xd7200),
  (0x62c35294c68a4c8e6028283808080808080ff, 0x3088a0025220442401014b002840405201019564826f2011ea8013d900e72104f60426b8214f900fe0205d50425b2096f1005a208000a240140c004300010500041400106),
  (0x62c35294c68a4d0d6028283808080808080ff, 0xb1400588806d0200b81441130080a4040528822600144be09039c441c22a06824100906584444c00a20090c0048485b0290441416c0a5412455b009bd0045e802308a047201839006005c0800a243240cd048116c827d5003f808199282dea001ba400d9208b44102548080061801212004300010500041400106),
  (0x62c35294c68a8c8d6028283808080808080ff, 0xdb200),
  (0x62c35294c708ce0d6028283808080808080ff, 0x53208),
  (0x62c35294c7094c8e6028283808080808080ff, 0x541127804a41049a09040442817c0443e822ee801ae804d54826768027b02135c10b5c807f0103cc841754108ed044ae413794006f40037880000a240140c004300010500041400106),
  (0x62c35294c7094d0d6028283808080808080ff, 0x4123000a24100984006108029004849000c411242482210148a008850625010221400849004242ee800fb2007d5003f8081e6420cc9416f50017a4006e9004ab002550412a4044a9042548080061801212004300010500041400106),
  (0x62c35294c7098c8d6028283808080808080ff, 0x1ec801),
  (0x62c35294c70a4a8e6028283808080808080ff, 0x4f108108a20006181009808a4807c064201300030c4a1094e5012518088409290442482093412089425001111010148110607b02135c10bec0043e823ea8017d400cf5007f0102ea8218ea08de500000a240140c004300010500041400106),
  (0x62c35294c70a4b0d6028283808080808080ff, 0x4a80c0080b1d1046cd012d0482682408050986a823b1402482110190440c842064095ea002f48013a404b14102548080061801212004300010500041400106),
  (0x62c35294c70a8a8d6028283808080808080ff, 0x53208),
  (0x62c35294c70b098d6028283808080808080ff, 0x1ea801),
  (0x62c35294c70c470d6028283808080808080ff, 0x1ec801)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst]

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp hp
  rcases List.mem_cons.mp hl with rfl | hl; exact ok0 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok1 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok2 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok3 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok4 p hpl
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
  if !(decide (3 ≤ p6.countP (fun m => ([81, 97, 82, 98] : List Nat).elem m))) then true
  else
  if !(decide (cntSpecial p6 = 1) && p6.elem 76) then true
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
private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have hf76 : p6.elem 76 = true := hm76.mpr hbr.2
  have hfilt : (decide (cntSpecial p6 = 1) && p6.elem 76) = true := by rw [hf76]; simp only [Bool.and_true, decide_eq_true_eq]; omega
  have hS_cnt : p6.countP (fun m => ([81, 97, 82, 98] : List Nat).elem m) = (T ∩ ({{0,4,6},{0,5,6},{1,4,6},{1,5,6}} : Finset (Finset (Fin 7)))).card :=
    countP_inList hnd6 hlt6 h6_pool [81, 97, 82, 98] {{0,4,6},{0,5,6},{1,4,6},{1,5,6}} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hchild : decide (3 ≤ p6.countP (fun m => ([81, 97, 82, 98] : List Nat).elem m)) = true := by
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

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 :=
  R38Unit21Proof.solve_all
