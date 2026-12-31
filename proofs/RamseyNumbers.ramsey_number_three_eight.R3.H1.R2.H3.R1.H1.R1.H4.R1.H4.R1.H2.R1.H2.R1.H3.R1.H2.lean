import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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

-- Problem-specific pools and symmetries
private def pMasks : List Nat := [3, 5, 9, 18]
private def base12 : List Nat := [127, 1, 2, 4, 8, 16, 32, 64] ++ pMasks
private def poolA : List Nat := [97, 98, 100, 104, 112]
private def poolD : List Nat := [21, 25, 14, 22, 26, 28]
private def poolY : List Nat := [35, 37, 41, 49, 38, 42, 50, 44, 52, 56]
private def poolZ : List Nat := [67, 69, 73, 81, 70, 74, 82, 76, 84, 88]

private def symFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 3, 2, 4, 5, 6]
  | 2 => ![0, 1, 2, 3, 4, 6, 5]
  | 3 => ![0, 1, 3, 2, 4, 6, 5]
  | _ => id

private def symInvFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 3, 2, 4, 5, 6]
  | 2 => ![0, 1, 2, 3, 4, 6, 5]
  | 3 => ![0, 1, 3, 2, 4, 6, 5]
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
  (0x64c52a4c570d191c2424283808080808080ff, 0x30602),
  (0x64c52a4c670d189c2424283808080808080ff, 0x340c00c4440030c0081c0221500c48408854010313220500ec040d02807811000c300c4452360295811556021290180b6020681803c088c08280a4220680c08dc0c030380092218381140070c0a2060502004120010480041400106),
  (0x64c5324c370d191c2424283808080808080ff, 0x30502),
  (0x64c5324c570d191a2424283808080808080ff, 0xb820),
  (0x64c5324c670c989c2424283808080808080ff, 0x320500d0440181c87c10d2406016c400a42200b110014506454790084c00264cc884664460a4500602a01a088190280c054034110060725e0430f8219591048c88a200980484489581500160190600a45004038001450148440c05403411012110040c40030c0081c5c482460e045001c303081818080d24006904004120010480041400106),
  (0x64c5324c670d189a2424283808080808080ff, 0x1022a205218042a881a0380bc20c804218106014844062220018604023000a281038210241289c0c1486092b02ea104a46c14207040030c51381ba504556a0001d040028a24660d2901821982081c1652203290094c01800e8103407014844959056ac02018888c0830204822004c23e08460e045001c303081818080124401814004120010480041400106),
  (0x64c5324c670d19192424283808080808080ff, 0x40e0a2c0508288410851200310050891522300e0a20a2100d0503132205c90002488100e190084c12a2c580a003a0402844040380024880d05196008cb04018106040904400980fc10e5a000128a1960404b41025a01060e045001c3030818180800a2801422004120010480041400106),
  (0x64c53254370d189c2424283808080808080ff, 0xa680402908860a0830502004120010480041400106),
  (0x64c53254570c989c2424283808080808080ff, 0x207000514052112b201060e046001c283041418080d24006904004120010480041400106),
  (0x64c53254570d189a2424283808080808080ff, 0x6280e2c940d1f04206222001862ae401472080d82805c1100741000a280a42254c0245882060e046001c283041418080124401814004120010480041400106),
  (0x64c53254570d19192424283808080808080ff, 0x6322a600c000c33c0109142285541020a281450280a8302810c0816082050415323a600c4508a155040a28142838202a0c0e0829f808100186040a084012869c1119a8182d4081704401d02034142aa01060e046001c2830414180800a2801422004120010480041400106),
  (0x64c53254670d18992424283808080808080ff, 0x1f0080),
  (0x64c53254968c989c2424283808080808080ff, 0x6001c283010288880061801038182880c14080d24006904004120010480041400106),
  (0x64c53254970d18962424283808080808080ff, 0xc003850602182880c1408012440180c004120010480041400106),
  (0x64c53254970d19152424283808080808080ff, 0xc003850602182880c14080061801222004120010480041400106),
  (0x64c5464c670c961c2424283808080808080ff, 0xb140040e0801440061810241100288201197320199904b12410c2c040b018004120010480041400106),
  (0x64c5464c670d151c2424283808080808080ff, 0x58a002070400a20030c081208801441008cba900d54824c2c040f820004120010480041400106),
  (0x64c5464c670d161a2424283808080808080ff, 0x2c86100c070201943021100741081304400a20030c081208801441008c6ec00bc6405ab202cd82168c829854080124401814004120010480041400106),
  (0x64c54654370d161c2424283808080808080ff, 0x40a30801441018220051080251f120070d0006a11142410006180162200c0e14240860a08305020782003c0801603007018004120010480041400106),
  (0x64c54654570c961c2424283808080808080ff, 0xc1a04016280028a00248803038020581980ec4092003038080701980e8040e2de0036d801024301b60875e001ae04005b0814088800618ec90056402312410a2c040b018004120010480041400106),
  (0x64c54654570d151c2424283808080808080ff, 0x28821080144006180814110028840128aa804aa1041458081f040a2014004120010480041400106),
  (0x64c54654570d161a2424283808080808080ff, 0x10260880144006180814110028840128ed80166c10ba6401530095420830e801864100124401814004120010480041400106),
  (0x64c54654670c561c2424283808080808080ff, 0x80461002881606000618001860040e04012801038080461002880ec040181c004913c2417641000f60007a08001450188440b018004120010480041400106),
  (0x64c54654670d149c2424283808080808080ff, 0x8025002070400a2200510402339e0036f001b5a00d5c804048a1ce04135a08d54825e120b4f200004120010480041400106),
  (0x64c54654670d16192424283808080808080ff, 0x205841004a100288801441008c78482ec82036401061d001800e18540800a2801422004120010480041400106),
  (0x64c54654968c961c2424283808080808080ff, 0x50422180c20040e0801441048220051080251d9202c490428b010c144060a040b018004120010480041400106),
  (0x64c54654970d131c2424283808080808080ff, 0x282110c06101a06001038200510412088014420094fc800de5007f01027941128b0103e08060a2030502004120010480041400106),
  (0x64c54654970d16162424283808080808080ff, 0x301841820a141089a0e071221828681536087740233a411f80c08c1601d3203f808166c10b864175e0018f040182880c1408012440180c004120010480041400106),
  (0x64c54664370c961c2424283808080808080ff, 0x94904),
  (0x64c54664370d151c2424283808080808080ff, 0x264418016220081c001452568235160328091541c0e8ac042bc1159482d3408a5f000af800d7020000c32da40165208968041858081f0400f8102848202a0500303850902004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x64c54664370d161a2424283808080808080ff, 0xa120401814004120010480041400106),
  (0x64c54664570c951c2424283808080808080ff, 0x71600),
  (0x64c54664570c961a2424283808080808080ff, 0xd820),
  (0x64c54664570d151a2424283808080808080ff, 0x50b021824808026081304400a20814151088a44038cf801281117d0807e8102cd821d780063a10017080af800d702055082060c103060205c1002c0500124401814004120010480041400106),
  (0x64c54664670c551c2424283808080808080ff, 0xa681102a05003038c4902d900464021002070400a220051040232e2413b2080004120010480041400106),
  (0x64c54664670c561a2424283808080808080ff, 0xc4902d90044880600124401814004120010480041400106),
  (0x64c54664670c949c2424283808080808080ff, 0x252410281881b0508488400c0e00248800a2990084400620040e080144400a20804673c006de00373201024220091439c08371209b1b001ad800d6820c4904004120010480041400106),
  (0x64c54664670c96192424283808080808080ff, 0xc492028191036480012440c8300640a752403a8204c4904d9040640c0b640103001c30b0148806000a2801422004120010480041400106),
  (0x64c54664670d149a2424283808080808080ff, 0xef001),
  (0x64c54664670d15192424283808080808080ff, 0x2819102a0c01502800b2800491000c3020704400a2200510402326c412b200cf7000fd0807e810374209df0006b810364101b20041800e18580800a2801422004120010480041400106),
  (0x64c54664968c951c2424283808080808080ff, 0x71600),
  (0x64c54664968c961a2424283808080808080ff, 0x1026088014410482aa0618320a100188400a2082410802639b002cd90166c1080816319080c4904993004c8820a2a0522018183080c18080124401814004120010480041400106),
  (0x64c54664970c931c2424283808080808080ff, 0x71600),
  (0x64c54664970c96162424283808080808080ff, 0x1cd8019130414340a6441122018183080c1808012440180c004120010480041400106),
  (0x64c54664970d131a2424283808080808080ff, 0x813042009806c1401a12003a0800514034060cc07644038cf80136a10aec0156620a93905282113e5007f0102cd8213ca08ebc0030d0800f84057c006b8100a2a040f820183080c18080124401814004120010480041400106),
  (0x64c54664970d15162424283808080808080ff, 0x1af000),
  (0x64c54664970d190e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c54664a64c561c2424283808080808080ff, 0xcc900),
  (0x64c54664a68c551c2424283808080808080ff, 0x17060400a21004c02a072980440030ca21116c8010600386160200c0e31240b6410092014004120010480041400106),
  (0x64c54664a68c561a2424283808080808080ff, 0x2ac06298404515025900c31240b6410051d0028c824880600124401814004120010480041400106),
  (0x64c54664a68c949c2424283808080808080ff, 0x16b200),
  (0x64c54664a68c96192424283808080808080ff, 0xc2c043001c28a8148806000a2801422004120010480041400106),
  (0x64c54664a70c531c2424283808080808080ff, 0x29a0440b81800c0e00248800a29820440081c010188080c40204c1da08cec042f600379401fc0409e504776001b2080004120010480041400106),
  (0x64c54664a70c56162424283808080808080ff, 0x1bb000),
  (0x64c54664a70c929c2424283808080808080ff, 0x800c40403800248802070400a20804a7e0204120b00484401124738104bb04279411b1b004a4060006186b600b190437240139008c4904004120010480041400106),
  (0x64c54664a70c96152424283808080808080ff, 0x10028b601080c830a681193608f7c001220480102c67810256410dc9004e402312413641003001c30b014880600061801222004120010480041400106),
  (0x64c54664a70d119c2424283808080808080ff, 0x200310100e00103820051080263f010202144e70209e5046da401652080018636a4025a010c2904004120010480041400106),
  (0x64c54664a70d129a2424283808080808080ff, 0x1ee001),
  (0x64c54664a70d13192424283808080808080ff, 0x616021800e14540800a2801422004120010480041400106),
  (0x64c54664a70d14962424283808080808080ff, 0x1ed001),
  (0x64c54664a70d15152424283808080808080ff, 0x150c00a830400620201c08014410094fc040d360877c001ae040b69005b40813500945208a28116c8203640083001c30b012480500061801222004120010480041400106),
  (0x64c54664a70d188e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c54a4c370d161c2424283808080808080ff, 0x30502),
  (0x64c54a4c570c961c2424283808080808080ff, 0x30602),
  (0x64c54a4c570d151c2424283808080808080ff, 0x30602)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x64c54a4c570d161a2424283808080808080ff, 0x30602),
  (0x64c54a4c670c561c2424283808080808080ff, 0x53408ca10180181c004910040e2da0434d82199904c9d801892080f60007a08001450188440b018004120010480041400106),
  (0x64c54a4c670d149c2424283808080808080ff, 0xf5040c88a081ec000f41003b040024880303807602c8042142030811080061810241040233a8100d4804004120010480041400106),
  (0x64c54a4c670d16192424283808080808080ff, 0x1490a30540e000c30c23040f60007a080842880ec1007602c80421420300382801d0220442001860409041008cea04035201000a2801422004120010480041400106),
  (0x64c54a54570c561c2424283808080808080ff, 0x14d0233040a00607019a054d82199904c5d8022e410ec900001863a2011892080f60007a08001450188440b018004120010480041400106),
  (0x64c54a54570d149c2424283808080808080ff, 0x42a8040680030c554825e420acd82074410288450148440051426851880250803440051406a11302110090991024800b110101a000c315520979082d5c806aa413e90802819110068840128040680030c0c1c101a0c0005140521104dc0c030380092278482fe0206ae403552091004a02d842e2112e29045548130211015a042b49115a88b36081d0140a2114102c802908840128005140049118205040128408a01004a040a09442883041c2819103d04016c04c08443040a034180084c40181c0049100145002c50006180203402818804884024503509131203144828a2502744100c1c08608385032207a0802c8881a0600f0223040a00186000a280a42200c0e002488020706a1226240628905144a04e8820183810c1070a06440f410059110340c01a0300f0223040a00186000a280a42200c0e0024881a051c4028c818402b40989018a25025108a0c1c08c2038016280028a002488c10295520979082bc24163e4000f600068140040e01e4400b61005b01000c322e410e8804004120010480041400106),
  (0x64c54a54570d16192424283808080808080ff, 0x344030801c22685181c86002470094420102c3c4605e120a61182200d13c061460e09f80818910c7c060416c20608140030c52428e2c41a2b4917248282d84000c30553030ab8193608c9a147c40c0e202264051220184c0844e206071011320289100c260422025108120c5ce0400702852428f44018a201c1820e186409c520a13703740502c941060838205820824c0018638805114222d102228151012885000c8400e10048e000c3004b4204038055c0dd012061490069111802c09b0460603815a488074080124460814784828c1c13f01022009405b0808025000618205841004a10228040128102827440218641000a2801422004120010480041400106),
  (0x64c54a54968c561c2424283808080808080ff, 0x4a381a88071892400761003b0118205003038009220030c53408f44018a201c6249001d808c10280181c004910040e23e401176006248203d8001e4103051018281000c30184440b018004120010480041400106),
  (0x64c54a54970d129c2424283808080808080ff, 0x14c2238c918183413881091720807904039808030380d222031110340c0006180103805a11408a2002c440181c00491534884012440181c00b180058880061829c31068180040e080345f90019ca08fc06047382260814180c21022102090420094fc040ba201060a2030502004120010480041400106),
  (0x64c54a54970d16152424283808080808080ff, 0x20070a9a047c40842e81193608c1c0a0801c20102c7e8007740233a411f80c0982050603084088408241080253f0102e8804182880c14080061801222004120010480041400106),
  (0x64c54a64370c561c2424283808080808080ff, 0x50904),
  (0x64c54a64370d149c2424283808080808080ff, 0x50904),
  (0x64c54a64370d16192424283808080808080ff, 0x50904),
  (0x64c54a64570c551c2424283808080808080ff, 0x14d0239480c02e0619d200c281462490000c301ac040181c004910040e000a280c4226540231241060c1030602004120010480041400106),
  (0x64c54a64570c561a2424283808080808080ff, 0x132208),
  (0x64c54a64570c949c2424283808080808080ff, 0xc4804),
  (0x64c54a64570c96192424283808080808080ff, 0xc4804),
  (0x64c54a64570d149a2424283808080808080ff, 0x104b0404b4240062040a0840130408840242634340cd2862021541810c2ad046284511024860422029088080d1f4009ba104bbc0076c403f4081012216b8107da000ed80064c1032601264c0132208183040c18080124401814004120010480041400106),
  (0x64c54a64570d15192424283808080808080ff, 0x1ee000),
  (0x64c54a64670c549c2424283808080808080ff, 0x10aa002488030394d821d7020b021100061800922284061b5084e30413320913381c9c82244c042b01d05a0c0040e00c84409058020314a4061892080f60003b010391001c8200e402004120010480041400106),
  (0x64c54a64670c56192424283808080808080ff, 0x1d6101ea0814c8c23206040030c1004c64060815038c4902f7000b021135c0826d82112b818c007189209b2080d900403d8000ec052201806a0803408800a2801422004120010480041400106),
  (0x64c54a64670d14992424283808080808080ff, 0xb410),
  (0x64c54a64964c561c2424283808080808080ff, 0xc8804),
  (0x64c54a64968c551c2424283808080808080ff, 0x5c0a00588800a2929018061114a406000a28016220580e0c1a00184452b209b58040040e2de0035f001a7c00f584059d202408a0f9040f381049f043eb0006b48031241060c2030602004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23960000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x64c54a64968c561a2424283808080808080ff, 0xc65016880301cc100e6020018603088b9100801d0400e810802602092001d04204500014502090440884e6c00b364059b042d5900624824c98026441122018183080c18080124401814004120010480041400106),
  (0x64c54a64968c949c2424283808080808080ff, 0xc4804),
  (0x64c54a64968c96192424283808080808080ff, 0xc4804),
  (0x64c54a64970c531c2424283808080808080ff, 0x1018b040898200cae810976086be0034f80167480fe02079c0824f821f580031241060c2030602004120010480041400106),
  (0x64c54a64970c56162424283808080808080ff, 0x1ab2039e041c7820b36087d6000dc900624824c98026441122018183080c1808012440180c004120010480041400106),
  (0x64c54a64970c929c2424283808080808080ff, 0xc4804),
  (0x64c54a64970c96152424283808080808080ff, 0xc4804),
  (0x64c54a64970d119c2424283808080808080ff, 0xc2904),
  (0x64c54a64970d129a2424283808080808080ff, 0xd70048360a003a0801d021004c04124081109f8081011216b8107da000ed80064c1032601264c0132208183080c18080124401814004120010480041400106),
  (0x64c54a64970d13192424283808080808080ff, 0x1ee000),
  (0x64c54a64970d14962424283808080808080ff, 0x1ed000),
  (0x64c54a64970d15152424283808080808080ff, 0x1ee000),
  (0x64c54a64970d188e2424283808080808080ff, 0x1ed000),
  (0x64c54a64a68c549c2424283808080808080ff, 0x1cf001f48047c40118920400922a7900fa4023e2008c49020030c01b408012440181c38c021c4050600392f200959043124101ec0007602004120010480041400106),
  (0x64c54a64a68c56192424283808080808080ff, 0xda0460a81ce60a0288070a3204515024900e310508a10286d0230540e73050144038515024900e3105098108850814024a1015108080c40a81c368118c20e189204c41422840a7424144ae079200c28c900c0073240892b20807904015108080c402058624826c8200a32080f60003b0148806000a2801422004120010480041400106),
  (0x64c54a64a70c529c2424283808080808080ff, 0x1038004910060708110810094fc040001450188440030c6c4023124101ec0007602004120010480041400106),
  (0x64c54a64a70c56152424283808080808080ff, 0x415c0e9a0464d823fd0000018628a60450d04200d114205020b08408840804a7e020000a280c4226c402312413641000f60003b014880600061801222004120010480041400106),
  (0x64c54a64a70d12992424283808080808080ff, 0x1c40848205403d0400d4180f030811440300e0da046237031ce08ff0000a1a08401a22840a00740820b08408840804a7e0200006180b6026c40214641000a2801422004120010480041400106),
  (0x64c54a64a70d14952424283808080808080ff, 0x29088042a800514082c10c007040d05000c810341200310048a002442d7800db402400c3165209b7800eb8107f80005081420442040253f01012720805b013620100061801222004120010480041400106),
  (0x64c54a8c570b151c2424283808080808080ff, 0x14301c05681001450020701018c0081c00145051c4630b0206b080c0888006190f411a780818208849c47040980568801807015a04016280028a0040e0203183022230411040a200303969821f80c0102210821386082220442040a2040144ca80418b01182480c12080d018004120010480041400106),
  (0x64c54a8c670b149c2424283808080808080ff, 0xf410),
  (0x64c54a8c968b151c2424283808080808080ff, 0x182110406500c0380d0280824800145002071530310081c0014506084553015a180e18208a504440030cb4c10fc0604811084109c3041110221020920200a218b01182480c12080d018004120010480041400106),
  (0x64c54a8c970b131c2424283808080808080ff, 0x450a2002c60104828204c0180701a0600030c0081c450a201a0600181c00b180412080061801038080ca5e4086d3043f018120442104270c1044408840824808028bf2003f808118b01182480c12080d018004120010480041400106),
  (0x64c54a8c970d160e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c54a8ca68b149c2424283808080808080ff, 0x2840a180608811080030c0081c08028840144100949790003d8001e41060920304820340600cc2006602004120010480041400106),
  (0x64c54a8ca70b129c2424283808080808080ff, 0x1f12000030c6c40203d8001e82060920304820340600cc1006602004120010480041400106),
  (0x64c54a8cc68a949c2424283808080808080ff, 0x13b200),
  (0x64c54a8cc68b149a2424283808080808080ff, 0x6c820ca20384109410051040260c1300e9901fc040e78105d30435c209ee8007700227c401166008b104450060c120860822033080198080124401814004120010480041400106),
  (0x64c54a8cc68b15192424283808080808080ff, 0x106880030c000c301807196080c904220961097062c281430c18085208c030440884100510201a10038596008083c203580820d200030c069110300e00c038698298e904085208c03044088410051040263f4003f8081ef00065810062c05140183049018241000a2801422004120010480041400106),
  (0x64c54a8cc70a531c2424283808080808080ff, 0x1068806211102210006180103810051040262b60115f0018f80887d0466e403f8081cf020c5c827b6001356001eb000f5040c124060904004120010480041400106),
  (0x64c54a8cc70a929c2424283808080808080ff, 0xa2038608226a482c4c83464e063b42005a1107d047ba001336000028a0040e0006183b60099904332010c124060904004120010480041400106),
  (0x64c54a8cc70b119c2424283808080808080ff, 0xc2904),
  (0x64c54a8cc70b129a2424283808080808080ff, 0x116208),
  (0x64c54a8cc70b13192424283808080808080ff, 0x20031040144100980601c0119080c03982142c102200813020d100c0382044208028b58087a41431eb000f50400c03982142040387e8007f0103de000cb02065802062c05140183049018241000a2801422004120010480041400106),
  (0x64c54a8cc70b14962424283808080808080ff, 0x1f9001)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23600000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x64c54a8cc70b15152424283808080808080ff, 0x5e408420f08106880028a0350881807196080c904203580842504601820541808028a5a0440c0380300e1860a01ac0421282300c108028820131fa001fc800902213f0103de0006540265810062c0514018304901824100061801222004120010480041400106),
  (0x64c54a8cc70c560e2424283808080808080ff, 0xe4900),
  (0x64c54a8cc70d148e2424283808080808080ff, 0x1dd000),
  (0x64c5524c370c961c2424283808080808080ff, 0x30502),
  (0x64c5524c370d151c2424283808080808080ff, 0x30502),
  (0x64c5524c370d161a2424283808080808080ff, 0x30502),
  (0x64c5524c570c951c2424283808080808080ff, 0x30602),
  (0x64c5524c570c961a2424283808080808080ff, 0xd820),
  (0x64c5524c570d151a2424283808080808080ff, 0x30602),
  (0x64c5524c670c551c2424283808080808080ff, 0x542202a050188456d0200081c010188080c402054d7800dbc0065e80375201d70208bd046e24136d200004120010480041400106),
  (0x64c5524c670c561a2424283808080808080ff, 0xef001),
  (0x64c5524c670c949c2424283808080808080ff, 0x58a002070174190503102d06144304801c200b14100a8800619f0281b89408bd046aa412800c40a686eb810400618a214280064012181a904000618512816b810600190400a80028a040233a801030702c8060100a8800618010380028a2003100124404844012280091082011820482b8904f52003a8100d4804004120010480041400106),
  (0x64c5524c670c96192424283808080808080ff, 0x31c0a00c83000186100a8800c3020482200540018601a828e80a3183820c1c08a114001d0430941000c30805442048208046558827a8011ee001f9100fc8206e4413de00002422738103a9001d408030b0135201000a2801422004120010480041400106),
  (0x64c5524c670d149a2424283808080808080ff, 0x419835443046062200186100a8b6460132700d908255003244c040b414284500290c003a08400a80028a08120b201094402866c10752003a810000618512817500200124401814004120010480041400106),
  (0x64c5524c670d15192424283808080808080ff, 0xf404182a0522c82a9690530b0155003320108d480428442142030c2444307080018673008c1a83190084f4041942220a10180a81400491336086a8c1200618a20140c1c08a11403041cf0051d100a320109e808330b010c1c08a1140006182844402f040a10180a81400e8104023040905d4800ea04075002000a2801422004120010480041400106),
  (0x64c55254370c561c2424283808080808080ff, 0xc1410188440b018004120010480041400106),
  (0x64c55254370d149c2424283808080808080ff, 0x14d008052112c841060a0830502004120010480041400106),
  (0x64c55254370d16192424283808080808080ff, 0x60a0801422004120010480041400106),
  (0x64c55254570c551c2424283808080808080ff, 0x9510080c4040620102a33608544a0800514062112aa012a8410a2014004120010480041400106),
  (0x64c55254570c561a2424283808080808080ff, 0xed8013080e55080bd6000eb80006c1100741000a280c42254c025508200124401814004120010480041400106),
  (0x64c55254570c949c2424283808080808080ff, 0x3901466d810a48507101814902912602064184bc046aa4122f411f6040000c3016c20006180814132228c030380721c2890c440920a0450016221318a839442da010a69045108a02d84000c30205900122108160814844400a80028a0040e2e24123070200b1152428224c040b602050310060700488400922fc040fb020000618102821004a5bc004090c1ae041b6c003b6000db040ac804004120010480041400106),
  (0x64c55254570c96192424283808080808080ff, 0x1ee000),
  (0x64c55254570d149a2424283808080808080ff, 0x154208),
  (0x64c55254570d15192424283808080808080ff, 0x154208),
  (0x64c55254670c549c2424283808080808080ff, 0x5350832008871820544221370845682a064220482c010188e30080f60003b010391001c8200e402004120010480041400106),
  (0x64c55254670c56192424283808080808080ff, 0x12b41182b818351028ec00b2504284500074096520a0a81c0049173c006de003ce041a6c10d3c0805682bfa000d90406c80101ec000760206a0803408800a2801422004120010480041400106),
  (0x64c55254670d14992424283808080808080ff, 0xb410),
  (0x64c55254968c551c2424283808080808080ff, 0x12508c306148048510220040e0080c4040620102a57480298410b25005908228805060a2030502004120010480041400106),
  (0x64c55254968c561a2424283808080808080ff, 0x2ac05000c3010482200540280e3d4010e9804a611003088b9c403f2081e7020b36086bc4014c208182880c14080124401814004120010480041400106),
  (0x64c55254968c949c2424283808080808080ff, 0x224c058004c28b040121106082851620a4111600130120b0048440122800910b980100163000b11000c30020705160201228186060006180162200c0e00248b99001cc040664102c940060a2030502004120010480041400106),
  (0x64c55254968c96192424283808080808080ff, 0x66402630113b4403ce201e9300d2c82122e07b2600a4014728824006184f029088511002a060b000a038d92805200a000c3001d02004910320a3980115a2086640214488bec003f2081f700073200398080cc8201820a0c140800a2801422004120010480041400106),
  (0x64c55254970c531c2424283808080808080ff, 0x80c582044c1006574080608280c422b580457480060a2030502004120010480041400106),
  (0x64c55254970c56162424283808080808080ff, 0x1eb000),
  (0x64c55254970c929c2424283808080808080ff, 0xad80816c0c1d92028488427c1080186134a078008cad81059c0268e41302288b680457c00460308104821004a7e02079c0836d80076c001b6080006195b200a99042b201060a2030502004120010480041400106),
  (0x64c55254970c96152424283808080808080ff, 0x1ee000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22880000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x64c55254970d119c2424283808080808080ff, 0xc20384109820151080250209200d030001860040e300118006180681804120840128aa90428b01000c30a24446181800c0e00248bf4003f9001a20447e02069a0414d008592802c841060a2030502004120010480041400106),
  (0x64c55254970d129a2424283808080808080ff, 0x146208),
  (0x64c55254970d13192424283808080808080ff, 0x31a010a244401d02001860024880d019dc02166c10b1a08000c3144028704c2a007082214401d040483104120840128ea80463402608113f4003f80817740071a0038c081c60081820a0c140800a2801422004120010480041400106),
  (0x64c55254970d14962424283808080808080ff, 0x20c501002a16430030580dd080fe02074620aed800e2c002c8412880500a43062c100018638a010b2500182880c1408012440180c004120010480041400106),
  (0x64c55254970d15152424283808080808080ff, 0x145208),
  (0x64c55254970d188e2424283808080808080ff, 0x1f9001),
  (0x64c55264370c551c2424283808080808080ff, 0x254402031010188040a8d690166c10951c0d24a0800514062115a40212920861018004120010480041400106),
  (0x64c55264370c561a2424283808080808080ff, 0x1c6031d49000030c452c081b04401d040028a03108ad4010949044a4814880600124401814004120010480041400106),
  (0x64c55264370c949c2424283808080808080ff, 0x94904),
  (0x64c55264370c96192424283808080808080ff, 0x94904),
  (0x64c55264370d149a2424283808080808080ff, 0x400a8f814081c470038440484c0030c7e02052b20a925024388a8bd046d81000b51008451001450a16040051440062100a8ac803004b4232914b3610389080900c2a20241818a000c3092502c80865a0280a16040051440062100a8ac803004b4232914b3610389081440483031400186124a0490142c80865a02816620a30702ba104fe0206d810020098303110201c0042a830702a2024009140048840030c1004c04060927208ab4114928100741000a280a42277800eb8107da000ed80066c105b00200124401814004120010480041400106),
  (0x64c55264370d15192424283808080808080ff, 0x201c0040a83041c480a118488880544600b01838400186320218080700102a24050b20219680a01820e18488880544600b01838400186288050820944806104125100188206820030c0101a0150c009062012a102a1405f0222b49117a0884dc0eda4006d22005a8101a0701a4440bc100540a00248ae8413f8081b6040000c304013020098080c1336087dc001ae040b600424941000a2801422004120010480041400106),
  (0x64c55264570c551a2424283808080808080ff, 0x1a920460038592821408a0604309470351a0ab36086a84100f50007a0801d4101b044306081830102c0c003a08005140621102c0500124401814004120010480041400106),
  (0x64c55264570c949a2424283808080808080ff, 0xd820),
  (0x64c55264570c95192424283808080808080ff, 0x2418804a880254205e080360880d028090620102a1c5800e24100f90003c820c182060c040e8400741003a01000a2801422004120010480041400106),
  (0x64c55264670c549a2424283808080808080ff, 0x24150092840dc2005a0a019088120a80406266c1083d4000ea040e440072080390080124401814004120010480041400106),
  (0x64c55264670c55192424283808080808080ff, 0x24a1010188040a9b2080d900403d4001f0400b41403a81007408012440a81406a0803408800a2801422004120010480041400106),
  (0x64c55264670c94992424283808080808080ff, 0xb410),
  (0x64c55264968c551a2424283808080808080ff, 0x24a1010188080c40205467c00a3e4059b042979004ba805308200fa0007904183080c18080124401814004120010480041400106),
  (0x64c55264968c949a2424283808080808080ff, 0xc01a20201a0d2853b2300a4014000c3091c478c04402422009143006880806834a149800e364601480280018612388f18088024500242218407003a0801d02e64007301019904132600183080c18080124401814004120010480041400106),
  (0x64c55264968c95192424283808080808080ff, 0x492a000951004a85f820166402249109248a0925400243000815399001cc04049282332080e2c0007904183080c180800a2801422004120010480041400106),
  (0x64c55264970c531a2424283808080808080ff, 0xcf801),
  (0x64c55264970c55162424283808080808080ff, 0x33e0039e041c7820b360850f20beb000183080c1808012440180c004120010480041400106),
  (0x64c55264970c919c2424283808080808080ff, 0x6904),
  (0x64c55264970c929a2424283808080808080ff, 0xd820),
  (0x64c55264970c93192424283808080808080ff, 0x4038008d1000618402a20824165030fd4011c40a0c10600c106100188104821004c7e8007f0103ee000e34006081100d01804844010267181018d00871600183080c180800a2801422004120010480041400106),
  (0x64c55264970c94962424283808080808080ff, 0x290c080545f028199140041208a0c44101940028a0290c014844402a2f8140cc8a02d241292502f48040c10602090420098fd000fe4007f0103ed000e2c003160818b00932600183080c1808012440180c004120010480041400106),
  (0x64c55264970c95152424283808080808080ff, 0x43e0240da08841a23040e01a05001244600b0a81c183f0201984406814e240271021000a28337011004c0ed04646c12a201c09b81c00b08100e0800c44244201a05389041a20841da08a08253f4002cd821dd008ae9047e050271280183407e0206f240071600389040c184060c040e8400741003a0100061801222004120010480041400106),
  (0x64c55264970c988e2424283808080808080ff, 0x1f9001)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23320000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x64c55264970d119a2424283808080808080ff, 0x2d0c104308402a2768087c0a047a823440881814404120840131f8081f68003b60019b0416c008183080c18080124401814004120010480041400106),
  (0x64c55264a68c549a2424283808080808080ff, 0x55c21a4024638904c0c44d190538c101c40c06003892144036810085500c84401d0401228638904184440905c478a0a4e4112428807144a40240085500c84402450024a1024172984058f041a4024009140080c4cd821a610401d4080124401814004120010480041400106),
  (0x64c55264a68c55192424283808080808080ff, 0x11a0eec8013d8402157034b4820cd066d241061608f4104b220a000c30cd821a61046c820124a0807d0003a8124805000a2801422004120010480041400106),
  (0x64c55264a68c94992424283808080808080ff, 0x12180048a06003800e8100248a44c043001c492815200a3d04120030c0122800910803a094322203a81000c300e245cc0080030c5200a318088048446640202c88b99001cc0404928233208000a2801422004120010480041400106),
  (0x64c55264a70c519c2424283808080808080ff, 0x82c2100a8840131f80804c40a2494101a4440030c0728100145018845690083080c01a4100303806902004120010480041400106),
  (0x64c55264a70c529a2424283808080808080ff, 0xf5004a1260a44c1006b0208c4200186080150105840804a7e0200006180e60206c1100741000a280c4224cc025188200124401814004120010480041400106),
  (0x64c55264a70c53192424283808080808080ff, 0x1fa000),
  (0x64c55264a70c54962424283808080808080ff, 0x1f9000),
  (0x64c55264a70c55152424283808080808080ff, 0x9d208e00e13e01403001c6e410a6a083e0502400a80030c336087f4000105840804a7e020124a080d6020028a0310893500945208d90402480500061801222004120010480041400106),
  (0x64c55264a70c92992424283808080808080ff, 0x84884811410320c00382801d02913040018608015122608200540c007244c040d92006e080320c109109022820049113e087bc002dd801e7020976087f8001dc800082c2040253f01000030c05b0127201000a2801422004120010480041400106),
  (0x64c55264a70c94952424283808080808080ff, 0x52110085500908800514082c10c007040d0402450064180201c200190006184244225a41124a0892184082c2028188090c00051401221200313bc0039e041fe00077200020129f808005b012720100061801222004120010480041400106),
  (0x64c55264a70d11992424283808080808080ff, 0x170600b822360181360c4223440b4142044602f040012442f41109b819b50420470564018201510018608015010582b60101b00c2c8030612221800e336087f8001440881004c7e0200006180b502b600424941000a2801422004120010480041400106),
  (0x64c5528c370b151c2424283808080808080ff, 0x681801807015060006180081c04125000a281049406a1101807175201f028030144001860020701028c00b110c0488203080d0300300e02a0c00207169022f84400c5c0a8a030925042084c001450c2c04703023011110223020308200a2001860358081f020309040540a006070612040d018004120010480041400106),
  (0x64c5528c570b151a2424283808080808080ff, 0x2586129805000514a600c2c860d0412820982080c66c86052c3080c0384104a04063080150200a2f90408c9c0d57200a3904a601453006016a2000514a201c62250e28c05cf00067c007381015320586048504a133c0401528544038c44a1c5180b9e000cf800e70202a640b0c090a09426780802a508100e00205474c80aae40017a000b5100601c01190a204904d2310601c00186160e068f41149a8280741000a280c62200186018070108c40051404038010160040a80b84020054080288006183022274c109c0a00e04107020205c1002c0500124401814004120010480041400106),
  (0x64c5528c670a949c2424283808080808080ff, 0x6028230111142030190280181c004910040e040144200a2080465c48240ca2006502004120010480041400106),
  (0x64c5528c670b149a2424283808080808080ff, 0x81c2180888a1018209821005108028820118f980174c10ac6414e160030b02033080198080124401814004120010480041400106),
  (0x64c5528c670b15192424283808080808080ff, 0x1038400186142210a101860222c804208520840144200a20804665810000a2801422004120010480041400106),
  (0x64c5528c970a931c2424283808080808080ff, 0x40650020700181c004917e4007e050369821a19068c1088c0504200a2082411c4a03f01020030cbc9001c58001f00831602004120010480041400106),
  (0x64c5528c970b131a2424283808080808080ff, 0x1f0281dc101b2e01185609f0203d81818c108800c30b0703e3104800c3041305040982005431c032f00614c030a600c60850862a20023422e81883c0c01e0318e0438a3010119080c038dd0112ea08b0e41597008602227e800b7c005f3002eb801fc040ba60879e000cf800e70200c54080124401814004120010480041400106),
  (0x64c5528c970b15162424283808080808080ff, 0x67c0073c082e9821e780063c100012440180c004120010480041400106),
  (0x64c5528c970c960e2424283808080808080ff, 0x1cf000),
  (0x64c5528c970d150e2424283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23400000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x64c5528ca70a531c2424283808080808080ff, 0x1532091a381800c30c04445b8108f80887d044f700279c011ee00cf5007f01039e0413cc108f5046b7000db800004120010480041400106),
  (0x64c5528ca70a929c2424283808080808080ff, 0x1281080c83000c0e00248802070200a20804a7e0204f30420030cb5900272012c441094014004120010480041400106),
  (0x64c5528ca70b119c2424283808080808080ff, 0x41610c0540602889491153408244e065d8104928200145002c4451814bcc00fe02073c082798212ea08f740028a03060222001862ea401452080d018004120010480041400106),
  (0x64c5528ca70b129a2424283808080808080ff, 0xf9801),
  (0x64c5528ca70b13192424283808080808080ff, 0x1de000),
  (0x64c5528ca70b14962424283808080808080ff, 0x1dd000),
  (0x64c5528ca70b15152424283808080808080ff, 0x104c100248815060920841094108028820129f8081ef00026a0132c08092014309041840880061801222004120010480041400106),
  (0x64c5528ca70c560e2424283808080808080ff, 0x1db000),
  (0x64c5528ca70d148e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c5528cc70a531a2424283808080808080ff, 0x33c403f0281e910481110b040918200c0030c37c0050f20a0c4304f80887d045d7002bd401fc040e78105d30423d411ed80036e0000124401814004120010480041400106),
  (0x64c5528cc70a919c2424283808080808080ff, 0x30141040263f0103792005748003b4001d20959008514821c5800e24100030c301111440600ca0806502004120010480041400106),
  (0x64c5528cc70a929a2424283808080808080ff, 0x1fa001),
  (0x64c5528cc70a93192424283808080808080ff, 0x2480730418182048400e120031124039820c0c1024200708100e00405410a41080288a103800922040380101530428496014f8140d60060a243060282ad104f68022b00507120810a4108028820131fa001fc040f780032c0819600438b000c580800a2801422004120010480041400106),
  (0x64c5528cc70a94962424283808080808080ff, 0x1f9001),
  (0x64c5528cc70b119a2424283808080808080ff, 0x1ba02060222001862ae402b8010a2904514814500600124401814004120010480041400106),
  (0x64c5528cc70c550e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c5528cc70c948e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c55294370b149c2424283808080808080ff, 0x30904),
  (0x64c55294570a949c2424283808080808080ff, 0xa422050310290880c28806414012210281880c828024420202a2b20100ca2006502004120010480041400106),
  (0x64c55294570b149a2424283808080808080ff, 0xc7120e1891124e04970155042205d054130c11624001221258610180711624004038041260130c0800c40028a780220152846008c080c61820a16430b1624004c30007410100e000514400626a83056620aa3904f00601820a080151aa0c1304141002a0411400030c10442009108080b1d4209590c1a8e410c1050400a810450000c30a04500749505a810300e003a0800514cb042258612081301018c281141002a0411081028808141249c091e82369820f044000741000a280a42254c102a60122cc0116208033080198080124401814004120010480041400106),
  (0x64c55294570b15192424283808080808080ff, 0x33821408a066a06317020ab818300e30068451610c80a1530060a2c054c0485140a0301a0c10500092217a08aaa100150c18034228b0864050a9803051602a602428a050180d0aa8403041402a1801782001d02048310095081a830090620030c009508080b00b502012a20c9614a045186048400e1085608c1050400a817a08aaa100150c009062142e11002a01506009062012a22aa10154181e00c018b811820a000c3004642040382ae40017a000b5020601c0ad240801501049810ac108560900385000c817a08c4092062e04a28145542002a180120c42158280064006870120c402544012a12aa10154181e00c018b8100186008c85e080488061142833c01800807000d0e02418808c8402544012a12aa100080b0aa840023216183010412823b05e0406530180120c402054b0d10a3d04462e0460b20185820c0c8945029d4209f5400782023c1041146080030c1820a0178200092200d0e1302c3e030031702c818208560817a000b5020601c080688c1050400a88a30445180a98140208a0104427e02042ae060d6020300e6a820cc1050400a8d50419820a001245ba081ea104aca41720605b2085f50402c8615041281370328114259410a04500a8300059445182320605cca012ad04936826aa410cda0126d108be047a8412a281405e0802e088d34420d61005a810180701ac0420884001862c8614a0450400a805c112c861555040825844104a02d408a04500c03820054000c301ac040601c00e810024884110810288081412aa01000a2801422004120010480041400106),
  (0x64c55294670b14992424283808080808080ff, 0xb410),
  (0x64c55294970a531c2424283808080808080ff, 0x21c682801c220151008d20209040234204038000c300207051222033820190700ce040181c0824100248b9c083e20400030c25140800a2804442c1022608032f204279821bd800fe0205d7000208a035c1078a003c4100e2804004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22720000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x64c55294970a929c2424283808080808080ff, 0x40540423140032020920400a830414001862844500b4220028a0040e03e807532025240a408a0803038104820049167c006be0033d0111ea08cfc0063e80220884fc0408089233c0821f4110018656c802a6410ac804004120010480041400106),
  (0x64c55294970b119c2424283808080808080ff, 0xa2904),
  (0x64c55294970b129a2424283808080808080ff, 0x1de001),
  (0x64c55294970b13192424283808080808080ff, 0x400a803306008d0800618402a2ae9000c54080c03955202f005000705003a04208a000e810822102092010482ef000fe0207dc0018204401026738103c5001e208028b0138a01000a2801422004120010480041400106),
  (0x64c55294970b14962424283808080808080ff, 0x61820),
  (0x64c55294970b15152424283808080808080ff, 0x80150084620030c0119080c038025420300e00950801a60009222005401192008c84084620028a2aa100209219e0118016120070800a28800c40232400186020905000c8ef000f74006fa00220884fc0408101633c0835d200aa9042aa0100061801222004120010480041400106),
  (0x64c55294970c560e2424283808080808080ff, 0x1db001),
  (0x64c55294970d148e2424283808080808080ff, 0xed800),
  (0x64c55294a70a529c2424283808080808080ff, 0x6602),
  (0x64c55294a70b12992424283808080808080ff, 0x801501058410442040253f01000030c5c4020c64101ec000f4100330401980800a2801422004120010480041400106),
  (0x64c55294a70b14952424283808080808080ff, 0x84e08610286080c20944104a084110810094fc0402e20101ec000f410033080198080061801222004120010480041400106),
  (0x64c55294c70a519c2424283808080808080ff, 0x6502),
  (0x64c55294c70a529a2424283808080808080ff, 0x6602),
  (0x64c55294c70a53192424283808080808080ff, 0xd410),
  (0x64c55294c70a92992424283808080808080ff, 0x7408c105000618011210d6054190a000922040381820a000c30a590400e8202418804484040541ea08ef80073c0821f411fe000082213f01000030c05b012b201000a2801422004120010480041400106),
  (0x64c55294c70a94952424283808080808080ff, 0x140c40641440062009108140c406414012210101503e822412820f40ca0960b280198038406418450072d2047bc80001221041a083c8335320830c115e40248250410098df000fe40073c083fc000104427e020016c04ac804032880194080061801222004120010480041400106),
  (0x64c55294c70b11992424283808080808080ff, 0xa2904),
  (0x64c55294c70c548e2424283808080808080ff, 0x1f9000),
  (0x64c55295170b148e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c5622c370c961c2424283808080808080ff, 0x30302),
  (0x64c5622c370d151c2424283808080808080ff, 0x30302),
  (0x64c5622c370d161a2424283808080808080ff, 0x30302),
  (0x64c56234370c561c2424283808080808080ff, 0x1d80803038949025100e01d80803038009220081c0018639e003ce04125e08d360869e8014b020d81806c0603602094b0104a48203d8001e8203030418181001450188440b018004120010480041400106),
  (0x64c56234370d149c2424283808080808080ff, 0xa5a0800145002c440181c004916c041020305a0084d00065340806060830302004120010480041400106),
  (0x64c56234370d16192424283808080808080ff, 0x20058182070080d090144480a1105240209283010c00594080232cc4120484c6440a6c0413006854e01028e08240509490180b6020132101a0701e8200e01802131598824c1038040680030c038180120c4400b0b3104982070040b0009221004604060bdc0014e040181820c0c0800a2801422004120010480041400106),
  (0x64c56234570c551c2424283808080808080ff, 0xa7c00d3d0049f803ce04127c1093d0446061030302004120010480041400106),
  (0x64c56234570c561a2424283808080808080ff, 0x6802208094400618081411002c014070eb01064c0203708018844cf401f9040f381049e822c9820181840c0c080124401814004120010480041400106),
  (0x64c56234570c949c2424283808080808080ff, 0x89301184070a29405142802422009108809443020c0814168021000a280103878680a80131a4a060051428a110c083004884048447248284dc0e204905160230c0c00607001245cf001e7020b320806061030302004120010480041400106),
  (0x64c56234570c96192424283808080808080ff, 0x501c08023080161f009106c1103205060418e49052da0844886220490516020102c528062c44320265000e810201c0040b00c8308910c02d84000c30400b0a50180364814d20ac889006c90680220604180092220058080233603002008c0814103608819060080700049139a0102050402642b9104b924159900801d040483101218009089f6001f9040fb80039c080cc820181840c0c0800a2801422004120010480041400106),
  (0x64c56234570d149a2424283808080808080ff, 0x22844430184200585300c360300102821290e82d408831403020c0601c0018608016010282100467d200403a0800514893011002c000c3092702d81044508a360300a590564c020c083020505a0084fb000f780079e002cf801fa040f38105db000c9820181840c0c080124401814004120010480041400106),
  (0x64c56234570d15192424283808080808080ff, 0x14c030200584508a338046400b08a11168021060308a690520a48055c0c9f0234b4116540802f0401502800922d80c0040a0880160006180203400248ab0904274152e81114580b401800a84400e82104288120c4025440102a39a0106041810282100467d80059f003f408127c10f3a001dd001ce040181840c0c0800a2801422004120010480041400106),
  (0x64c5624c370d131c2424283808080808080ff, 0x30502),
  (0x64c5624c370d16162424283808080808080ff, 0x30502),
  (0x64c5624c570c931c2424283808080808080ff, 0x30602),
  (0x64c5624c570c96162424283808080808080ff, 0x30602)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22920000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x64c5624c570d131a2424283808080808080ff, 0x30602),
  (0x64c5624c570d15162424283808080808080ff, 0x30602),
  (0x64c5624c570d190e2424283808080808080ff, 0x30602),
  (0x64c5624c670c531c2424283808080808080ff, 0x170500a81c0442a03110803038009220081c010188080c40204cf68009b70049b8434d8210028a5b5002da0406c410c9040648102240189200c004120010480041400106),
  (0x64c5624c670c56162424283808080808080ff, 0x1cf001),
  (0x64c5624c670c929c2424283808080808080ff, 0x13f00106c1426207000618c8814a6811985808a30313320311b81d36081990200181c0049100145244c05372018b9049ad0412d2080632200b112a9054164500b6028114125a4129214122602891060422a060e08d49057128182d80991029022880018600588944e0461602300511042a32011000618f884088dc0d990200181c0049100145040905900842880e02d80a0450460430081c11002c000618009224a4065b4085a920b4d8206640200145244c0592208300510018604090590088c80060040e266412cc820004120010480041400106),
  (0x64c5624c670c96152424283808080808080ff, 0x8120b2011000514c002624013000c30cc81002422352414c084402058ab804c5c826de003ea01175208ecc806e6403f208199904f780039c0816b40035a083320800061801222004120010480041400106),
  (0x64c5624c670d119c2424283808080808080ff, 0x652200158288218230218040e0880160010380018600588ad28204d0a04b48253404000c30a250200c0e00248b242080051410241640213200194d020004120010480041400106),
  (0x64c5624c670d129a2424283808080808080ff, 0x12430806222081c153208c0d6044d431584c2a466169b0419488030a0a00741244c059008430218001860201189301dd50818ad40c54e074d82020c500188a324601921800601c448c22246054c030ca44000741244c04b1905300513260101b0514c0a09120c01ac0820704006188205464003244c0594880a601824d41421150062280030c289c09d2820c9804302181802896620a93905c90c010628003a09900842005848980b20108006180804600145020118204826ec003260800124401814004120010480041400106),
  (0x64c5624c670d13192424283808080808080ff, 0x61410),
  (0x64c5624c670d14962424283808080808080ff, 0x6a410),
  (0x64c5624c670d15152424283808080808080ff, 0xd6804300512c8c1195020400b00541802a050a1038600a259182640a0995020400b00541802a05003604d68043005128941144a05900880028a04023000c301008c102417b8007e4103ce8006f4007381000061801222004120010480041400106),
  (0x64c5624c670d188e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c56254370d129c2424283808080808080ff, 0x24243ae882005a110c04501a050006180081c000c300c4454d010c918003d0832420912302b4a08da60400ec054d010eb001e1203184a464352305a1803c820168451220c03b010340c060438505220081c336081d104000618491813a2040e1a00618183040a000c3002c440181c0049153408060a0830502004120010480041400106),
  (0x64c56254370d16152424283808080808080ff, 0x1d00280846200d8201418920288900c280064414a201c0a0014380403824051000c306081420251040a30110a8108a200d81002488ab0534608807028240510108c405242a390403508a9c010020581808a040608108c4026500102c240509d0120704a01808a1002c1d11000d422744021c241000c3001b020049118205080944101821004a73c007dc0014e040182820c14080061801222004120010480041400106),
  (0x64c56254570c531c2424283808080808080ff, 0x1503806b2003582022150188a00c44200b11008d1000618516023040a006070012454d4200028a5360870408801038020310101880409917209004120010480041400106),
  (0x64c56254570c56162424283808080808080ff, 0x1eb000),
  (0x64c56254570c929c2424283808080808080ff, 0x112208),
  (0x64c56254570c96152424283808080808080ff, 0xec800),
  (0x64c56254570d119c2424283808080808080ff, 0x2b4081a050005140081c200310084c40051400b1800850802c44006181004a000c30d38424dc2134e08da50474520b4d010c918064841224604d25038910614508802c44a250430c0c28940800c30e88104918160013000618516023040a00851003038009226928180893002c44a250430c0c28940800c30e88104918160013000618516023040a006070012440214406830080250205054d020004120010480041400106),
  (0x64c56254570d129a2424283808080808080ff, 0x112208),
  (0x64c56254570d13192424283808080808080ff, 0x1a814692304491813a2040a2c046089000e0a104288c10280680c004911002c0006182009400e81081610128a001238011a2008d0a28145100c2400e10300e0128a0094420091c008d1000618800c4c1022008132980c060884001860048e003a08090620601c20031208150205825100e648820a2c21820c0c102444030b04018801c2040381002c08214409450021310201c00468802342400e131038c80160801c2c1022608033a8106410a21004a28150a4403992140490a1448833040194c06002034008131d10200030c28b01187040c10280092200e8101a0a00d018006181004a040a0800a2801422004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23560000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x64c56254570d14962424283808080808080ff, 0x1cf001f9040fc42079c083cd80076c00336080012440180c004120010480041400106),
  (0x64c56254570d15152424283808080808080ff, 0x115208),
  (0x64c56254570d188e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c56254670c529c2424283808080808080ff, 0x214c0081c5350835408aaa1455442203108800a29ae041594829c6081242880181c004910188881e8800c4220482c018888044900224200c0e002488100e00f4400028a031088120b002248020311c60101ec0007602004120010480041400106),
  (0x64c56254670c56152424283808080808080ff, 0x85d0303b0864022021150006180660a212609640280cd02102c10c00702070810382744400c1c10c114001b02200580024889f803ce04126e10d36087f400000514a7a0053c08364101b200407b0001d8080061801222004120010480041400106),
  (0x64c56254670d12992424283808080808080ff, 0x40b08219823040a1042890038492144411c1280150128a006228490a20188a00449002242102c10c007020705900c0480266500a3244111230200186040e086003820584102c1640223200180061866c10a81511891460c0588006400892100384410a274402280150128a0a8844502a21822816130bf088074440007408c1061900c01800e08161040b0590088810616400310038400618011210201c080160b2905c9140248c100c450e8820208511002c04012820582ea140a48c116130af48807444065220104704608a020851081608c112192300c910418540860038923027444002d8400e430608a0304480068712460492182c8060040e086003820584102c102d8085682adc820592823a2082246109210c30448002ca08016020094102c20802505682a453230a991b7208164a08e88204a41402d8400e43001238491810c007040b04062280018610520821150205821800e054c8d64a09900c004a282815100c444801c2040387d02009b06260830200582c941320110108a87444002d84124305900c000186040e086003820582e4051c48830006180b60215a0a9002c16520a09450400e11560a4128a03001c502a2322181290c001a1c66c10b7208129050400b0183820101a000618062287441010428820118006180ac0ee403001e0a00b60205a0c0188a0600389230203b04001863c09061581dc806003c14016c040b418031140c007124604076080030c78120f990411480c2085108025040b042b5030311401c862045041038805b010422a019038b09851800e7c020fe1100c88a020851081608c1120cd82130a811b6045d10404d8314a40601d8088a6474c030891810c0070c2a0468850502a21820c002471cc023a6811025140080d00061849182448830006180b60203b0103c088110a80484c01124008909d102061c103040a00248800a2801422004120010480041400106),
  (0x64c56254670d14952424283808080808080ff, 0x6c08c1060608a02005808161040b0590088c002628941060e0801b02304180014500ec040484c38e1001492000c318e241744102885108094590084c002653c081d1008074220602c0290880a49002258010aa00186000a280a43038a18014921442883001c05218009108048a05d821aa8118c0070048846350321b81814922aa05290344744102885129e04190044481a20c1c10100e00051400a1c3a2040c106060814481a20c1c10100e00051400a1c3a2040c10606081400d8155482400c30024420203461890d510894d022591826889100a490a21440521810128860e0830702200586402106003990044c800661890c0a4840807026c18ac2c14c1061550830602c53c0080a48547202f84403a2200c11200406820251040e0a001906ac1058682822152200980a430a781003c08944a0800514024267a900460038a250202034101288207043001c102c164022000c304d8310030c25203144a040f41003b010c1830c10600524800a1c0201c000c318004c8802653c00944a080b6020028a01d8081e0440885402426009140048846b4117440818205001245ee001e7800f381040061801222004120010480041400106),
  (0x64c56254970d12962424283808080808080ff, 0x3a2010c110860814280511410c0a0860301841820a041209d1008500a21820a1002c02090420094cf020fe40079e003f8081c7820f36001db000cd820182880c1408012440180c004120010480041400106),
  (0x64c56254970d13152424283808080808080ff, 0x1d1008608840030c006c08c1028500a228218141088a01446081403406002488c1028009220030c1410c0a0844301841820a041209d1008500a21820a04120840129f8081182880c14080061801222004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23600000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x64c56264370c531c2424283808080808080ff, 0xa681102e062246040181c0049153508000a29ae041a6c10fa8100d20a169020c10220040e0080c404062010265a40412920861018004120010480041400106),
  (0x64c56264370c56162424283808080808080ff, 0x1eb000),
  (0x64c56264370c929c2424283808080808080ff, 0x94904),
  (0x64c56264370c96152424283808080808080ff, 0x94904),
  (0x64c56264370d119c2424283808080808080ff, 0x92104),
  (0x64c56264370d129a2424283808080808080ff, 0x5b00400c44592300c90a01464132420801d02891815b0080801616c01003111648c00a32099210400e11448c0b24209040e0030315b00432418001c228106110628021144a211c020345301822460451422b6004176085d28233620928e102c84500c0c4ed010200580cdc04130c16c0200028a0802602030402242183817b80075c083ed00076c003260800124401814004120010480041400106),
  (0x64c56264370d13192424283808080808080ff, 0x4068c106060821082920104940341401a030016500092282070200310084c40426201026530182d804004262c102201a03001244400b0001860802604013010182f70006b810000a2801422004120010480041400106),
  (0x64c56264370d14962424283808080808080ff, 0x1ed000),
  (0x64c56264370d15152424283808080808080ff, 0x1ee000),
  (0x64c56264370d188e2424283808080808080ff, 0x1ed000),
  (0x64c56264570c531a2424283808080808080ff, 0x5c06024150188a00c442024a1010188080c40204c67c00a3e4050f20ac9820183040c18080124401814004120010480041400106),
  (0x64c56264570c55162424283808080808080ff, 0x1eb000),
  (0x64c56264570c919c2424283808080808080ff, 0x6904),
  (0x64c56264570c929a2424283808080808080ff, 0xd820),
  (0x64c56264570c93192424283808080808080ff, 0x8d1198181820c0664400a88772460112302b400c15540c2ae06094500091c1002c1001880234400e81008130100e0009220640a23a41599008cc810064180251081902855503062a11a60640aa85680188918102a072980c786804e6220f3810004099f40812aa81855c0c04688cc4428a1915a00a1440399230004a2102a07224605680182a891b320401b2400c8303040e1a70441b044510a8208510024880247002344011a108026027452714801891401ac1304181100c2011a22003110ca8a05542c10220121100409804860a6031a003101288582048c100635120c82904848840ab8195448c01650848840a991b120501906069c113040e0354081b044cc804001860802602050401d0203406332080e2c0071410183040c180800a2801422004120010480041400106),
  (0x64c56264570c94962424283808080808080ff, 0x19f003f2081f8840f381040da05ed000e6c0033208264c0132208183040c1808012440180c004120010480041400106),
  (0x64c56264570c95152424283808080808080ff, 0xce800),
  (0x64c56264570c988e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c56264570d119a2424283808080808080ff, 0x8dc44831400b430c90413b4042d804000514891815b004060430102827280a0201c0130c001d023080e010989001880030cfa0049012880061804068a6030280170100e00030c02034008510042856c02087114c48c21246040030c20ac10360a00d444400b0d004a2086111f00ac980405c8213608ed003168090182485b004003a051230208141080263f8002cf801fa040fb4001db000c9820183040c18080124401814004120010480041400106),
  (0x64c56264670c519c2424283808080808080ff, 0x14d821a2a1118584000c31454228910601848802070cd82126e10a48c10188440030c00b11001452246043001c2025164021320019454224918218584018844006180018600588800a29123021800e5a4080c2061690103080c01a4100303806902004120010480041400106),
  (0x64c56264670c529a2424283808080808080ff, 0x1123029110c25a4086003886545062280085300449086543490a2448c0a44430969021800e219515242880c450010a60201c0044900406276a008018610ce06e941100e8200145080944005142005808026083140710301800e03114009284103820845440032000c30418a020058001451d282284982432a29062808016000514202512003100928409054490a248980a400b1cc84149182448c0a2441851622024a248980a244187182030311001450e20603001c0622815608d242880214c2025164021220099226080358100916000c30e941162c8122817400a280807003b81024150080c4a25443001c3154080ee0409054062280085310ca8692144512a21800e18aa0407702490a2024150188a00214c04038010189da8020061843381ba504403a080051406e100422a11603b020c2c800620070883140108a82005810128800a28800c4e70209460a12428806b020482a012508080c4022420112432601018844694310030c219c0f246003001c49181648821246080030c031113260800124401814004120010480041400106),
  (0x64c56264670c53192424283808080808080ff, 0x400e11002c10018802344081c10c0070c0070410a2400e11002c0201180234200186018c88110a8400b040062080260150380092202a21010188080c40204cc9040648102240189200c06a0803408800a2801422004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23240000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x64c56264670c54962424283808080808080ff, 0x38806101288e2018404a24006213708480945900c088026240130a984608070010aa0101880da040905c2ac118201c0042a8049426ac80a56412e2046710300368100145244c058e04566c02840e091b20a9590438c100c0070100e0040620028a01908bda003f2081f5040f3c0079b003ce04166c10fe4003e21000e44007208039008012440180c004120010480041400106),
  (0x64c56264670c55152424283808080808080ff, 0x1001885081c004911800e0c21443001cc806020031080161f108135a08814908080c4040620102a7b80079d003ce041fd0006c82000061801222004120010480041400106),
  (0x64c56264670c92992424283808080808080ff, 0x84a88600381038204a281002c2400b009450c80600048e000c300030c081c10c0072d0061680a01800e448c0a44430923048910618584016c20012380030c000c33a130201d04208511800e12421990088c800660850ad0061aa44111b819c22806003810382432a29ad0412d20892144c90c01002c10018841482c804460850ad0061226020091c248c1224418d490505b01330110024700030cf60201a60c446e06600381800e081a4040131900c0e7020985840190600061804038652012041840b61005b01330300c2c21900c00030c13228016830600380122c640222041859000c400e1042e832018001c1440062084a88128a09210c00594000c3016830aa451020b1042e83201800945000e0a0402315682296904109510364800c6440807003b8148980b29101900880845400705082144600a808046001862744120b6026606064030000c3020682e7020942070c2c04237031800e040e0be81001730300d0e02514003828410a218d0602514060e0920058c80c14488339c082e941106c900201c10018892182c80602007082070592042c8022025140d38221730330b08185808006189230220851040e12744129c905fe00048c88803829dc800fc040770103e010768028c7021a5a41244c04923048910673810446e060030c30b010c0073290098e0430018602d8099900817b01c806040830b291019480404a286a8146d00603001c10341040e0a401a1900c081061480160d38234d82183981c3428e244180d12203582018c88901a1900c020a481002c0207040030c05b01332010a1038614182085164021003829f408091304001861290192b208c804220031003438414820018633201016c200b602660606403005143acc80405b0802d8099818009450c8060040e09a920a00b280091c105208c10380030c34e088c007040d05ce04130b080018600ee0420098ca4402520332430190088c702182d80bb900114b2004a280070520a6469690403b816484100c645d490100e0a448831a920b45123b401400186046e0722602c91800c007224605020c26a4c0fa104688347f4080208510368a0901a0801c24a40602d06082144063226a4c0e403020418415b05c8060408308128a001a1c00e0a10428820708200984b482248c1224418d4905b400c02d809910280030ce7020aa90652901992208c8044640030901a0206820ad06e40302041840945000e0a104288201193620911b81c898095482b8e04349182448831a920a4532326c148368a1290180b4185520ca48433201119000c005941ad0412d2080770203191185841d2822cc81006c900320c0012452806815a0a914c8e900d0c8814c70219ad0412901807702491824488300d6080245803191010589990200d92004a28002488100e0103820804664030354883680601800e040e13201819004818d820c1c1060038e845104a28010589990200d920004910201c39c0832806815a0a914c8e900d0c8814c70219ad0412901807702491824488300d60806322020b13320401b24009450004910201c0c2c2000618a6830c488339c082cc80404831007410090c00030c0242220031224605200581800e1800e0821440123880064000c310018800618081c11002c0bb04213b0309b81884a88600381038220058640300128a001d020403800248809088022480112133208000a2801422004120010480041400106),
  (0x64c56264670c94952424283808080808080ff, 0x26e10a52033203045081c00d06006c08991400b60205211322053200900244220251640e03201100061883981b320429b043903041800e040e0840d1020682200586402101486000618c8006001453d4022ea411e7800dbc0079c0836b40035a083320800061801222004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23880000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x64c56264670d11992424283808080808080ff, 0xad0640c6440092220058001860080d12c0482299181098800c3004068a6030002488100e0021424006205cc0d2d2084148203b815a0062d012020098b6008448c08600396c020b601064841016a043001c891815b00412d20990084fe0007d020000a2801422004120010480041400106),
  (0x64c56264970c53162424283808080808080ff, 0x49420203101018804099dc041cf020f740075e0038f80147c80fe02071e082cd821f58001710400f60007904183080c1808012440180c004120010480041400106),
  (0x64c56264970c92962424283808080808080ff, 0x29888180a807228010a614340b0009860038282185a00c0100e1e90103c60884bc0c0360801b0200d820121800061804844011216e81073c083bb001e7800fe02071e083ed000e6c0033208264c0132208183080c1808012440180c004120010480041400106),
  (0x64c56264970c93152424283808080808080ff, 0x143408c00700092203406454c0c60830a201c0358201cc08190614d82118382608c10128d005342c10420320502090408462040380121830408830418c1006001453f0022504307c208fe4007f010379400664101c5800e282007904183080c18080061801222004120010480041400106),
  (0x64c56264970d11962424283808080808080ff, 0x1ed000),
  (0x64c56264a70c52962424283808080808080ff, 0x1f9000),
  (0x64c56264a70c53152424283808080808080ff, 0x8d10080c404062010267e8003f0101b208003d8001cc080061801222004120010480041400106),
  (0x64c56264a70c92952424283808080808080ff, 0xdc800),
  (0x64c56264a70d11952424283808080808080ff, 0x2034534088110a80484cc11216089129284402454410c1041608401312c048d80605b0083000980061802924008930080d149422960246c030060c2920058b60106120a30009805248011260101a1b1040616100030c1420c124a0569410893825b0081b10409250430b01001450c28443001c3ca08b62040a1028009226c4101420c0600396c040a6030362040a1028009220203400850804289ed001fe0007e02000061801222004120010480041400106),
  (0x64c5628c370d160e2424283808080808080ff, 0x1cf000),
  (0x64c5628c570c960e2424283808080808080ff, 0x1cf000),
  (0x64c5628c570d150e2424283808080808080ff, 0xcf800),
  (0x64c5628c670c560e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c5628c670d148e2424283808080808080ff, 0x1cf001),
  (0x64c5628c970d130e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c5628ca70d128e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c5628cc70c928e2424283808080808080ff, 0x80e0010480041400106),
  (0x64c5628cc70d118e2424283808080808080ff, 0x1dd000),
  (0x64c56294570d148e2424283808080808080ff, 0xed800),
  (0x64c56294970d128e2424283808080808080ff, 0xed800),
  (0x64c562a4370d148e2424283808080808080ff, 0xed800)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++ b8.map Prod.fst ++ b9.map Prod.fst ++ b10.map Prod.fst ++ b11.map Prod.fst ++ b12.map Prod.fst ++ b13.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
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

private def checkK (kA : Nat) : Bool :=
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97) && pA.elem 98 && !(pA.elem 112)) then true
    else
      (chooseList poolD kD).all fun pD =>
        let a0 := countBit pA 0 + countBit pD 0
        let a1 := countBit pA 1 + countBit pD 1
        let a2 := countBit pA 2 + countBit pD 2
        let a3 := countBit pA 3 + countBit pD 3
        let a4 := countBit pA 4 + countBit pD 4
        if !(a0 ≤ 2 && a1 ≤ 3 && a2 ≤ 4 && a3 ≤ 4 && a4 ≤ 4) then true
        else
          let r0 := 2 - a0
          let r1 := 3 - a1
          let r2 := 4 - a2
          let r3 := 4 - a3
          let r4 := 4 - a4
          (chooseList poolY kY).all fun pY =>
            let y0 := countBit pY 0
            let y1 := countBit pY 1
            let y2 := countBit pY 2
            let y3 := countBit pY 3
            let y4 := countBit pY 4
            if !(y0 ≤ r0 && y1 ≤ r1 && y2 ≤ r2 && y3 ≤ r3 && y4 ≤ r4) then true
            else
              (genSubsets poolZ kZ (r0 - y0) (r1 - y1) (r2 - y2) (r3 - y3) (r4 - y4)).all fun pZ =>
                checkTuple pA pD pY pZ

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private theorem checkK_2 : checkK 2 = true := by decide +kernel


set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && pA.elem 98 && !(pA.elem 112)) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA - 1) (_hfD : (true) = true)
    (hY : pY.Sublist poolY) (hlY : pY.length = 5 - kA)
    (hZ : pZ.Sublist poolZ) (hlZ : pZ.length = 5 - kA)
    (hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 2)
    (hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 3)
    (hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 4)
    (hd3 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = 4)
    (hd4 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = 4) :
    Impossible (canonPack (pA ++ pD ++ pY ++ pZ)).2 := by
  unfold checkK at hok
  dsimp only at hok
  have h1 := List.all_eq_true.mp hok pA (mem_chooseList hA hlA)
  simp only [hfA, Bool.not_true, Bool.false_eq_true, ite_false] at h1
  have h2 := List.all_eq_true.mp h1 pD (mem_chooseList hD hlD)
  have hle1 : (countBit pA 0 + countBit pD 0 ≤ 2 &&
               countBit pA 1 + countBit pD 1 ≤ 3 &&
               countBit pA 2 + countBit pD 2 ≤ 4 &&
               countBit pA 3 + countBit pD 3 ≤ 4 &&
               countBit pA 4 + countBit pD 4 ≤ 4) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle1, Bool.not_true, Bool.false_eq_true, ite_false] at h2
  have h3 := List.all_eq_true.mp h2 pY (mem_chooseList hY hlY)
  have hle2 : (countBit pY 0 ≤ 2 - (countBit pA 0 + countBit pD 0) &&
               countBit pY 1 ≤ 3 - (countBit pA 1 + countBit pD 1) &&
               countBit pY 2 ≤ 4 - (countBit pA 2 + countBit pD 2) &&
               countBit pY 3 ≤ 4 - (countBit pA 3 + countBit pD 3) &&
               countBit pY 4 ≤ 4 - (countBit pA 4 + countBit pD 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle2, Bool.not_true, Bool.false_eq_true, ite_false] at h3
  have hz_mem : pZ ∈ genSubsets poolZ (5 - kA)
      (2 - (countBit pA 0 + countBit pD 0) - countBit pY 0)
      (3 - (countBit pA 1 + countBit pD 1) - countBit pY 1)
      (4 - (countBit pA 2 + countBit pD 2) - countBit pY 2)
      (4 - (countBit pA 3 + countBit pD 3) - countBit pY 3)
      (4 - (countBit pA 4 + countBit pD 4) - countBit pY 4) :=
    mem_genSubsets hZ hlZ (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 := List.all_eq_true.mp h3 pZ hz_mem
  unfold checkTuple at h4
  exact SetTree.mem_all certTree_all h4

private lemma base12_in_target (k : Nat) (hk : k < 4) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base12, ofMask m ∈
      (insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {0, 3}, {1, 4}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))) := by decide +kernel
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
    (hdeg : ∀ a : Fin 7, (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => a ∈ p)).card +
      ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card = 5)
    (hsubP : ∀ t ∈ A ∪ D ∪ Y ∪ Z, (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {0, 3}, {1, 4}} ∪ (A ∪ D ∪ Y ∪ Z)), ∃ i, L i = r))
    (hkA : checkK A.card = true)
    (hfilt : (!((filterPool poolA A).elem 97) && (filterPool poolA A).elem 98 && !((filterPool poolA A).elem 112)) = true)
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
        (fun t => (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) =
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
  have hPdeg0 : (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 3 := by decide +kernel
  have hPdeg1 : (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg2 : (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg3 : (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg4 : (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 2 := by
    have h1 := hdeg 0; rw [hPdeg0] at h1
    have h2 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0
    omega
  have hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 3 := by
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA2 h0out hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => h0out (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hf1 : (filterPool poolA A).elem 98 = true := (elem_filterPool_A 98 (by decide)).mpr (h98.symm ▸ hbr.1)
  have hf4 : (filterPool poolA A).elem 112 = false := Bool.eq_false_iff.mpr fun h => hbr.2 (h112 ▸ (elem_filterPool_A 112 (by decide)).mp h)
  have hfilt : (!((filterPool poolA A).elem 97) && (filterPool poolA A).elem 98 && !((filterPool poolA A).elem 112)) = true := by rw [hf0, hf1, hf4]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 :=
  R38Unit21Proof.solve_all
