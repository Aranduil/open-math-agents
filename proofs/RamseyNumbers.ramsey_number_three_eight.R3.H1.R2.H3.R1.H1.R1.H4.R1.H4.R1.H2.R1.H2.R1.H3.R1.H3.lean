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
  (0x70c92634370c961c2424283808080808080ff, 0x50502),
  (0x70c92634370d151c2424283808080808080ff, 0x50502),
  (0x70c92634370d161a2424283808080808080ff, 0x50502),
  (0x70c92634570c951c2424283808080808080ff, 0x50602),
  (0x70c92634570c961a2424283808080808080ff, 0xd820),
  (0x70c92634570d151a2424283808080808080ff, 0x50602),
  (0x70c92a2c370c961c2424283808080808080ff, 0x30302),
  (0x70c92a2c370d151c2424283808080808080ff, 0x30302),
  (0x70c92a2c370d161a2424283808080808080ff, 0x30302),
  (0x70c92a34370c561c2424283808080808080ff, 0x141410188440b018004120010480041400106),
  (0x70c92a34370d149c2424283808080808080ff, 0x3000e1414086060830302004120010480041400106),
  (0x70c92a34370d16192424283808080808080ff, 0x18e040),
  (0x70c92a34570c551c2424283808080808080ff, 0x81c009510080c40205400c0e00248be6002b5209a7c00fc42071e0830f821e5c00001450188456b800283811800706061030302004120010480041400106),
  (0x70c92a34570c561a2424283808080808080ff, 0x24a1010188d60280c44200e820014508012800618202c1040a08d60280c4224a381a88071284506205418106040a0840118b6209e7020812508080c402058f9040d26080a0e046001c181840c0c080124401814004120010480041400106),
  (0x70c92a34570c949c2424283808080808080ff, 0x1cf001),
  (0x70c92a34570c96192424283808080808080ff, 0xe3820a004c00e0a0099081b0440c83038e082801300382802642004917d80079e003f0881a7c00fc8204b682209062f7000240920090c002058e7020532080a0e046001c181840c0c0800a2801422004120010480041400106),
  (0x70c92a34570d149a2424283808080808080ff, 0x16829080b0c20600290c2001c002442c20247c0605284503020c00e820014508012800618202c1040a0a911800b414c20600290c003a09000e00028a038980100e0040680521802d05003a094b410a480a02d442921218e141020340290c01682801d04a5a0852405016a2149090da1804508a16c6026590512d82a92c10b4a060c0388a1114202c0168280a430e988094d40ea428742942a4c200101a3e420201d040028a586417a4207525038205410160aa4a0784048500260101a000c30a004c012212508a0604181028210046526080a0e046001c181840c0c080124401814004120010480041400106),
  (0x70c92a34570d15192424283808080808080ff, 0x3b01063020c10046040a23e030362905a8a81d2e402950200bc100540a38a41522e06e25047100a009510040a984060a7c00c3e084a0e046001c181840c0c0800a2801422004120010480041400106),
  (0x70c92a4c368c961c2424283808080808080ff, 0x30502),
  (0x70c92a4c370d131c2424283808080808080ff, 0x30502),
  (0x70c92a4c370d16162424283808080808080ff, 0x30502),
  (0x70c92a4c568c951c2424283808080808080ff, 0x30602),
  (0x70c92a4c568c961a2424283808080808080ff, 0x30602),
  (0x70c92a4c570c931c2424283808080808080ff, 0x30602),
  (0x70c92a4c570c96162424283808080808080ff, 0x30602),
  (0x70c92a4c570d131a2424283808080808080ff, 0x30602),
  (0x70c92a4c570d15162424283808080808080ff, 0x30602),
  (0x70c92a4c570d190e2424283808080808080ff, 0x30602),
  (0x70c92a4c664c561c2424283808080808080ff, 0x1db000),
  (0x70c92a4c668c551c2424283808080808080ff, 0x1f3001),
  (0x70c92a4c668c561a2424283808080808080ff, 0x125080aa8401d0228c06012508080c402058f9800fc820460e045001c302881814080124401814004120010480041400106),
  (0x70c92a4c668c949c2424283808080808080ff, 0x1228670100020711c82018381140070c0a2060502004120010480041400106),
  (0x70c92a4c668c96192424283808080808080ff, 0x47208060e045001c3020a18140800a2801422004120010480041400106),
  (0x70c92a4c670c531c2424283808080808080ff, 0xe0218010380049102e03016038a5602062111810535a0403070249006140070c0a2060502004120010480041400106),
  (0x70c92a4c670c56162424283808080808080ff, 0xd7800e3c105a6413db000e98046b810060e045001c30288181408012440180c004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x70c92a4c670c929c2424283808080808080ff, 0x81c110025000c302048208046012111aa0198f02187c10b5c0252e413d5008d7800ecc807e21038f04159904f36002bb0014c82018381140070c0a2060502004120010480041400106),
  (0x70c92a4c670c96152424283808080808080ff, 0x31e082d3209ef0000121839c080f22083818253208060e045001c302881814080061801222004120010480041400106),
  (0x70c92a4c670d119c2424283808080808080ff, 0x3d6003f2081c20607c42071a0818d02018381140070c0a2060502004120010480041400106),
  (0x70c92a4c670d129a2424283808080808080ff, 0x2154420298081c1100250180700905407221300171244189210c4918164228329081f0881ca4401250741b018103822004a0300e0120a80e4428a4503001725304409054a4c2045288b090889484451304001860a3019f20095b104bc8821200989220c513017e8007e4103ea041e7020e188812461184048010a6000c300c451ce0412ac82d76002ab0080622294c110241529308114a22c242225211144c100061828c067e8007e41029220cc30217c80256c412f2208f5020f381040c4500224201124526100130c00984448026208a204053010382a4c20026181001911e84174a08a8984144c059484028c0604023000c300224204038040e0880128006180804618105020704400940030c04023003a081008c1024152608060e045001c302881814080124401814004120010480041400106),
  (0x70c92a4c670d13192424283808080808080ff, 0x9a81181a0309283a01d04d8811ca4088128a196040ca4102580a060e058402801026610181240185001c3020a18140800a2801422004120010480041400106),
  (0x70c92a4c670d14962424283808080808080ff, 0xf5008ec880d64605910c08ac0228980804a89840604a806416280c0828118844b90480186040904800c80030c7a8044036080030cd9101ac8c0b2a081158045130125403308181000e003b060466088116010382290a62c8c0a2b008a260200d81014133081409004c0030c200320100e00245001221181050409041008cfd000fc82072b0000a4308ac1065402060e045001c30288181408012440180c004120010480041400106),
  (0x70c92a4c670d15152424283808080808080ff, 0x1190740a484014380b126eb408120385840a0012a2008153080c0d200c3020a100250207040061810241009510040a84641d029210050e02c49bad020480e1348030207040061800d8152a04250861852400601c01490802870006184006461030004a880205480070181050409041008cfd000fc820460e045001c302881814080061801222004120010480041400106),
  (0x70c92a4c670d188e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9322c370c951c2424283808080808080ff, 0x30302),
  (0x70c9322c370c961a2424283808080808080ff, 0xd820),
  (0x70c9322c370d151a2424283808080808080ff, 0x30302),
  (0x70c93234370c551c2424283808080808080ff, 0x128e06cb4110028a03108bd6001c9020283811800706060830302004120010480041400106),
  (0x70c93234370c561a2424283808080808080ff, 0x49424a581240d08d60300905406211001453e30023010c080c1100263e110235905a6c10812508080c402058e5020141c09840306001c181820c0c080124401814004120010480041400106),
  (0x70c93234370c949c2424283808080808080ff, 0x303800922010aa72030184430048448007042830b92101c901005211324062a0947c90083824828013009089000e0208580058c1920304068205a0c6781066b0432d8207190494988c020700244200b11278116b01460e144e590070c82184431000e085061029088048840162265a0801211390181c9080e480832406184c043010c080c172404292061a48048a4827c0a0460218006182004c00145080d04101821004673c0071e083c9020283811800706060830302004120010480041400106),
  (0x70c93234370c96192424283808080808080ff, 0x2a8c2412885000e0012a60074086d20a13703a8851f0428a94060c26082095102d06000c314a01884058728083901414a09006c905260c4012454b410f9100f2808184c1000618f1104f4480ea2c07d0283a8911c5241060218400981004604060a9b04204844e5020141c09840306001c181820c0c0800a2801422004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x70c93234370d149a2424283808080808080ff, 0x10d8236600c02d40803a05d208367104730020b4c07ce20012784842288c8c532d820c2060400380c216061038c20600201c0096840c0386710402d440e2c406103830858008552001c18e045a93018261139c4014f0113824813d0446b20a04b42a60501842c0c20700b510025a10300e0042a9109428846153c0452c28a7049032314cb608308181000e0c2024101a08c20700b51005a8102a50a109452d820884a10101a2a0947840482034100186004884610b03081c02d440096840c038010aa44250a211854f0114b0a29c124080d046462996c102c051308181000e00030c009109400980b4141808604060a90545080b005a0a610300211443010c8007000951003a08006182004c00145080d04101821004673c0069e0434d820e6020730080a0e046001c181820c0c080124401814004120010480041400106),
  (0x70c93234370d15192424283808080808080ff, 0x1cc0100030c01213001244b2504c2422492113480194d2200691102a1129b0430f821048317b800004a8802054e6020730080a0e046001c181820c0c0800a2801422004120010480041400106),
  (0x70c93234570c551a2424283808080808080ff, 0x180070a0c04303081818102c0c003a08005140621102c0500124401814004120010480041400106),
  (0x70c93234570c949a2424283808080808080ff, 0xd820),
  (0x70c93234570c95192424283808080808080ff, 0x6001c283010c0c20606040e8400741003a01000a2801422004120010480041400106),
  (0x70c9324c368c951c2424283808080808080ff, 0x30502),
  (0x70c9324c368c961a2424283808080808080ff, 0x30502),
  (0x70c9324c370c931c2424283808080808080ff, 0x30502),
  (0x70c9324c370c96162424283808080808080ff, 0x30502),
  (0x70c9324c370d131a2424283808080808080ff, 0x30502),
  (0x70c9324c370d15162424283808080808080ff, 0x30502),
  (0x70c9324c370d190e2424283808080808080ff, 0x30502),
  (0x70c9324c568c951a2424283808080808080ff, 0x7804),
  (0x70c9324c570c931a2424283808080808080ff, 0xd820),
  (0x70c9324c570c95162424283808080808080ff, 0x30602),
  (0x70c9324c664c551c2424283808080808080ff, 0x1f3001),
  (0x70c9324c664c561a2424283808080808080ff, 0x84450081209646040b01c878188350c1310509880c52581a52c0803a08005148cc8281988a960280d4304a58166208003a0800514cc402000c32d602363411f9100fc8205b4413db000ed004389801c4410307026100c140070c0c2060602064820320880124401814004120010480041400106),
  (0x70c9324c668c551a2424283808080808080ff, 0x12508080c402054bd80099d0440ea211f801f9040c3e087b60015b8001838101f4000f2085001c303081818080124401814004120010480041400106),
  (0x70c9324c668c949a2424283808080808080ff, 0x48a19c0408e41038980060e045001c303081818080124401814004120010480041400106),
  (0x70c9324c668c95192424283808080808080ff, 0x8e4100c1c080f2085001c3030818180800a2801422004120010480041400106),
  (0x70c9324c670c531a2424283808080808080ff, 0xb01c0482a031140188840b01c0482a03108803a080494202031010188040990f8211838101ac09240185001c303081818080124401814004120010480041400106),
  (0x70c9324c670c55162424283808080808080ff, 0x6bc0075c0838f04187c10f6c00060e045001c30308181808012440180c004120010480041400106),
  (0x70c9324c670c919c2424283808080808080ff, 0x6904),
  (0x70c9324c670c929a2424283808080808080ff, 0xd820),
  (0x70c9324c670c93192424283808080808080ff, 0x40e08090880204c040380024880d019940a03020c081208801311d82104a2865810329041168208b4020c1c09240185001c3030818180800a2801422004120010480041400106),
  (0x70c9324c670c94962424283808080808080ff, 0x591817a804000a292a41006418006c1000619f2201f9040e5600014861158208ac0238980060e045001c30308181808012440180c004120010480041400106),
  (0x70c9324c670c95152424283808080808080ff, 0xf3201f9040fc4205e2412307022800e181840c0c040e8400741003a0100061801222004120010480041400106),
  (0x70c9324c670c988e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9324c670d119a2424283808080808080ff, 0xaa4510403844a90a500c5cc0100213108dc0c16a0401d02688868360a12421870308490860101a23f0038e84104c305360821f04232b0379180248c112460584060010a173010060e045001c303081818080124401814004120010480041400106),
  (0x70c93254364c561c2424283808080808080ff, 0x1ab004e390031d8018e4100762000b11000c33860111c9008e410141c09840306001c182820c1408192400c904004120010480041400106),
  (0x70c93254368c551c2424283808080808080ff, 0x2054c602145048802070a201c0540e45940a652086181806a11006072292040030c061117ac00392041c90082838118007060a0830502004120010480041400106),
  (0x70c93254368c561a2424283808080808080ff, 0x31904),
  (0x70c93254368c949c2424283808080808080ff, 0x14342200c0e0034c0012440030c00b1800186292060c260205a180040e1920319e041db800f3c0075e00230114080c1100263e41038f041e590032c82392041c90082838118007060a0830502004120010480041400106),
  (0x70c93254368c96192424283808080808080ff, 0x60a0801422004120010480041400106),
  (0x70c93254370c531c2424283808080808080ff, 0x1eb000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20840000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x70c93254370c56162424283808080808080ff, 0x1eb000),
  (0x70c93254370c929c2424283808080808080ff, 0x10182f8044e9403386411c900805311000c333c0830f8219ac02808908168452c8048a48252d0835e0038f041f68006b6003920412c8202838118007060a0830502004120010480041400106),
  (0x70c93254370c96152424283808080808080ff, 0x63c105c6412d1603f70006b810009089ca04096410141c09840306001c182820c14080061801222004120010480041400106),
  (0x70c93254370d119c2424283808080808080ff, 0x1cd000),
  (0x70c93254370d129a2424283808080808080ff, 0x31904),
  (0x70c93254370d13192424283808080808080ff, 0x60a0801422004120010480041400106),
  (0x70c93254370d14962424283808080808080ff, 0x39e003f2081f8840ac6417da0014d820e6020730080a0e046001c182820c1408012440180c004120010480041400106),
  (0x70c93254370d15152424283808080808080ff, 0xf500848a0530908985208c202453408a550800d42205422536087dc00002054e6020730080a0e046001c182820c14080061801222004120010480041400106),
  (0x70c93254370d188e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c93254564c551c2424283808080808080ff, 0x455088a0430016220028a0040e000619942020540a00607019045eb000d5c004aa01060e046001c28304141808192400c904004120010480041400106),
  (0x70c93254564c561a2424283808080808080ff, 0xd2208),
  (0x70c93254568c551a2424283808080808080ff, 0x12508040a804062c40246200a24f2000030c91c02670803380809c2081838101f4000f2086001c283041418080124401814004120010480041400106),
  (0x70c93254568c949a2424283808080808080ff, 0x910b1009188028984c18816080488588048c40144c940c00a29fa0012810c10026020511f2081001867688024b041258046930034882060e046001c283041418080124401814004120010480041400106),
  (0x70c93254568c95192424283808080808080ff, 0x2aa10320a0090c002544012a1000c3330410e2014c40246200a2c682327900934020c1c080f2086001c2830414180800a2801422004120010480041400106),
  (0x70c93254570c531a2424283808080808080ff, 0x7a8100092840406202031008133f4002d620997c00fc82061f043eb000b5c004a608060e046001c283041418080124401814004120010480041400106),
  (0x70c93254570c55162424283808080808080ff, 0x1eb000),
  (0x70c93254570c919c2424283808080808080ff, 0x6904),
  (0x70c93254570c929a2424283808080808080ff, 0xd820),
  (0x70c93254570c93192424283808080808080ff, 0x4954092461092302c0034300160e0a080d920020b101a03001244080703820a240920090c00204cd70204b208060e046001c2830414180800a2801422004120010480041400106),
  (0x70c93254570c94962424283808080808080ff, 0x481240121835c08232d03036817b40035b0012c8206930034882060e046001c28304141808012440180c004120010480041400106),
  (0x70c93254570c95152424283808080808080ff, 0x12e800),
  (0x70c93254570c988e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c93254570d119a2424283808080808080ff, 0x80708b4210201c2284447051002131330063284112980405c8202118800a29ae04187c10b50c252461092302c2030000c30080d002142e60204a608060e046001c283041418080124401814004120010480041400106),
  (0x70c93254664c549c2424283808080808080ff, 0x38e40010384081c101d840e010820094080464103080c8440c14204422010188048858f0411cc82fe400373001f10809cc0201d808192400c904004120010480041400106),
  (0x70c93254664c56192424283808080808080ff, 0x251029040a2102c14a2052081442009406c1801510818284088440203101d06020119040a2102c11c0240a0039f00838c4146e81000a8840c14204422010188040b1fa000790403c80200ec04c20180649003241000a2801422004120010480041400106),
  (0x70c93254668c549a2424283808080808080ff, 0x720c0308a0207081008c03a0a13d044a00383001c081c10398401cc05880c0061140201a01c431880c0061241c0220c003800618081c10c007040b04075102c914840e08a2071f208110c421c021020119040a2061240308a0c00385001c613016202812009931d0186e1081c510042a80494404034001862c68230670393a804c64140e228400980611412c074e30086001c081c114007080d040c2220018601e4100ea09040a21004a46203208184218842800e0308a0184441038408046081608207051880c8205114007080d040c22806111000c3080130205821004a0c60300da040215400e82012508080c400618c402443618403a0800618001860201a0080c40051403211012508080c4024420122801d4080124401814004120010480041400106),
  (0x70c93254668c55192424283808080808080ff, 0x12a2010188080c4020548205103088a1f042da209fd000768021e4100f200803e8001d40800a2801422004120010480041400106),
  (0x70c93254668c94992424283808080808080ff, 0x10e4808160a001c0700843000e14007184c0401c1400e81007408048a00092201221672003100c004860ce02047208000a2801422004120010480041400106),
  (0x70c93254670c519c2424283808080808080ff, 0x3158206003810384081c100186040b08005146480c0040e00c24492184491060c00701884420584102c1001860207080030c00b117b40069b043f9000e48101c0210401281008cf884001a4100303806902004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22840000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x70c93254670c529a2424283808080808080ff, 0x6b41138c401c60100d604c803849181240132a21478604882051040e082b60670090081c1100260188a00494482051040233e21000770294c0203608803a058c82394828309809244180e60206aa00155101b0440c45000e82031088120a80214c024a17a81075c0820494204038026110120a905623c3101248833d4803f1080b5a00da5046530080dc2006211001453f4003f208180070040e0a9294210382800700402329a8436941134b08895c441aa211582318d8201dc0a53008607101818a007088120a80c4600621100186000a280807002031000c300c44471880f9040d36086f300071804f5020eb8104d682206b0203111012508080c402242011244a60800124401814004120010480041400106),
  (0x70c93254670c53192424283808080808080ff, 0x2004c6c060f6028692308491813200e00d41810382024a2008d080d219040a238048100260401280a81c004916b810790051ea04002a21010188080c40204cfd0003c8201e40109200c06a0803408800a2801422004120010480041400106),
  (0x70c93254670c54962424283808080808080ff, 0x104982f48041c022060039ae041070a2536087e11018e24038c101c6011844900e248036814a0152081440e248104581c024080130200940112c01b408540ba20582024a2200320044b006d020030c02215009284492393000e0c007040b08205820030c0802502011801b040a6c1a4013184904c2218036811800706003820584102c1001860401281008c00186210a8b2201810aa282051038510e01200030c2004c08025020704ea0190028a309809206849004c380440c00735c0838e24007124040e081c2894d821f4c001c6080e3008c22486401c000c3040128c22180028a3098081c490c228230c181860518449090342413411c0210c0038c26020028a4c641584430006189440a6548800360991820480260c60500360406d02024a1008552140bb91028c08264441322b0447009000d81100260401280905c9402a4102881c4900534438048000c304012810382070a200855184c049004c2838100855000a2808070a6c10fc2200e304071804611240089600da04b1905c8c10308860044b006d020030c022150120b801b0240064010188100e0040620028a01908be4103ea081f5800fe4003e21000e44007208039008012440180c004120010480041400106),
  (0x70c93254670c55152424283808080808080ff, 0x25440028a02a110150280c42202921010188080c402054fd0003c82000061801222004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x70c93254670c92992424283808080808080ff, 0x306140845400186082544103840018602d8081b2400dc100641803205043305048a02800e040e08128a0800c80581c4a640a580a0219820018602c8881b0440c05404a2800740819060344550845404023000c31033239602802c8881b2400dc10005940320c0128840c814004911b50460e1461008c0030c040e08190290f023de40065201129018820c200e0a00740a091410f821d7020c0038040b0410aa20403800248be1100923086002c2401310450470090010a6000c30801303061408454001860825440d92006e080320c0433040030c05b01030150128a0700902034114007020705048a0a5811720302580a0219820018602c8881b0440c05400e810320c1488abc80a0e406042428a580a00b22206c90037040016500c8300640a002488da82207702e4060040e08a0039c80a00018602c888180a98f02161304001860801300dc102004c41c28f79001948044a4062083080382801d02824503202c190070c00d00091c309a002154401d02ca4026501130454082282010a663c084215449004c411410320c0048b00214c0030c0074080124400b28491841c02400061840098102c10947080382801d0282450025109001902058220348000c3040b0440098064180048e000c300945087c10eb8106001c02009411b81bc8820082c400618040386b8104190606b4111b482aa305584c05940a0ca06000705003a05000e08245045828924419940a004a2865030209141000e0102c21c022000c30103821800e08160be8100077020030c1002620914040682411411c02406003892302e40285260c46960b4b03096c8001dc0a900700632204a2826207003a04800c8102c10c00722c1452c0c06130124883328141940c0824501a524402471080b0031914b03019007092302491060876000c645048a0a185102c8a06003840682102c110026000c310f821a3811d0c88b5c083000e01004a6d2405844300a238a58180091601607107823a19116b8104180a80945000e810201c0012440c814a58116b8104100e06b41161304001863a441236905a1b0150c8880061810384e405030982000c30a84d10091c0024892901806a2800e8212c28a58180c24c01800e40038080d04205826130430980924419c80a0102c26420301b0451480ca505100741096144c260861301248833901401008c0018602d80a59008437033000e052874211500dc1003191030152581800b22806c90006870012440123840064000c3020118006188ec10ef0102960440030ca19114901520914001d0420951040e13a41129220cc005404023000c3169411e9104cd2416960440030c059114b01129e042437032800e040e0840b054b022e40604b0140433040030c05911036088180a801d020641829115790141c80c0848514b0140164440d92006e08002ca0190600c814004911b50440ee05c80c0081c1140073901400030c059110301531e042c26080030c1002601b8204009883851ef2003290089480c4106100705003a05048a0640583200e1801a00123861340042a8803a0594804ca022608a81045040214cc7810842a89200988228206418009160042980061800e81002488016509230838048000c3080130205821004a208a08e01203001c491817201429306234b05a58184b64000ee0548038031910301505b01a01d04a1851309301849049220ce40504b03006003840682102c2081608190280c0542004c101a0b90141c80288245060828984c0440098090e1240133a410630704a9051ef010328180f00c01ac8283641003a09430a24910604023000c314b022a19117200a184c0420582380480c007124605c8018470a1f000e184c10006188a4060315081b0440c830a58185200e01b24169411e9104cd2416960452c044a19114b01100061882282380480c007124605c8050a4c188d2c16960612d90003b815200e00c6440c054102c1200320e01203001c480260048e1508aac2602491063488a748306700901800e248c099007107123e58103288a25b201c8028102c1200320e01203001c480260048e1508aac80386401c6520815888a90a1d4450eaf201151038c221803b81252030012449220c613010c1c1369202c22180511c52c0c0160700c05400e8100248819028006180018650c88a580880b222a781090dc0cc0038251c200e0a007408211505001c04a2120032020118205821800e65030080d2020094001867c220184c04901c24910608724024384063220018608025328180f00c02034118007060038205822004c0320c0024700061804a2843e0875c082048440243045608e500a80d822960284d64063b0423590509b81b200e0006198222296022141c0b29040c26026002c248c081b2080d822cb0a0308860024712c050c1111650120006180b2220122c0320c01b0440c054de0200d64171e0429004c87c10eb8104128a001d02040380024880908802248011214b208000a2801422004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 27400000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x70c93254670c94952424283808080808080ff, 0x35e003ae041c7820cb20800061801222004120010480041400106),
  (0x70c93254670d11992424283808080808080ff, 0x53408b080909004c0602c012132924454c030303810300e00247000b2802426034888006198e84121b8182d408110a94d821e6010025140048a800922a4911000c31980309480c30381534088170a14d82155a08aa9057980406b41199482cae402570200bc10004910201c2aa0460945002426002488100e002454283812401339804043703c2024008510042852f80187c10f3010000a2801422004120010480041400106),
  (0x70c93254964c531c2424283808080808080ff, 0x3000e1418080061801038182880c1408192400c904004120010480041400106),
  (0x70c93254964c56162424283808080808080ff, 0x3000e14180860a203050206482032088012440180c004120010480041400106),
  (0x70c93254968c531a2424283808080808080ff, 0xc003850602182880c14080124401814004120010480041400106),
  (0x70c93254968c55162424283808080808080ff, 0xc003850602182880c1408012440180c004120010480041400106),
  (0x70c93254968c919c2424283808080808080ff, 0x6904),
  (0x70c93254968c929a2424283808080808080ff, 0xc003850602182880c14080124401814004120010480041400106),
  (0x70c93254968c93192424283808080808080ff, 0x18e040),
  (0x70c93254968c94962424283808080808080ff, 0xd820),
  (0x70c93254968c95152424283808080808080ff, 0xc003850602182880c14080061801222004120010480041400106),
  (0x70c93254968c988e2424283808080808080ff, 0x71410),
  (0x70c93254970c53162424283808080808080ff, 0x1eb000),
  (0x70c93254970c92962424283808080808080ff, 0xc003850602182880c1408012440180c004120010480041400106),
  (0x70c93254970c93152424283808080808080ff, 0xc003850602182880c14080061801222004120010480041400106),
  (0x70c93254970d11962424283808080808080ff, 0xc003850602182880c1408012440180c004120010480041400106),
  (0x70c94634370b151c2424283808080808080ff, 0x3e0401ac04509040540a00145002c440181c284810c0c10606040d018004120010480041400106),
  (0x70c94634570b151a2424283808080808080ff, 0x281110c0610801441028220051080230606103030205c1002c0500124401814004120010480041400106),
  (0x70c9464c664b151c2424283808080808080ff, 0x19f000),
  (0x70c9464c668b151a2424283808080808080ff, 0x2372020c038012a10201a000619139050030c780c0e800c537011023210dd0446720a370151988abc0c0cc0844e0703c40305660873e0011f800cf0201854080124401814004120010480041400106),
  (0x70c9464c670a931c2424283808080808080ff, 0x2c50010380030c0402308014420482f884085e4171f0011f800c7820001452d080517804f481003e010c2c049200c004120010480041400106),
  (0x70c9464c670b131a2424283808080808080ff, 0x89c8284e435c0e071280ca4e102918200f0180601c52301183408a1604201943021100741081304400a20030c081208801441008c30a812480300124401814004120010480041400106),
  (0x70c9464c670b15162424283808080808080ff, 0xd7800eb81073e0018f04028d80146410012440180c004120010480041400106),
  (0x70c9464c670c960e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9464c670d150e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94654368b151c2424283808080808080ff, 0x416822005104060be110341523280917260856520b8f800d3a008018624e82350703d780052508ae4a01329040102a6341031a01070d0028482000c3002c440181c284810c141060a040d018004120010480041400106),
  (0x70c94654370b131c2424283808080808080ff, 0x1af000),
  (0x70c94654370d160e2424283808080808080ff, 0x18e040),
  (0x70c94654564b151c2424283808080808080ff, 0x1af000),
  (0x70c94654568b151a2424283808080808080ff, 0x102608801440061808141100288401280030c91c02760803b0100d820830e801864100124401814004120010480041400106),
  (0x70c94654570a931c2424283808080808080ff, 0x12f800),
  (0x70c94654570b131a2424283808080808080ff, 0x204c110028800c3010282200510802537c0036b801d78004be0035c0812982030e801864100124401814004120010480041400106),
  (0x70c94654570b15162424283808080808080ff, 0x1af000),
  (0x70c94654570c960e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94654570d150e2424283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x70c94654662b151c2424283808080808080ff, 0x1b7000),
  (0x70c94654664b149c2424283808080808080ff, 0x1bd000),
  (0x70c94654668a949c2424283808080808080ff, 0xf1081e9c0440c829349050030c58940802070400a21004a04023004884040549ac02000c32bb0034b82131381ad003396040db201c40607c42071e083598216c904a748273b0013d800ce80472c8000ca2006502004120010480041400106),
  (0x70c94654668b149a2424283808080808080ff, 0x8130420094200511002882011979801b8c80d66084c4e066190430a811834086003850b02033080198080124401814004120010480041400106),
  (0x70c94654668b15192424283808080808080ff, 0x6720a0d062df0002d0033100c0040580102a6781016c01061d001800e18540800a2801422004120010480041400106),
  (0x70c94654670a531c2424283808080808080ff, 0x1af001),
  (0x70c94654670a929c2424283808080808080ff, 0x72d0029684000618d680825007002070b400ce58106bc0072e01297209b6c00f4c807e21038f041b4c10b4c8275b0013d800004120010480041400106),
  (0x70c94654670b119c2424283808080808080ff, 0x80250020701008c800707c42075c0836982139482ef40031a0800d018004120010480041400106),
  (0x70c94654670b129a2424283808080808080ff, 0x8130420094200511002882011979801b8c80ca6080c3a0061904033040198080124401814004120010480041400106),
  (0x70c94654670b13192424283808080808080ff, 0xb600830a8124803000a2801422004120010480041400106),
  (0x70c94654670b14962424283808080808080ff, 0x204c1100288801441008cf6800fc8207d4103af001f4c00dc6407e2103ae041b4c10ef4000a36005190403308019808012440180c004120010480041400106),
  (0x70c94654670b15152424283808080808080ff, 0xc98239140a70408982e060d6020028a03508b7c00004058d70202d80406c02851b001800e144c080061801222004120010480041400106),
  (0x70c94654670c560e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94654670d148e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94654964b131c2424283808080808080ff, 0x1af000),
  (0x70c94654968a931c2424283808080808080ff, 0x50422180c220032002070200942005104120be210227905c7c004be0031e0812780407c0214580860a2030502004120010480041400106),
  (0x70c94654968b131a2424283808080808080ff, 0x71500),
  (0x70c94654968b15162424283808080808080ff, 0x14108860308400a20824110028840129b6041cf020edc0075e0018f040182880c1408012440180c004120010480041400106),
  (0x70c94654968c960e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94654970b13162424283808080808080ff, 0x1af000),
  (0x70c94654970d130e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664364b151c2424283808080808080ff, 0x49d04400c30d83020028a00588800619a5008ac480562080c2c04a40182848202a0500303850902004120010480041400106),
  (0x70c94664368b151a2424283808080808080ff, 0xa120401814004120010480041400106),
  (0x70c94664370a931c2424283808080808080ff, 0x1af000),
  (0x70c94664370b131a2424283808080808080ff, 0xa120401814004120010480041400106),
  (0x70c94664370b15162424283808080808080ff, 0x1af000),
  (0x70c94664370c960e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664370d150e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664564b151a2424283808080808080ff, 0xb804),
  (0x70c94664570a931a2424283808080808080ff, 0x204c11002882050450b021824810260880144102821004c6bc0031d0800d84097c006b810060c103060206c100340500124401814004120010480041400106),
  (0x70c94664570c950e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664662b151a2424283808080808080ff, 0x10382200517c0226a301bc802865481b21c0db060410382200517c0226a301bc80282d481961c0c16a20c87030028a49d0476841313905da8046420a000618c8222c8406001860a16053501805a812d802017a000b904a40112900600124401814004120010480041400106),
  (0x70c94664664a949c2424283808080808080ff, 0x40e1020118400a20122118508800618606225a00672c08697042f3201f8840e3c106b3042f12095a904ef40033b001b5008f190038d8000ca2006502004120010480041400106),
  (0x70c94664664b149a2424283808080808080ff, 0x8e80a322c0a4807000514c840652208816a0598808a5c104dc0464e8224370300e814d4063684121741571111362c0003a080051430311000c33b300359901acc10966414c4e06a6208513010c0070a1604a4018033080198080124401814004120010480041400106),
  (0x70c94664664b15192424283808080808080ff, 0x46500030c360c08150280b90205a81000c30162840b062df000022180080b002054cf0202d8020600386160205c8229006000a2801422004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x70c94664668a949a2424283808080808080ff, 0x2d0033100c03001cb5810d2e085f4403f8081d7020d66085f0412bc209de8004f600378011ea200032880194080124401814004120010480041400106),
  (0x70c94664670a531a2424283808080808080ff, 0xf21010c0070a16040061802221500188100e000514022210081335e0032f01117a08dbc006da803ae04136a08a480300124401814004120010480041400106),
  (0x70c94664670a919c2424283808080808080ff, 0x1038400b110040e0801441008c00c0e50a409a4444b400c081c1018450a06443001c30b100058a0020701008c2005100588800619ed001f8900fc4205e2412b5209de8006d40200ca0806502004120010480041400106),
  (0x70c94664670a929a2424283808080808080ff, 0x22420202a0c0070a1604c22222005108026144430923025a0060c60301b08050b021800e00890ad480401d040028a52108800c3149822db004ad8823dc003be001f9100fc82075c082f220906c100340500124401814004120010480041400106),
  (0x70c94664670a93192424283808080808080ff, 0x28581102608024701038200e8100248a5f00261608fa040d2e0861f0423608420a41100288801441008cdf0006b81006c0183001c30b0124803000a2801422004120010480041400106),
  (0x70c94664670a94962424283808080808080ff, 0x81304400a208046032050813041008c2005152900800c31ed001f9040fa82035e003f1201f8840eb8105e2412b5209de8006d4020a36005190403288019408012440180c004120010480041400106),
  (0x70c94664670b119a2424283808080808080ff, 0x1ca803e9041000c3358011ac080c7420da6087e4102409822005110028820119cb801adc00d4e404a720b4b820d60202900600124401814004120010480041400106),
  (0x70c94664670c550e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664670c948e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664964a931c2424283808080808080ff, 0x71600),
  (0x70c94664964b131a2424283808080808080ff, 0x12380c1a22800741000a298280ca441102a030080b18a8405a3002d0820a2a04a4018183080c18080124401814004120010480041400106),
  (0x70c94664964b15162424283808080808080ff, 0x11720b898205230414340968410a4018183080c1808012440180c004120010480041400106),
  (0x70c94664968a931a2424283808080808080ff, 0x320888046880204cc40302880700c0380aa426838180741000a28045425200e02a508100d00030c05521288073100c00a8600202a6bc003150800f84097c006b8100a2a040f804183080c18080124401814004120010480041400106),
  (0x70c94664968c950e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664970a93162424283808080808080ff, 0x1af000),
  (0x70c94664970c930e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664a62b15162424283808080808080ff, 0x1b7000),
  (0x70c94664a64a531c2424283808080808080ff, 0x19f001),
  (0x70c94664a64a929c2424283808080808080ff, 0x1ba08f2c0871c28315d0130b080018626a8231cd000028a0040e291241a700953904d76007e21038f041acc10ef40033b0000030cf190038d801c64111c804004120010480041400106),
  (0x70c94664a64b119c2424283808080808080ff, 0xa904),
  (0x70c94664a64b129a2424283808080808080ff, 0xa6208),
  (0x70c94664a64b13192424283808080808080ff, 0xb600828a8129006000a2801422004120010480041400106),
  (0x70c94664a64b14962424283808080808080ff, 0x1cb046800c40030cda80416b4006003850d0252024009108080b008860cf020d66084b320bbd000ad4802998014c410a401803308019808012440180c004120010480041400106),
  (0x70c94664a64b15152424283808080808080ff, 0x67400f1a0865a904a681182a05291045be000520240101633c081c1202e081146a0106c0283001c30b012900600061801222004120010480041400106),
  (0x70c94664a64c560e2424283808080808080ff, 0x14c820),
  (0x70c94664a68a531a2424283808080808080ff, 0x204c110028840131f4081d70209d50455c413ec20028e801464100124401814004120010480041400106),
  (0x70c94664a68a919c2424283808080808080ff, 0x14218203228008508080a9880c006c0c00588802070400a20804a006072852053501430b100058c002070100942005100588800619ed001f8840ab48277a001e9200749046a40200ca0806502004120010480041400106),
  (0x70c94664a68a929a2424283808080808080ff, 0xd2462b4014054a12888631408548222040340085329404451510c402401611011098006180202a00892394080ca20828e801464100124401814004120010480041400106),
  (0x70c94664a68a93192424283808080808080ff, 0x616021800e14540800a2801422004120010480041400106),
  (0x70c94664a68a94962424283808080808080ff, 0xeb201f9040fc42075c082e920956904ef40035a011ea20003288019408012440180c004120010480041400106),
  (0x70c94664a68b119a2424283808080808080ff, 0x15b801e9401f2a00b580800030ca148150a08b5801051d0028c822900600124401814004120010480041400106),
  (0x70c94664a68c550e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664a68c948e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664a709919c2424283808080808080ff, 0x1bd000),
  (0x70c94664a709929a2424283808080808080ff, 0x3e050342222513040018635c012ae2098ac82d6640081304400a20804a46601000a29be001aec00de5007f0103ae0413ca088f50477a0013d8009e808466080a3a005190403184018c080124401814004120010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21640000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x70c94664a70a53162424283808080808080ff, 0x1bb000),
  (0x70c94664a70a92962424283808080808080ff, 0x1bd000),
  (0x70c94664a70a93152424283808080808080ff, 0x1be000),
  (0x70c94664a70b11962424283808080808080ff, 0x1bd000),
  (0x70c94664a70c530e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664a70c928e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94664a70d118e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a2c370b151c2424283808080808080ff, 0x30302),
  (0x70c94a34370b149c2424283808080808080ff, 0x50904),
  (0x70c94a34570a949c2424283808080808080ff, 0x20700a42205031018510811081028210046009108080a80181c004917d40079e003f1081c7820f36002db0014c820181840c0c080ca2006502004120010480041400106),
  (0x70c94a34570b149a2424283808080808080ff, 0x149820),
  (0x70c94a34570b15192424283808080808080ff, 0x2b206200922a140a56408c120c40a8441304a40038082b040d6100603402d4080c0380d6020483102a110603082008c1810613d0452049051702a04301056081a830104980030c54540f180914b90048124145c0a950214086005e080241881502801d02012a263018128c04a60180300e00950803438090620030c0119080c0382008c8007000951004a840bc100540a28825000c30025425100e240308603082008c800700081539c081e00c0a542001016082b04012380030c0982500c03802544c603078208128c04a60180691102f4000c0380b5020601c10560802470006181304a6300a3180300b5029140e50a05320451e0084ac81182f0401502800922f90408c0610811082008c2045008023020504a401c4204c640288c1609800a80824c0c08304011810288f044078208128c100061800e81002488c10194a820181840c0c0800a2801422004120010480041400106),
  (0x70c94a4c368b151c2424283808080808080ff, 0x30502),
  (0x70c94a4c370b131c2424283808080808080ff, 0x30502),
  (0x70c94a4c370d160e2424283808080808080ff, 0x30502),
  (0x70c94a4c564b151c2424283808080808080ff, 0x30602),
  (0x70c94a4c568b151a2424283808080808080ff, 0x30602),
  (0x70c94a4c570a931c2424283808080808080ff, 0x30602),
  (0x70c94a4c570b131a2424283808080808080ff, 0x30602),
  (0x70c94a4c570b15162424283808080808080ff, 0x30602),
  (0x70c94a4c570c960e2424283808080808080ff, 0x30602),
  (0x70c94a4c570d150e2424283808080808080ff, 0x30602),
  (0x70c94a4c664b149c2424283808080808080ff, 0x148820),
  (0x70c94a4c668a949c2424283808080808080ff, 0x15d800),
  (0x70c94a4c668b149a2424283808080808080ff, 0x811081008c6c006187400a1019d80400320c240130080b0024421838125007003a0801d02ec400760202b1040a6600033080198080124401814004120010480041400106),
  (0x70c94a4c668b15192424283808080808080ff, 0x23911420119000e0204500812401807008068878308dd04542e0661502308917780012ca08364145138101807148c04b6410c4030678103b1001d80801838156208000a2801422004120010480041400106),
  (0x70c94a4c670a531c2424283808080808080ff, 0xd7800fa4086b7001d00a02045052e083a5001d2080a940200145148c049200c004120010480041400106),
  (0x70c94a4c670a929c2424283808080808080ff, 0x1af001),
  (0x70c94a4c670b119c2424283808080808080ff, 0x97209f5040e30300a1018046482044200186040904800c8f88408014500428404058d7020ad48271a0800d018004120010480041400106),
  (0x70c94a4c670b129a2424283808080808080ff, 0x149820),
  (0x70c94a4c670b13192424283808080808080ff, 0x3901460d418e0851a5982060e05d00a030a811420300382801d022045000186040905c10a32840600705003a04408a010241040233a5001d2080a940224803000a2801422004120010480041400106),
  (0x70c94a4c670b14962424283808080808080ff, 0x51804),
  (0x70c94a4c670b15152424283808080808080ff, 0x5a408e9106050b0400a1c100688a10180a81400d81400380207080464820442001860409041008cf88408101635c082b5209a54101464100061801222004120010480041400106),
  (0x70c94a4c670c560e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a4c670d148e2424283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x70c94a54368b149c2424283808080808080ff, 0x50904),
  (0x70c94a54370b129c2424283808080808080ff, 0x50904),
  (0x70c94a54564b149c2424283808080808080ff, 0x148820),
  (0x70c94a54568a949c2424283808080808080ff, 0x1b030200940202a00607001245f0181032a0596405b2413cd008e7800f64086b30439f001c40607c42071e083cd800b6c00536080006199b2004d9045920100ca2006502004120010480041400106),
  (0x70c94a54568b149a2424283808080808080ff, 0x61804),
  (0x70c94a54568b15192424283808080808080ff, 0x3180300c038068310119080c03802544012a1000c3330411880484a304009510040a988060b5c00d2e0864e82363900b140218641000a2801422004120010480041400106),
  (0x70c94a54570a531c2424283808080808080ff, 0x16b800),
  (0x70c94a54570a929c2424283808080808080ff, 0x92208),
  (0x70c94a54570b119c2424283808080808080ff, 0x58c02050400514010a10201c00207020094800707c42075c083ed000f4c00634102d10400d018004120010480041400106),
  (0x70c94a54570b129a2424283808080808080ff, 0x61804),
  (0x70c94a54570b13192424283808080808080ff, 0x3180c09460249184248c0944038611823040a1866001ac200601c0030c040a08046880204c8007010228000618102821004a6f8007e21036b801f9040fb8003d5001ae040b441018641000a2801422004120010480041400106),
  (0x70c94a54570b14962424283808080808080ff, 0x3608408a00018608025020505b6081d7800fc42075c083ed000f4c005a20812cc009620803308019808012440180c004120010480041400106),
  (0x70c94a54570b15152424283808080808080ff, 0x16a800),
  (0x70c94a54570c560e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a54570d148e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a54668b14992424283808080808080ff, 0x164a080f2204a306760100c1028064182840600740a810c0f05055a28274021231019e20430202c05307528c19d8040a0430019060c2a04608142840600248846e06b400cc403001016004885d8800ec040562080c32080f6000330801980800a2801422004120010480041400106),
  (0x70c94a54670a529c2424283808080808080ff, 0x6602),
  (0x70c94a54670b12992424283808080808080ff, 0xe4c10ab50471e080923025a0060c0070c2a045080c56c08ab504486e078f040491812d0030c1a083001c30a81182050a101801d02b44101864101ec000f4100330401980800a2801422004120010480041400106),
  (0x70c94a54670b14952424283808080808080ff, 0x1ae04104038010160048a18f040b44101464101ec000f410033080198080061801222004120010480041400106),
  (0x70c94a54964b129c2424283808080808080ff, 0x148820),
  (0x70c94a54968a531c2424283808080808080ff, 0xc0e0024880207020094800700111080468963901b1482835840c10283018420442041208401294a804001866dc00596413ca008e7800e3c80710181f1081c7820a3c826d7001ca800e502052a08060a2030502004120010480041400106),
  (0x70c94a54968a929c2424283808080808080ff, 0x1f5001),
  (0x70c94a54968b119c2424283808080808080ff, 0x303800922010a2400380811402009408248620303e21038d040c68040c144060a040d018004120010480041400106),
  (0x70c94a54968b129a2424283808080808080ff, 0x61804),
  (0x70c94a54968b13192424283808080808080ff, 0x2b20474a808200d1010160c1028200940885102a03003a04408a01004a04120b95001ca040a54101c6400e2a00619041820a0c140800a2801422004120010480041400106),
  (0x70c94a54968b14962424283808080808080ff, 0x149820),
  (0x70c94a54968b15152424283808080808080ff, 0x348600a8c58806000d06502180012440c038800700119080c038025424006403582310180e028da04300119080c038025420202c02a070012440c0380232101807004a8588048a88c18d98401a430892880030c104e0a9704362820800706d81073c083880600102a23c82426e074b82111e82806c12a21462009440064009510040a9000e0012a2009508100d0102980030c006c0840128009223040a52e4041a4311170300a1c54460e22a4732d009b208d4508cc1028200943068252e4041a4311170300a1c54460e22a4732d009b208d4508cc1028301841004a0c10500a8c40c070004910300e008c840601c012a1620122a2306366100690c224a2000c3041382a5c10d8a080c102830184204420802508114020094082417d8007e410362804182880c14080061801222004120010480041400106),
  (0x70c94a54968c560e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a549709929c2424283808080808080ff, 0x16d800),
  (0x70c94a54970b12962424283808080808080ff, 0x63c106b3043ed000f4c00018860080b002248cf0205a20812cc0070d003848225882060a203050203304019808012440180c004120010480041400106),
  (0x70c94a54970b13152424283808080808080ff, 0x31e082a7209f70007aa0035c08168820182880c14080061801222004120010480041400106),
  (0x70c94a54970d128e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a64364b149c2424283808080808080ff, 0x50904),
  (0x70c94a64368a949c2424283808080808080ff, 0x50904),
  (0x70c94a64368b149a2424283808080808080ff, 0x50904)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x70c94a64368b15192424283808080808080ff, 0x50904),
  (0x70c94a64370a531c2424283808080808080ff, 0x50904),
  (0x70c94a64370a929c2424283808080808080ff, 0x50904),
  (0x70c94a64370b119c2424283808080808080ff, 0x50904),
  (0x70c94a64370b129a2424283808080808080ff, 0x50904),
  (0x70c94a64370b13192424283808080808080ff, 0x50904),
  (0x70c94a64370b14962424283808080808080ff, 0x50904),
  (0x70c94a64370b15152424283808080808080ff, 0x50904),
  (0x70c94a64370c560e2424283808080808080ff, 0x50904),
  (0x70c94a64370d148e2424283808080808080ff, 0x50904),
  (0x70c94a64564b149a2424283808080808080ff, 0x148820),
  (0x70c94a64564b15192424283808080808080ff, 0x148820),
  (0x70c94a64568a949a2424283808080808080ff, 0x23631481240c0862468638804802c22018510080a808068012216b8107da0016d800001866e88028b04145804593002c882060c1030602032880194080124401814004120010480041400106),
  (0x70c94a64570a531a2424283808080808080ff, 0x149820),
  (0x70c94a64570a919c2424283808080808080ff, 0x1ed000),
  (0x70c94a64570a929a2424283808080808080ff, 0x92208),
  (0x70c94a64570a93192424283808080808080ff, 0x1ee000),
  (0x70c94a64570a94962424283808080808080ff, 0x1ed000),
  (0x70c94a64570b119a2424283808080808080ff, 0xb4208),
  (0x70c94a64570c550e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a64570c948e2424283808080808080ff, 0x144820),
  (0x70c94a64664b14992424283808080808080ff, 0x148820),
  (0x70c94a64668a94992424283808080808080ff, 0x1fc000),
  (0x70c94a64670a519c2424283808080808080ff, 0x6502),
  (0x70c94a64670a529a2424283808080808080ff, 0x6602),
  (0x70c94a64670a53192424283808080808080ff, 0xd410),
  (0x70c94a64670a92992424283808080808080ff, 0x3e0502022482840608026364503b6201e80502898236441201d02284060018635e00355901aa482d36402da0226d411b7800d32102db0032f401d70208bd047f8000408a0fa04053208000a2801422004120010480041400106),
  (0x70c94a64670a94952424283808080808080ff, 0x7c42056a413fc000204507d02029904051904032880194080061801222004120010480041400106),
  (0x70c94a64670b11992424283808080808080ff, 0x40384a488a810885080c0442a00248ad304223703a5c102d0c21246100030c0202c008513580803001c4918129006000a2801422004120010480041400106),
  (0x70c94a64670c548e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a64964b14962424283808080808080ff, 0x148820),
  (0x70c94a64964b15152424283808080808080ff, 0x148820),
  (0x70c94a64964c560e2424283808080808080ff, 0x148820),
  (0x70c94a64968a531a2424283808080808080ff, 0x1d44120aa421820c02a1100409804442d7020ab8827d60016b8000338128807003a0801d02e540072810295040b4600183080c18080124401814004120010480041400106),
  (0x70c94a64968a919c2424283808080808080ff, 0x1ed000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x70c94a64968a929a2424283808080808080ff, 0x1858300b284067020028a0115094803801c22c5021028189d041b88060a04300201a00061804054011216b8107da0016d800a2c1051601164c00b2208183080c18080124401814004120010480041400106),
  (0x70c94a64968a93192424283808080808080ff, 0x1ee000),
  (0x70c94a64968a94962424283808080808080ff, 0x149820),
  (0x70c94a64968b119a2424283808080808080ff, 0x14544008c840d01c05521104252810c1920c380070000c30080b001d0400e110802602092001d0420450000c30080b0005140824110221297042c39054958180850b58081ac008e44102d180168410a4018183080c18080124401814004120010480041400106),
  (0x70c94a64968c550e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a64968c948e2424283808080808080ff, 0x144820),
  (0x70c94a649709919c2424283808080808080ff, 0x1ed000),
  (0x70c94a649709929a2424283808080808080ff, 0x149820),
  (0x70c94a64970a53162424283808080808080ff, 0x1eb000),
  (0x70c94a64970a92962424283808080808080ff, 0x1ed000),
  (0x70c94a64970a93152424283808080808080ff, 0x1ee000),
  (0x70c94a64970b11962424283808080808080ff, 0x2b70039e041c7820d2e087da00002142d60202d180168410a4018183080c1808012440180c004120010480041400106),
  (0x70c94a64970c530e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a64970c928e2424283808080808080ff, 0x144820),
  (0x70c94a64970d118e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a64a68a519c2424283808080808080ff, 0x6502),
  (0x70c94a64a68a529a2424283808080808080ff, 0x6602),
  (0x70c94a64a68a53192424283808080808080ff, 0x52428ca102801d02082c20402520a1440d2220338254a414104c404442010260d90501a4440030c75104f280201ac04ca00cf7000eb8807e2103ae0411ba08ab8827f4000408a0f904072a0039408006702a541014641000a2801422004120010480041400106),
  (0x70c94a64a68a92992424283808080808080ff, 0x168028040545110c6281080448588048001864ac80a930460b602978088dd046de0036d801d70209022829b043750119aa08ff0003e810155900aa40214641000a2801422004120010480041400106),
  (0x70c94a64a68a94952424283808080808080ff, 0xb4c1095211012490061440202a40d48c100d1b6401032a04d94066c822006182044204025011099169402a4220249200c28804054040340195026ca03364110030c006c08012445081474904fb0023d6003f1081f4840ebc0075c083fc000fa0406ac8015641154804032880194080061801222004120010480041400106),
  (0x70c94a64a68b11992424283808080808080ff, 0xb4c10984c895805050d04e4410146480a102802454005940101600124402144c403029182000c31354110018654e40358081ac00828c8229006000a2801422004120010480041400106),
  (0x70c94a64a68c548e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a64a709519c2424283808080808080ff, 0x6302),
  (0x70c94a64a70992992424283808080808080ff, 0x1fc000),
  (0x70c94a64a70a52962424283808080808080ff, 0x6602),
  (0x70c94a64a70a53152424283808080808080ff, 0x1fa000),
  (0x70c94a64a70a92952424283808080808080ff, 0x15c800),
  (0x70c94a64a70b11952424283808080808080ff, 0x56e0073c0838f041a5c10ff0003f0101ac040ac4102900600061801222004120010480041400106),
  (0x70c94a64a70c528e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a8c570b150e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a8c670b148e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a8c968b150e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a8c970b130e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a8ca68b148e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a8ca70b128e2424283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x70c94a8cc68a948e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a8cc70a530e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a8cc70a928e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c94a8cc70b118e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9522c370b151a2424283808080808080ff, 0x30302),
  (0x70c95234370a949c2424283808080808080ff, 0xa4611f240201683058623384821860c0e14400ec10180860320c0190280092200c0e2d2416d3040b61040320a0290c002c6001622493810040e148039c9020181820c0c080ca2006502004120010480041400106),
  (0x70c95234370b149a2424283808080808080ff, 0x8b80a8201c12c2894c0302851178201016a21080b0f85000290c124e05e08805200e7002804011810182e60201c2c006060830302033080198080124401814004120010480041400106),
  (0x70c95234370b15192424283808080808080ff, 0x280132001c0025440102a182030c1140b2504e0050100a8820929000e006034240d09980305960309b81b2580b1d0803650428b817302001ac200b502304140180701ac040a86005e0802418804a88020543040602a050012443010c080c11c0a8060218400a8304502c9410e1209c00a00030c007408012446080c2015104060840119cc040181820c0c0800a2801422004120010480041400106),
  (0x70c95234570a949a2424283808080808080ff, 0xf410),
  (0x70c9524c368b151a2424283808080808080ff, 0x30502),
  (0x70c9524c370a931c2424283808080808080ff, 0x30502),
  (0x70c9524c370b131a2424283808080808080ff, 0x30502),
  (0x70c9524c370b15162424283808080808080ff, 0x30502),
  (0x70c9524c370c960e2424283808080808080ff, 0x30502),
  (0x70c9524c370d150e2424283808080808080ff, 0x30502),
  (0x70c9524c570a931a2424283808080808080ff, 0x30602),
  (0x70c9524c570c950e2424283808080808080ff, 0x30602),
  (0x70c9524c668a949a2424283808080808080ff, 0x80a9009c20320a0074122b20b27500081c15c420c1a0380a6220018601d0c33c083f0083032a0142c0800c3020482481a2010152001c006540284c11002a00061850a82513082898080e8600641400e82081208201195d80018381250073b100158820e404072010390041c8008032880194080124401814004120010480041400106),
  (0x70c9524c670a531a2424283808080808080ff, 0xe844000741000a28a4602e0014001860409041008ce00502480300124401814004120010480041400106),
  (0x70c9524c670a919c2424283808080808080ff, 0x1169050018618188920098061140202a0085136410b95804ca80618580ba01092d4110030c04023040905b6081d7800fc4807e2103ae04178904f240800ca0806502004120010480041400106),
  (0x70c9524c670a929a2424283808080808080ff, 0x84620028a0201c000618040540030c081208100e0040540030c1002a124219c00a02845000741000a2820482080467b80077c003f2201f90408089235c082f220906c100340500124401814004120010480041400106),
  (0x70c9524c670a93192424283808080808080ff, 0x409041008ce005024803000a2801422004120010480041400106),
  (0x70c9524c670a94962424283808080808080ff, 0x9401c513010c1c080c8280a430db080eb84071e083b51018ac82a54436541040d03800d82006c0819061b60810320a0290c000c3020482080467002835c083d1800e8840744020a30405100c03288019408012440180c004120010480041400106),
  (0x70c9524c670b119a2424283808080808080ff, 0x8120820119d08806600c02e410a10180846236a08826180050c400514010a10101635c0822f4117a104f301000124401814004120010480041400106),
  (0x70c9524c670c550e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9524c670c948e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95254368a949c2424283808080808080ff, 0x36500),
  (0x70c95254368b149a2424283808080808080ff, 0x31904),
  (0x70c95254368b15192424283808080808080ff, 0x60a0801422004120010480041400106),
  (0x70c95254370a531c2424283808080808080ff, 0x16b800),
  (0x70c95254370a929c2424283808080808080ff, 0x5311000c3020305c008800b1400890802c440cc22964024b7004602280b43016e08ab50475a020067025200e248c08168440c8140018600588800c30022420202a006070012454b821d7800e3c1075b0016d800b4c1072408060a0830502004120010480041400106),
  (0x70c95254370b119c2424283808080808080ff, 0x1cd000),
  (0x70c95254370b129a2424283808080808080ff, 0x31904),
  (0x70c95254370b13192424283808080808080ff, 0x1ee000),
  (0x70c95254370b14962424283808080808080ff, 0x1ed000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x70c95254370b15152424283808080808080ff, 0x21094420094400640081501a8840601c06a1102a05001245c982159482eba0035c8020061897208c45c0e65a0132904e0044080250203058f041f6800fb80035c081cc040182820c14080061801222004120010480041400106),
  (0x70c95254370c560e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95254370d148e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95254568a949a2424283808080808080ff, 0xd8208),
  (0x70c95254570a531a2424283808080808080ff, 0x16b800),
  (0x70c95254570a919c2424283808080808080ff, 0x124608200942890c240920a0444016280814100588860e04061140081c290071246040c81404231019140100e0021420202a40038000618016220030c040a08401280181c004917e4007e41032f801f8840eb81075b0016d800b4c107240800ca0806502004120010480041400106),
  (0x70c95254570a929a2424283808080808080ff, 0x92208),
  (0x70c95254570a93192424283808080808080ff, 0x40b09000e0040384c460cc1039d0082964080370401aa040c8140049101807000c3010282011a2008132001c00030c08141080253f4003f108197c00fc8206d3043ae800b74006b810000a2801422004120010480041400106),
  (0x70c95254570a94962424283808080808080ff, 0x290c00c28820584102c1400381001900061808141034130140c40614400d82400380801500030c08141080253f2003f2081d7800fc42040488408070d7020eb6002db0016982003288019408012440180c004120010480041400106),
  (0x70c95254570b119a2424283808080808080ff, 0x10a10201c0080b00846294c020014537c0026d411b68085ae0065e803f4081d70208bd047da0016d800e60204a60800124401814004120010480041400106),
  (0x70c95254570c550e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95254570c948e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95254668a94992424283808080808080ff, 0x5a022240131280380306201221010150a1018009225a282762002b1040b400ce404072010390041c80080320a01940800a2801422004120010480041400106),
  (0x70c95254670a519c2424283808080808080ff, 0x6502),
  (0x70c95254670a529a2424283808080808080ff, 0x6602),
  (0x70c95254670a53192424283808080808080ff, 0xd410),
  (0x70c95254670a92992424283808080808080ff, 0x201c0080a804054011212d241400c3001d02284142d1411246114b02296408248830006180b60206e081420301902800922102c208025020119c00a0b6c00da608400a2801422004120010480041400106),
  (0x70c95254670a94952424283808080808080ff, 0x185100c8280a43041b81a50072070c60b0682890654218019a08508284a3824b2010190c00a4300030c006c08012440c81405031019051200980244281c3182c1a0a241950860066821420a128e092c804064300290c000c3001b0204038002488190280a0620320a009108080a8b400c081c204023380141ae041032880194080061801222004120010480041400106),
  (0x70c95254670b11992424283808080808080ff, 0x8508080b03001c491813300620664608070010a10119236c40200618ea104800c335e0033390199482cae402da0226d411b5c00f422025f0032f401d7020da60845e823fc000fa04073010000a2801422004120010480041400106),
  (0x70c95254670c548e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95254968a94962424283808080808080ff, 0x36410),
  (0x70c95254968b119a2424283808080808080ff, 0x40a60840128a401cc9181f70802672003041400e8248e412ea02275411bb8008018626e8034d820182c00dd407e810237411e404072010390041c8008182880c14080124401814004120010480041400106),
  (0x70c95254968c550e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95254968c948e2424283808080808080ff, 0x14c820),
  (0x70c952549709919c2424283808080808080ff, 0x16d800),
  (0x70c952549709929a2424283808080808080ff, 0x16d800),
  (0x70c95254970a53162424283808080808080ff, 0x16b800),
  (0x70c95254970a92962424283808080808080ff, 0x33e0039e041c7820eb6002db00169820182880c1408012440180c004120010480041400106),
  (0x70c95254970a93152424283808080808080ff, 0x67043c21884120b8011159420033820c105004098006189641038883586418516025100e0201c00409804542acc10a98033b2041db001e5820e3c106d7003f8081a5c10eba002dd001ae040182880c14080061801222004120010480041400106),
  (0x70c95254970b11962424283808080808080ff, 0x1ed000),
  (0x70c95254970c530e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95254970c928e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95254970d118e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95264370a531a2424283808080808080ff, 0x490a20081326e00a17905a9c02c4e4176c402f62015b180248c1380141f2081d7020bc8827d60016b800a5c107a02000124401814004120010480041400106),
  (0x70c95264370a919c2424283808080808080ff, 0x1e9000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def b15 : List (Nat × Nat) := [
  (0x70c95264370a929a2424283808080808080ff, 0x3a8820006182009806a8870028020309e808006c100340500124401814004120010480041400106),
  (0x70c95264370a93192424283808080808080ff, 0x11a4008132001c00807030058100a8803a04009220640a000c304013020098080c13a8827d0011be001f9100fc8205e4413ee000d70207a020000a2801422004120010480041400106),
  (0x70c95264370a94962424283808080808080ff, 0x15a412402a208451000c304013010182db040ebc007e2403f1081d7020bc4827da001e808003288019408012440180c004120010480041400106),
  (0x70c95264370b119a2424283808080808080ff, 0x1ec000),
  (0x70c95264370c550e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95264370c948e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95264570a919a2424283808080808080ff, 0x7904),
  (0x70c95264670a519a2424283808080808080ff, 0x6502),
  (0x70c95264670a91992424283808080808080ff, 0xca0801422004120010480041400106),
  (0x70c952649709919a2424283808080808080ff, 0x49c05416860402a2b68084b4053e0500104829680a7c0a0003a040d01c05c823b0827d00103041808241080262f204359821be800d3e007da0016d800a6c107a020060c203060203182018c080124401814004120010480041400106),
  (0x70c95264970a91962424283808080808080ff, 0x67c0073c0838f041f68007a020060c203060203282019408012440180c004120010480041400106),
  (0x70c95264970c918e2424283808080808080ff, 0x6904),
  (0x70c95264a709519a2424283808080808080ff, 0x6302),
  (0x70c95264a70991992424283808080808080ff, 0x1fc000),
  (0x70c95264a70a51962424283808080808080ff, 0x6502),
  (0x70c95264a70a91952424283808080808080ff, 0x6790062da0116904cf200c5b4022d209e8008e00446f80071e083f9001cf400e78107f8001e8080032820194080061801222004120010480041400106),
  (0x70c95264a70c518e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9528c370b150e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9528c670a948e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9528c970a930e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9528ca70a530e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9528ca70a928e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9528ca70b118e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9528cc70a918e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95294370b148e2424283808080808080ff, 0x30904),
  (0x70c95294570a948e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95294970a530e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95294970a928e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95294970b118e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c95294a70a528e2424283808080808080ff, 0x6602),
  (0x70c95294c70a518e2424283808080808080ff, 0x6502),
  (0x70c9622c370a931c2424283808080808080ff, 0x30302),
  (0x70c9622c370b131a2424283808080808080ff, 0x30302),
  (0x70c9622c370b15162424283808080808080ff, 0x30302),
  (0x70c9622c370c960e2424283808080808080ff, 0x30302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok15 : ∀ p ∈ b15.map Prod.fst, Impossible p :=
  of_valid b15 (by decide +kernel)

private def b16 : List (Nat × Nat) := [
  (0x70c9622c370d150e2424283808080808080ff, 0x30302),
  (0x70c96234370a531c2424283808080808080ff, 0xe48102880306060830302004120010480041400106),
  (0x70c96234370a929c2424283808080808080ff, 0x33504400a280162200c0e00248b920414c820591802c88206060830302004120010480041400106),
  (0x70c96234370b119c2424283808080808080ff, 0x1cd000),
  (0x70c96234370b129a2424283808080808080ff, 0x149820),
  (0x70c96234370b13192424283808080808080ff, 0x180262010263300601a8315982028c1864888b6c40200618d3104c4cc0e22e0732b009948273010398041cc0105300c2c8c0164410a200c181820c0c0800a2801422004120010480041400106),
  (0x70c96234370b14962424283808080808080ff, 0x31904),
  (0x70c96234370b15152424283808080808080ff, 0x6060801222004120010480041400106),
  (0x70c96234370c560e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c96234370d148e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c96234570a531a2424283808080808080ff, 0xb2208),
  (0x70c96234570a919c2424283808080808080ff, 0xa401c0081c0294881b0303020c0640a0058880303800922e481053208164600b2208181840c0c080ca0806502004120010480041400106),
  (0x70c96234570a929a2424283808080808080ff, 0x92208),
  (0x70c96234570a93192424283808080808080ff, 0xb2208),
  (0x70c96234570a94962424283808080808080ff, 0x140c4080700521101905124c04a401cd898044960c40118400b03080e5290092049000618f9040f3c005ea012f1209f2804019502cb203f1081e7020c964179b0016d800a64105200c0606103030203288019408012440180c004120010480041400106),
  (0x70c96234570b119a2424283808080808080ff, 0x149820),
  (0x70c96234570c550e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c96234570c948e2424283808080808080ff, 0x14c820),
  (0x70c9624c370b13162424283808080808080ff, 0x30502),
  (0x70c9624c370d130e2424283808080808080ff, 0x30502),
  (0x70c9624c570a93162424283808080808080ff, 0x30602),
  (0x70c9624c570c930e2424283808080808080ff, 0x30602),
  (0x70c9624c670a53162424283808080808080ff, 0x6c410),
  (0x70c9624c670a92962424283808080808080ff, 0xd7800eb81071e083cd800aec00532080012440180c004120010480041400106),
  (0x70c9624c670a93152424283808080808080ff, 0xf6800fd0207e21038b821a5c1085ac146c609e9020a64102480300061801222004120010480041400106),
  (0x70c9624c670b11962424283808080808080ff, 0x5b900eb81071e08297209ee800730100012440180c004120010480041400106),
  (0x70c9624c670c530e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c9624c670c928e2424283808080808080ff, 0x14c820),
  (0x70c9624c670d118e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c96254370b12962424283808080808080ff, 0x1ed000),
  (0x70c96254370b13152424283808080808080ff, 0x63c1054e41232b05f70006b81039808168820182820c14080061801222004120010480041400106),
  (0x70c96254370d128e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c96254570a92962424283808080808080ff, 0x92208),
  (0x70c96254570a93152424283808080808080ff, 0x16c800),
  (0x70c96254570b11962424283808080808080ff, 0x1ed000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok16 : ∀ p ∈ b16.map Prod.fst, Impossible p :=
  of_valid b16 (by decide +kernel)

private def b17 : List (Nat × Nat) := [
  (0x70c96254570c530e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c96254570c928e2424283808080808080ff, 0x92208),
  (0x70c96254570d118e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c96254670b11952424283808080808080ff, 0x2dc8075c0838f0414b9048cac17f8001f4080e60205a20800061801222004120010480041400106),
  (0x70c96254670c528e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c96264370b11962424283808080808080ff, 0x1ec000),
  (0x70c96264370c530e2424283808080808080ff, 0x80e0010480041400106),
  (0x70c96264370c928e2424283808080808080ff, 0x14c820),
  (0x70c96264370d118e2424283808080808080ff, 0x1ec000),
  (0x70c96264570c918e2424283808080808080ff, 0x6904),
  (0x70c96264670c518e2424283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok17 : ∀ p ∈ b17.map Prod.fst, Impossible p :=
  of_valid b17 (by decide +kernel)

private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++ b8.map Prod.fst ++ b9.map Prod.fst ++ b10.map Prod.fst ++ b11.map Prod.fst ++ b12.map Prod.fst ++ b13.map Prod.fst ++ b14.map Prod.fst ++ b15.map Prod.fst ++ b16.map Prod.fst ++ b17.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
  rcases hp with hp | h17
  swap; exact ok17 p h17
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

private def checkK (kA : Nat) : Bool :=
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97) && !(pA.elem 98) && pA.elem 112) then true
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && !(pA.elem 98) && pA.elem 112) = true)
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
    (hfilt : (!((filterPool poolA A).elem 97) && !((filterPool poolA A).elem 98) && (filterPool poolA A).elem 112) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA2 h0out hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => h0out (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hf1 : (filterPool poolA A).elem 98 = false := Bool.eq_false_iff.mpr fun h => hbr.1 (h98 ▸ (elem_filterPool_A 98 (by decide)).mp h)
  have hf4 : (filterPool poolA A).elem 112 = true := (elem_filterPool_A 112 (by decide)).mpr (h112.symm ▸ hbr.2)
  have hfilt : (!((filterPool poolA A).elem 97) && !((filterPool poolA A).elem 98) && (filterPool poolA A).elem 112) = true := by rw [hf0, hf1, hf4]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 :=
  R38Unit21Proof.solve_all
