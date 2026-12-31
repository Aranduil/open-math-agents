import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.lean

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
  (0x64c5161b25870d19301a0a1808080808080ff, 0x1e0280),
  (0x64c5161b84c70d19301a0a1808080808080ff, 0x1e0280),
  (0x64c5161b85270d16301a0a1808080808080ff, 0x7820),
  (0x64c5161b85470c96301a0a1808080808080ff, 0x1e0280),
  (0x64c5161b85470d15301a0a1808080808080ff, 0x1a810),
  (0x64c51a1b15870d19301a0a1808080808080ff, 0x1e0280),
  (0x64c51a1b84a70d19301a0a1808080808080ff, 0x1e0280),
  (0x64c51a1b85270c96301a0a1808080808080ff, 0x1a810),
  (0x64c51a1b85270d15301a0a1808080808080ff, 0x1e0280),
  (0x64c51a1b85470c95301a0a1808080808080ff, 0x7820),
  (0x64c51a1b85868c95301a0a1808080808080ff, 0x1e0280),
  (0x64c51a1b85870c93301a0a1808080808080ff, 0x1c810),
  (0x64c5261b15870d16301a0a1808080808080ff, 0x7820),
  (0x64c5261b25870c96301a0a1808080808080ff, 0x42454054180842a016090108a842a1021111081828190a011444030150120a005044014280842a01506042550b15042055000aa808542042a0290384400c293128a1d4040cc220120a00285010064d01442805120019020206801a44003204040c800c4dca00e75003228081dc000ec1007502140700a030200141000508010600040c),
  (0x64c5261b25870d15301a0a1808080808080ff, 0x5048028140240c475026c26061ec000f41007a04140700a030200141000508010600040c),
  (0x64c5261b44c70d19301a0a1808080808080ff, 0x241401206009030028240140a681a0350a01a8300d40a007902310881880c0c420462101140700a030200141000508010600040c),
  (0x64c5261b45270d16301a0a1808080808080ff, 0x7820),
  (0x64c5261b45470c96301a0a1808080808080ff, 0x9c8260602a014b00808190018810068c02607a14011708a054180300d0201504040c800c4201090401a00502442222dca00ea50173a801914087418007700009050014280ec1007502140700a030200141000508010600040c),
  (0x64c5261b45470d15301a0a1808080808080ff, 0x48280240c0120600504802814f0980d84c0dd06001ec000f41007a04140700a030200141000508010600040c),
  (0x64c5261b45868c96301a0a1808080808080ff, 0x1091c108098a40a8440d800e80c084540dd04a505940c2c86230b31905005090274529f8010bd108621403b08042a80215100150500902842a10103051980180c04c848d00ec2010a24084444054141030506214009028402900141100a04940289000c810103400d22001902020640062675003228101dc000ec1007502140700a030200141000508010600040c),
  (0x64c5261b45870d13301a0a1808080808080ff, 0xa090050281c80800141000508010600040c),
  (0x64c5261b46270d0e301a0a1808080808080ff, 0x7810),
  (0x64c5261b46470c8e301a0a1808080808080ff, 0xa0a10a840854042060a500a24003204040d003488006408081900189b9401d4a02e75003308801dc000ec1007502140700a030200141000508010600040c),
  (0x64c5261b46470d0d301a0a1808080808080ff, 0x1e820),
  (0x64c5261b84a70d16301a0a1808080808080ff, 0x7820),
  (0x64c5261b84c70c96301a0a1808080808080ff, 0xa08805024108600141100a048210c00482800a1400509340d01a8500d41806a050310881880c0c420462101140700a030200141000508010600040c),
  (0x64c5261b84c70d15301a0a1808080808080ff, 0x48180141201b040804241086000815784c04af0425781110103584c0f40d01a8500d41806a050310881880c0c420462101140700a030200141000508010600040c),
  (0x64c5261b85470b15301a0a1808080808080ff, 0x843001206004848048280240c0421800205527409b0944984c2dd0209a0288500a240032200691000c8400627e0407c2603d8141101036a9016c2606e83000f41007a04140700a030200141000508010600040c),
  (0x64c5261b85868b15301a0a1808080808080ff, 0x10682a001900481410103042180210a0048141010320031080425d81116e088e68504bf002dc811f0980f60504bb023613030f41007a04140700a030200141000508010600040c),
  (0x64c5261b85870b13301a0a1808080808080ff, 0x1c810),
  (0x64c5261b86270b0e301a0a1808080808080ff, 0x7408),
  (0x64c5261b86470a8e301a0a1808080808080ff, 0x2014810084a0cc52d1815231140160503104957009a3a0497e0065e8031f401f118095e044090300141887a0488081b5280b623030ec1007604140700a030200141000508010600040c),
  (0x64c5261b86470b0d301a0a1808080808080ff, 0x1e820),
  (0x64c5261b86864b0e301a0a1808080808080ff, 0x1214009090048480141800a0a6ad0074680b9b400c520406e08140700a030200141000508010600040c),
  (0x64c5261b86868a8e301a0a1808080808080ff, 0x100a41ca02a62b03215050501900b030108600241200506040d102060a0240a0050508042410860010153d404656813a0288500a24003204040d0034880064080819001885f8016ac08f88c04af023623030ec1007604140700a030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x64c5261b86868b0d301a0a1808080808080ff, 0x1e820),
  (0x64c5261b8687098e301a0a1808080808080ff, 0x1c820),
  (0x64c5261b86870b0b301a0a1808080808080ff, 0x1c820),
  (0x64c5261b86870d07301a0a1808080808080ff, 0x1c820),
  (0x64c5263314c70d19301a0a1808080808080ff, 0xa8404),
  (0x64c5263315270d16301a0a1808080808080ff, 0x7820),
  (0x64c5263315470c96301a0a1808080808080ff, 0x52302),
  (0x64c5263315470d15301a0a1808080808080ff, 0x48280240c01206005048028142fc00f60c07a260210160ec0a095e084bd02311302d024068030340811a040400141000508010600040c),
  (0x64c5263324a70d19301a0a1808080808080ff, 0x48280240c0120600504802814de200cf102710a81a8600d41806a0a0340901a00c0d0204681012106810830200141000508010600040c),
  (0x64c5263325270c96301a0a1808080808080ff, 0x48302),
  (0x64c5263325270d15301a0a1808080808080ff, 0x48302),
  (0x64c5263325470c95301a0a1808080808080ff, 0x7820),
  (0x64c5263325868c95301a0a1808080808080ff, 0x29341080306080320040a8100b01485003013100a4005044028128cca0b3a0449f0134b900a4c8407e4000205410064800645264203f20139501cc2a0e80e02d3013694092fc00af50049f02339409de200012091788081f820d024068030340811a040400141000508010600040c),
  (0x64c5263325870c93301a0a1808080808080ff, 0x26851690610d330061981400c2825288038240300d032140210a8062a8080320321400c0341cc1021150013050055404289001c0a200d10222881110680064244d000683491284489034a10610060c0c8600300d10aa008544008058801a440032100189b8501cc2a084e480052a01114408883400e21001889089480064042150100b1a0380cc2a091cc0cce4040c850001e0244d000683491284489034a1060190c00601a8006420031000780800c4001e00201602f442b1a0558b02244c108550042a2010305042152001910030ae0560d20d0330a829089480064042150007816c4092f40890aa00854401cc10103050120a009030f1405b620499d0080e8444289021111032140805204021278a02db1024ce8040742221448108888190a0402900141100a04b788013c408d024068030340811a040400141000508010600040c),
  (0x64c5263326270c8e301a0a1808080808080ff, 0x4a302),
  (0x64c5263326270d0d301a0a1808080808080ff, 0x241401206009030028240140a724c049f02341302d024068030340811a040400141000508010600040c),
  (0x64c5263346468c8d301a0a1808080808080ff, 0x1b8400),
  (0x64c5263384670c96301a0a1808080808080ff, 0x3d240399441ec180f6050710a81a8600d41806a0a0340901a00c0d0204681011106808830200141000508010600040c),
  (0x64c5263384670d15301a0a1808080808080ff, 0x48280240c01206005048028143bc00f24c06b260269a0308430760504af0425781104083524c0f10a81a8600d41806a0a0340901a00c0d0204681011106808830200141000508010600040c),
  (0x64c5263384c68c95301a0a1808080808080ff, 0xa8404),
  (0x64c5263385268b15301a0a1808080808080ff, 0x48302),
  (0x64c5263385464b15301a0a1808080808080ff, 0x210c0108500842801208809025d8141d024068030340811a040400141000508010600040c),
  (0x64c5263385470a93301a0a1808080808080ff, 0x18f0080f84007c02001e018e808210c1d81412bc10976044c660623602d024068030340811a040400141000508010600040c),
  (0x64c5263386264b0e301a0a1808080808080ff, 0x1c820),
  (0x64c5263386268a8e301a0a1808080808080ff, 0x40c15000c84006201205040c0c4029010303100a40090480141800a0a1de004bf002d5811e5180842180102c1d81412f41095e046b46010a302d024068030340811a040400141000508010600040c),
  (0x64c5263386268b0d301a0a1808080808080ff, 0x401a210482a00190800c432c09042180102c0108508fc00d6640221130800c420148042140102440101a401830818193c04b5990002412009090090299a1412fc00a7a08792603d81412ec08d64c003f04141302d024068030340811a040400141000508010600040c),
  (0x64c5263386270d07301a0a1808080808080ff, 0x1c9301),
  (0x64c5263386464a8e301a0a1808080808080ff, 0x42180210a0108500241101204ac68125f801d5a0095e046568121f820d024068030340811a040400141000508010600040c),
  (0x64c5263386464b0d301a0a1808080808080ff, 0xaa404),
  (0x64c5263386468a8d301a0a1808080808080ff, 0x1c820),
  (0x64c526338647098d301a0a1808080808080ff, 0x801a4400320090510034802414700b86885c01fc00451a0504d00398201cc20cc2a094e40ca6a06533038a0701008480404c7780133c01000f00c7405000c84006204214009050020260843015e044c660741302d024068030340811a040400141000508010600040c),
  (0x64c5263386470a8b301a0a1808080808080ff, 0x280b19c0603090501d02831048048180241401206200190880e02010904218004055664092fc00c7a0865e802578119720498cc0c3f040c1302d024068030340811a040400141000508010600040c),
  (0x64c5263386470c87301a0a1808080808080ff, 0x281401406d024068030340811a040400141000508010600040c),
  (0x64c52a1b15870c96301a0a1808080808080ff, 0x190888014280943007a0083c2041e00ae4060680a2140289000c810103400d22001902020640062475024bf003e940127c08f850179a8014d4080f41007a04140700a030200141000508010600040c),
  (0x64c52a1b15870d15301a0a1808080808080ff, 0x9050048180240c00a09005029b13008898107608140700a030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24030000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x64c52a1b25870c95301a0a1808080808080ff, 0x7820),
  (0x64c52a1b44a70d19301a0a1808080808080ff, 0x1a8300),
  (0x64c52a1b45270c96301a0a1808080808080ff, 0x8112301486e140730682a02c0cc2a0f85207c2503e9401f43000e141cc0520458900f40107840a20150a01440a430200310200d198541f0a40f84a05d280be8600741020120a00285001424f0a02e45021d0600e82800f41007a04140700a030200141000508010600040c),
  (0x64c52a1b45270d15301a0a1808080808080ff, 0x241401206009030028240140a6a4c0652606e83007414007608140700a030200141000508010600040c),
  (0x64c52a1b45470c95301a0a1808080808080ff, 0x7820),
  (0x64c52a1b45868c95301a0a1808080808080ff, 0x5b012980a400c04c060164b430b3a0459d0220282201409668505cc80a1b1400dc0406206009048848e0330031980925281604824e42027212030098020688494708620619d022e64059198184e180370110030a8807006c408050240102ad01442805120019020206801a44003204040c800c40dc8006e08140700a030200141000508010600040c),
  (0x64c52a1b45870c93301a0a1808080808080ff, 0x13428a1e00a08a834402a1811c00281200813720113405102060a500a20721020019020206801a44003204040c800c4e4220720300c6404a038050181072080390201c80800141000508010600040c),
  (0x64c52a1b46270c8e301a0a1808080808080ff, 0x1e820),
  (0x64c52a1b46270d0d301a0a1808080808080ff, 0x9050048180240c00a09005029a93019498187608140700a030200141000508010600040c),
  (0x64c52a1b46470c8d301a0a1808080808080ff, 0x7810),
  (0x64c52a1b84a70c96301a0a1808080808080ff, 0x1a8300),
  (0x64c52a1b84a70d15301a0a1808080808080ff, 0x1a8300),
  (0x64c52a1b84c70c95301a0a1808080808080ff, 0x7820),
  (0x64c52a1b85270b15301a0a1808080808080ff, 0x108600240c0090900905004818084300204480205527409d01442805120019100348800642003135260220206f1202ca4c0dd0600e82800ec1007604140700a030200141000508010600040c),
  (0x64c52a1b85864b15301a0a1808080808080ff, 0x42180210a01085002411012048bf003ea4012f408f89017b48001d9000ec1007604140700a030200141000508010600040c),
  (0x64c52a1b85870a93301a0a1808080808080ff, 0x1c810),
  (0x64c52a1b86270a8e301a0a1808080808080ff, 0x1e820),
  (0x64c52a1b86270b0d301a0a1808080808080ff, 0xea140e81c003104406824040910090933c0429e8218098c10025200190c00d00c41104214010244058128fc00c7c0261e8125f801b3a00d5d0075260257811a3a0488081bc480b293030ec1007604140700a030200141000508010600040c),
  (0x64c52a1b86470a8d301a0a1808080808080ff, 0x801a420031200190400940080d400320210c010850101037a101646606a03805018101e0800f0200780800141000508010600040c),
  (0x64c52a1b86864a8e301a0a1808080808080ff, 0x1e820),
  (0x64c52a1b86864b0d301a0a1808080808080ff, 0x42180210a01085002411012048bf003e34012bc08f89017148101d9000ec1007604140700a030200141000508010600040c),
  (0x64c52a1b86868a8d301a0a1808080808080ff, 0x101a0842800e02846617a0288500a24003204040d003488006408081900189233030dc8006e08140700a030200141000508010600040c),
  (0x64c52a1b8687098d301a0a1808080808080ff, 0x1c820),
  (0x64c52a1b86870a8b301a0a1808080808080ff, 0x1c820),
  (0x64c52a1b86870c87301a0a1808080808080ff, 0x1c820),
  (0x64c52a2b15270d16301a0a1808080808080ff, 0x7820),
  (0x64c52a2b15470c96301a0a1808080808080ff, 0x8034480064080a2238292458844018307c0283621442a848fc00e66107312831d8091030353700066056408a401550081818250c00845802c1201206002848400940809100a08805025981496404248052040415000c8400624d5024bf00237821b6a0093e046ca813cd4000fc10721012407012030200141000508010600040c),
  (0x64c52a2b15470d15301a0a1808080808080ff, 0x31302),
  (0x64c52a2b15868c96301a0a1808080808080ff, 0x1e9401),
  (0x64c52a2b15870d13301a0a1808080808080ff, 0x48280240c0120600504802814f6200ee0c07702836c409d8980244c0a407012030200141000508010600040c),
  (0x64c52a2b24a70d19301a0a1808080808080ff, 0x28302),
  (0x64c52a2b25270c96301a0a1808080808080ff, 0xdc82202aa068e02681c0340a11e1481f094097e004dd02375401024140050a0af0425e81190184595027aa801e8300f4140645012407012030200141000508010600040c),
  (0x64c52a2b25270d15301a0a1808080808080ff, 0x48280240c01206005048028142fc00ea4c04bd023e8300f414007e082407012030200141000508010600040c),
  (0x64c52a2b25470c95301a0a1808080808080ff, 0x7820),
  (0x64c52a2b25868c95301a0a1808080808080ff, 0x201600705006026014110201600c02c028120301302c42b90901804c0103424a5427405092014810105400320200c85f801fc20097a047b8800048246e20207e082407012030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20520000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x64c52a2b25870c93301a0a1808080808080ff, 0x401a2400320405115e80120d0304e18390181a028421d02106a12402902020a80064200310bf0026e811be2008120a0af0425e811b6204f71002407012030200141000508010600040c),
  (0x64c52a2b26270c8e301a0a1808080808080ff, 0x8034480064080a20102c0900a45088d2814290060cd08844c16018501b009804148410342028448090300281200a0c4123400c054408a410303022540050440a1128e43080a048102442f0192bc0290aa10150a01a824b38088120600283040094900a408082a00190800c433c085d5004af02365409eaa00705012407012030200141000508010600040c),
  (0x64c52a2b26270d0d301a0a1808080808080ff, 0x48280240c0120600504802814d4980d95026407012030200141000508010600040c),
  (0x64c52a2b44670d19301a0a1808080808080ff, 0x1a8300),
  (0x64c52a2b45268c96301a0a1808080808080ff, 0x401a2400320405101712402a0c013060200d0028120301311224031290803060842c02a14009048014242004a1122400c04c0a850050910120900284840094040a800a08810224e5405d014208082a00190800c4f8a00ee0c0770283e8300f4140645022407012030200141000508010600040c),
  (0x64c52a2b45270d13301a0a1808080808080ff, 0x241401206009030028240140a17e00752602b9301dc0a093e04552607e8300f414007e082407012030200141000508010600040c),
  (0x64c52a2b45468c95301a0a1808080808080ff, 0x200d12001902028898884721012407012030200141000508010600040c),
  (0x64c52a2b45470c93301a0a1808080808080ff, 0x100689000c81014446852407048100680240c00a0480204c4009470942b20212402902020a80064200310bf0024f8110fc10721012407012030200141000508010600040c),
  (0x64c52a2b45868c93301a0a1808080808080ff, 0x7820),
  (0x64c52a2b46268c8e301a0a1808080808080ff, 0x200d120019020288c45608421637090061406c026010521040d080a11201409005061709080a112224481122400504402812235080421600b030054240241200506080128e54057414286052040415000c8400627c500762813383009c0a0705012407012030200141000508010600040c),
  (0x64c52a2b46270d0b301a0a1808080808080ff, 0x120a009030048180141200a05352602a93039c1804e0502407012030200141000508010600040c),
  (0x64c52a2b46468c8d301a0a1808080808080ff, 0x8034480064080a2080128448900301300e06009048400940141100406a62a13a02841030348052040415000c840062661102407012030200141000508010600040c),
  (0x64c52a2b46470c8b301a0a1808080808080ff, 0x401a2400320405114aa41014110050688742043a040240c072090290c0100680c212048560052a043a0440183300340090304009401411004058cf020e9405d014208181a40290412842090308082a00190800c427c08e61102407012030200141000508010600040c),
  (0x64c52a2b84670c96301a0a1808080808080ff, 0x1a8300),
  (0x64c52a2b84670d15301a0a1808080808080ff, 0x1a8300),
  (0x64c52a2b84a68c96301a0a1808080808080ff, 0x28302),
  (0x64c52a2b84a70d13301a0a1808080808080ff, 0x28302),
  (0x64c52a2b84c68c95301a0a1808080808080ff, 0x42180210a0108500141100a04b40d01a8500d41806a050310881880c0c4204621012407012030200141000508010600040c),
  (0x64c52a2b84c70c93301a0a1808080808080ff, 0x10068820288400623a501740d01a8500d41806a050310881880c0c4204621012407012030200141000508010600040c),
  (0x64c52a2b85268b15301a0a1808080808080ff, 0x200d12001902028808430042140090480242402412012050210c0081120081539901740509201481010540032100189a9301f41807a0a02407012030200141000508010600040c),
  (0x64c52a2b85270b13301a0a1808080808080ff, 0x48052100188c9a04d0380681423c4903e22812fc00b9d006b9023a9301024140090a0af0425d81190184599025c680aa9303f41807a0a02407012030200141000508010600040c),
  (0x64c52a2b85464b15301a0a1808080808080ff, 0x42180210a0108500241101204bd48025e811ed200721012407012030200141000508010600040c),
  (0x64c52a2b85470a93301a0a1808080808080ff, 0x401a240032040511804c001a0504214009030010262004a384a144640cc8084900a408082a00190800c42ec08f21012407012030200141000508010600040c),
  (0x64c52a2b85864b13301a0a1808080808080ff, 0x1ea401),
  (0x64c52a2b85868a93301a0a1808080808080ff, 0x401a240032040511804c001a05344a11a8109a02840d0a408c81a402902020a80064200312407012030200141000508010600040c),
  (0x64c52a2b86264b0e301a0a1808080808080ff, 0x1c820),
  (0x64c52a2b86268a8e301a0a1808080808080ff, 0x2a302),
  (0x64c52a2b86268b0d301a0a1808080808080ff, 0x401a2400320405104009415c05842140102440101ad0284081819c490ae228595884b99017405092014810105400321001892b4092fc00a7a0875260257811b1a0487e082407012030200141000508010600040c),
  (0x64c52a2b8627098e301a0a1808080808080ff, 0x401a2400320405112014880064200311ce803558102bc08d95025c680baa30045181705012407012030200141000508010600040c),
  (0x64c52a2b86270b0b301a0a1808080808080ff, 0x100689000c81014448052200190800c49720497e005ce8031e821d498095e046cc812e34055498187e082407012030200141000508010600040c),
  (0x64c52a2b86270d07301a0a1808080808080ff, 0x1a1300),
  (0x64c52a2b86464a8e301a0a1808080808080ff, 0x108600842804214009044048122fc00fa5004bb023d94000fc10705012407012030200141000508010600040c),
  (0x64c52a2b86464b0d301a0a1808080808080ff, 0x8430042140210a0048220240917e007d4803e34010121417a084af02363409ed200629012407012030200141000508010600040c),
  (0x64c52a2b86468a8d301a0a1808080808080ff, 0x1c820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26550000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x64c52a2b8647098d301a0a1808080808080ff, 0x2034400940101310a81a40290800c410105400320801280101a80064042180210a05f801aac08d9d004090505e8212bc08d95026407012030200141000508010600040c),
  (0x64c52a2b86470a8b301a0a1808080808080ff, 0x100689000c8101441022900d044140580c41204214009030140580c41201a08880128108500240c0080a80202dd81418f410c9d025d280ba028430b02480520825084120610105400321001885f8012ec0887e082407012030200141000508010600040c),
  (0x64c52a2b86470c87301a0a1808080808080ff, 0x1a1300),
  (0x64c52a2b8686498e301a0a1808080808080ff, 0x8430042140210a00482200a0a00809809025ab40175a0095e04752812e34050fc10705012407012030200141000508010600040c),
  (0x64c52a2b86864b0b301a0a1808080808080ff, 0x8430042140210a004822024097a9007c68025781171a02e29022407012030200141000508010600040c),
  (0x64c52a2b8686898d301a0a1808080808080ff, 0x8034480064080a200404c0101a2004a388a17405092014810105400321001885f8012bc0887e082407012030200141000508010600040c),
  (0x64c52a2b86868a8b301a0a1808080808080ff, 0x100689000c8101444a8422407012030200141000508010600040c),
  (0x64c52a2b86868c87301a0a1808080808080ff, 0x1a1300),
  (0x64c52a2b8687098b301a0a1808080808080ff, 0x1c820),
  (0x64c52a3315270c96301a0a1808080808080ff, 0x1a102),
  (0x64c52a3315270d15301a0a1808080808080ff, 0x9050048180240c00a0900502999301cc1a0c44c08cc8081d820d024068030340811a040400141000508010600040c),
  (0x64c52a3315470c95301a0a1808080808080ff, 0x7820),
  (0x64c52a3315868c95301a0a1808080808080ff, 0x1e8400),
  (0x64c52a3315870c93301a0a1808080808080ff, 0x1e8400),
  (0x64c52a3325270c95301a0a1808080808080ff, 0x7820),
  (0x64c52a3326270c8d301a0a1808080808080ff, 0x7810),
  (0x64c52a3345268c95301a0a1808080808080ff, 0x482a6440c140a850088b00444a00c02c800c4040890040aa00191981c198e04e80e00007800e10601c14400d2000780e228540062400321242cbe00900dc08440380c0130111600301340032100188060160408902a14037011000c800815018058070500481402412200e1100188048243020a680e00007800811222448261514098310030a08232081828007800e106cc460b9101de880910898800642486942e248b00a40dc0401d018210b00a850800640401a10018806016401c2200310c0829a0380001e011224216604048248807004458010224028120141106e400370401b102d024068030340811a040400141000508010600040c),
  (0x64c52a3345270c93301a0a1808080808080ff, 0x66056148601aa0580aa4066816998450d981ac501a201506540a6002a018068290c001026800640401a007049000c84006226c5040c034800c40300d00e090200d1991414cca0852180150a002a902004a0401a00c034003c00a4302003100204c4fa0170d02b8581597400c9a0421d02081829362820601a400620180680704810068cc8a0a66504290c008112040a80521800c03408112400620040980704804818024142625162015014860080950180aa0019040094024141002500204c1b3030542802054005044028122fc0093e0443d0401e810d024068030340811a040400141000508010600040c),
  (0x64c52a3346268c8d301a0a1808080808080ff, 0x185029800a8038184f410cc542540a0da038098c44f84a0200191988c140183400d2222a93198c08c0e006c50033091000c8400627c0a050060dd08c07a20218501be050280306e84603d1010c280c048140241206a0a0200d0100680080d42cc0a02624048248807002a18014224081600140900a08be050280306e8460012050050240101a2bc08dc5027e8800f440430b0106e400370401b102d024068030340811a040400141000508010600040c),
  (0x64c52a3346270c8b301a0a1808080808080ff, 0x1e820),
  (0x64c52a3384670c95301a0a1808080808080ff, 0x7820),
  (0x64c52a3384a68c95301a0a1808080808080ff, 0x8430042140210a0028220140962150350c01a8300d414006c40b40901a00c0d0204681012106810830200141000508010600040c),
  (0x64c52a3384a70c93301a0a1808080808080ff, 0x210c0108500842800a0880204c028122bc1095e04710a81a8600d41806a0a0340901a00c0d0204681012106810830200141000508010600040c),
  (0x64c52a3385264b15301a0a1808080808080ff, 0x1c810),
  (0x64c52a3385270a93301a0a1808080808080ff, 0x42180210a00481801a0500d01a00190e1285001e0020448090304009401a03400321001885f8012ec0888d8083d0401e810d024068030340811a040400141000508010600040c),
  (0x64c52a3385864a93301a0a1808080808080ff, 0x1e8400),
  (0x64c52a3386264a8e301a0a1808080808080ff, 0x1c820),
  (0x64c52a3386264b0d301a0a1808080808080ff, 0x1c820),
  (0x64c52a3386268a8d301a0a1808080808080ff, 0x380a8006420031007015000c84006201209009029000c801c05352043342827581115d0181f009a818065a1030909428d00362800381208430020580210a11b3008518106e400370401b102d024068030340811a040400141000508010600040c),
  (0x64c52a338627098d301a0a1808080808080ff, 0x13d042d581173202b420500e814048280101310025200190c00d00c411042140102440101a2fc00d56046ce80257811b2a04a28c083b0401d810d024068030340811a040400141000508010600040c),
  (0x64c52a3386270a8b301a0a1808080808080ff, 0x1e820),
  (0x64c52a3386270c87301a0a1808080808080ff, 0x1a820),
  (0x64c52a3386464a8d301a0a1808080808080ff, 0x42180210a00780200141000508010600040c),
  (0x64c52a338686498d301a0a1808080808080ff, 0x210c01085008428012088090245f8012bc088764003b0401d810d024068030340811a040400141000508010600040c),
  (0x64c52a3386864a8b301a0a1808080808080ff, 0x1e820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26100000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x64c52a4b15470b15301a0a1808080808080ff, 0x88640240c009092c81320682401a050120600484808054101090405800205511340a3a04f80a229c810c804480064400d2000780602848006420031370603b1301dc0a0f3900222605c840400141000508010600040c),
  (0x64c52a4b15868b15301a0a1808080808080ff, 0x1080d032409040583008894a888e404400d02a9091060206e4060400320c0509000c8400626685047f003b1301dc0a0f390000904802424672024e4c003f0411130200141000508010600040c),
  (0x64c52a4b15870b13301a0a1808080808080ff, 0x1800a808516088830405800905002428c107000409878817da041cd0a0cb90259680b2c40be402200d01990889c80c080064400d2000780602848006420031370603b1301dc0a0f390029c8109130200141000508010600040c),
  (0x64c52a4b25270b15301a0a1808080808080ff, 0x28302),
  (0x64c52a4b25864b15301a0a1808080808080ff, 0x1da400),
  (0x64c52a4b25870a93301a0a1808080808080ff, 0x100388001e0044513009800340a800642446125029061a8030c4200d0280680d804486844210025009031000c8400625790063c813dc40000141000508010600040c),
  (0x64c52a4b26270a8e301a0a1808080808080ff, 0x1006484154020b80142141814402a14016050200c80202a80064102291c07000a10a8e07081d02a2e842900e00101570502300890d0884800642003124e2128030648070062058112251e8218f210c198a614451000c80101549d024eb0220542802c0a0120a0090300a10a0c0a2016050090501006480064380448811488030630142020b8014214400940240c2a444d201c1000c84006202244a3d0431e4218ba108205801024527109401832403803102c089128f410c790860cc530a228040b040032004055274093ac088150a00b0280482800a0a005060200c80202a80064400e2200190003c03014218081a4e03280306012130120600283040094b284881a08acb022202900409108084aae803aa3018ba04f5500214605c140400141000508010600040c),
  (0x64c52a4b45268b15301a0a1808080808080ff, 0x28302),
  (0x64c52a4b45270b13301a0a1808080808080ff, 0x28302),
  (0x64c52a4b45464b15301a0a1808080808080ff, 0x1920c001a03721201d05006d81167202cd4c006a6051130888944270514ca6076120b0ac300948299002860016401a2000f0040424048120081504819022215920c0e4208521060068144049830103080a4004848080546402240032100708003c00888564830024891804c001a0546d02590109000c84006276900324811c840400141000508010600040c),
  (0x64c52a4b45470a93301a0a1808080808080ff, 0x102688070400c2824214099446400a1800581022c80344090b0018068290c0003c01010901206006848034060300d052180110c8202120240c004098100a8c8044800640401a09380e1c4480a4301b006eb8810e9804e420410229040424048180803400409a3c812c808480064200310db023c840400141000508010600040c),
  (0x64c52a4b45864b13301a0a1808080808080ff, 0x1820e0e4022321050240c9000c80408d10025200190003c010109020160090240102608034200313041c1c80446420a200310200d0024280121266850724180800c401a0376900324811c8440e4060196800cb0206520200141000508010600040c),
  (0x64c52a4b45868a93301a0a1808080808080ff, 0x100688022a80988304842a20151c84040c4140808480405480344011540620a22464112302098831122402421480344001e0448a23009800340691981c48c0a201c018818c026000d02840424010268006406212100188803440115404c41824215100a840062080848200d1000c80101546b0259a80bc84040c414012050090486581000141000508010600040c),
  (0x64c52a4b46264b0e301a0a1808080808080ff, 0x2c302),
  (0x64c52a4b46268a8e301a0a1808080808080ff, 0x44e42626a120581802a12005062201c00202a80064400d2110549e1300220520160600a84801418880700080ab82811e82818c0e04003210018913c09c026001d01b222a3e111089c0cc4e0640484c2029010109596046278120581802a12012090028300481489e04c4e42626a121a10802c0c01509009048014180d0146a8c06346010a302e0a02068500342401a10200141000508010600040c),
  (0x64c52a4b46268b0d301a0a1808080808080ff, 0x1402a8201d02244818081840520600166002a01a0a00c8280481405d0581905300e09100e00cc05601112370131b4090fc042b05105a6064489060068200c18891206020602412012052422a0201d01014800406b70283a8341401a2000f0042415000c82004a480560403a02120a3014204216009048400941014800406a00190800c400aaa601303009800740622448080a400282c800c40803401a0a00c8280481401214009090200d00101a8dc04c4f0242aa2419112cd11007e0083e80407412cf010e49083240c1100e010109020580102449e821d498087e083248112130200141000508010600040c),
  (0x64c52a4b46270d07301a0a1808080808080ff, 0x1a9301)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26190000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x64c52a4b46464a8e301a0a1808080808080ff, 0x80643080d02215041540600166002a008aa10060d98060090854402a040424014140403201204804055000c8401c2000f0024215980c080064200313368031b409eca0007e08330881c140400141000508010600040c),
  (0x64c52a4b46464b0d301a0a1808080808080ff, 0x19a400),
  (0x64c52a4b46468a8d301a0a1808080808080ff, 0x1d028180a81842800a0b00e0a007014202120403201205004054080640101500406a001904009409091048428210b00c8600121300e060070144009410148012090040540101a80064200313308812130200141000508010600040c),
  (0x64c52a4b4647098d301a0a1808080808080ff, 0xe81414860040320610a0110a80a122050830221500404c0101a80064100250200d0020260080d40032100189000c80121501d028290c0080640c2140221510018810068b2c08c5d02409050048180a4300610a0110a8800c4800640120a2001900101a02c09596047c4502202121014819e043308812130200141000508010600040c),
  (0x64c52a4b46470a8b301a0a1808080808080ff, 0x488e00d2810484880d045980600a4304790863e8021fc000fc100080a8100c8048186006800405900189000c8cc06047902730880e130050981184a00c24206120200141000508010600040c),
  (0x64c52a4b46470c87301a0a1808080808080ff, 0x50280280d9844000141000508010600040c),
  (0x64c52a4b84670b15301a0a1808080808080ff, 0x200711000c830103200313f4003ca441cd0a0f2980700981e8600c43807690075260339301dc0a082041b9480b29303741803a0a01106808830200141000508010600040c),
  (0x64c52a4b84a68b15301a0a1808080808080ff, 0x10d05042180090480242410d0504218002055881448414402042a00190602848006402052100189a9301dc0a0ce4c02106810830200141000508010600040c),
  (0x64c52a4b84a70b13301a0a1808080808080ff, 0x42180210a004828012146681840204c1f82065a02e20512105100810a80064180a12001900814840062668504ef00374811d4980ae4c0770282578213ac08aa4c0e106810830200141000508010600040c),
  (0x64c52a4b84c64b15301a0a1808080808080ff, 0x4822024090421800904404812084300090a004849da400c4220620303108118840400141000508010600040c),
  (0x64c52a4b84c70a93301a0a1808080808080ff, 0x42180210a00481801a0500d01a0019100348001e0100250025482021208430004098c31080481801a0500d01a00190800c43bc008de084eb0220b502c4220620303108118840400141000508010600040c),
  (0x64c52a4b85858a93301a0a1808080808080ff, 0x100688003c0011541800580a80c20212084300080a92a0ca022a8401a2000f00c3405804c0c0222181068c002c188180140d1860480a80c202120843000409a9c813c840880064400d2000780602068006420031338283dc040fe000fe040774203b8141ee20001d0800e8100740400141000508010600040c),
  (0x64c52a4b86258a8e301a0a1808080808080ff, 0x4428022120110900283001414ce0a0fd400754603b8141eaa004e8c0214605c140400141000508010600040c),
  (0x64c52a4b86270b07301a0a1808080808080ff, 0x1a9301),
  (0x64c52a4b86458a8d301a0a1808080808080ff, 0x7015000c8801a400e02a00190800c42004a40032008851000c80080d668504070242021208430042140210c010850001e0042180210a023a02ee2004ccc03188092130200141000508010600040c),
  (0x64c52a4b86470a87301a0a1808080808080ff, 0x30098001406e4a02c8cc0fc2601e128000141000508010600040c),
  (0x64c52a4b8685498e301a0a1808080808080ff, 0xd00e03000b021190090340640a4006241542c1ca41981c186a05819028100d1f028138c488de00c0c8498846003e010421800c8442029003e01019088210a1804c00321400505002831f1011b8c08fcc005e7002778011fc009ce0443f041c140400141000508010600040c),
  (0x64c52a4b8685898d301a0a1808080808080ff, 0x1e05013060098282029000a0b030190188898c0c0032034003200404c0101a040340311200c80d000c8400627c0a040781404c180260a080a400282c0c064400622003100404d8c060040346705071818007c02c02602003100c80d8c440c026007f0010018806406c6220601300210a010860c622001f0200f014c0054a2a0a81901b00889718111014800406a00190800c40080d0201a0210a0578052ba028620a13d042c740502214011090ef0025f80139c0887e083188112130200141000508010600040c),
  (0x64c52a4b86858a8b301a0a1808080808080ff, 0xa12200a0d0421800884899145400620201a00885003c0a0d481042180040559c1411d8818ccc0fb8081d40c00fc10631100142158c0c0c026001902b18810e130050981184a00c24206120200141000508010600040c),
  (0x64c52a4b86864b07301a0a1808080808080ff, 0xc02602003100280dcb401e1a02f84c03c25018a40800141000508010600040c),
  (0x64c52a4b86868a87301a0a1808080808080ff, 0x6013010018801406d1980c8cc0fc2601e128000141000508010600040c),
  (0x64c52a4b86870987301a0a1808080808080ff, 0x1c820),
  (0x64c5325315268b15301a0a1808080808080ff, 0x405802024410122040a8020448d9423e2281334403b90073260398341f32007a1803d050111302f024019b000cd0206640400141000508010600040c),
  (0x64c5325315464b15301a0a1808080808080ff, 0x1e8400),
  (0x64c5325315470a93301a0a1808080808080ff, 0x1e8400)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26415000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x64c5325325264b15301a0a1808080808080ff, 0x114a203820c11506c9060200d10007801244401a0540032022a14003c00922464830006815000c840062788a0774803f2400f43007a0a0324809e048000141000508010600040c),
  (0x64c5325325270a93301a0a1808080808080ff, 0x5390257280be86000fe007a0a003f041e048000141000508010600040c),
  (0x64c5325325864a93301a0a1808080808080ff, 0x1e8400),
  (0x64c532534646498d301a0a1808080808080ff, 0x3301801a504050a202841bc0180616082094410482800781000c81004a0401a00404c0101a8006420031330881e048000141000508010600040c),
  (0x64c5325384664b15301a0a1808080808080ff, 0x40032006815f2080f9200781201106808830200141000508010600040c),
  (0x64c5325384670a93301a0a1808080808080ff, 0x200711000c8040832e5015625091a14954b02e2052006814034068006402041900188881c005a81781201106808830200141000508010600040c),
  (0x64c5325384c64a93301a0a1808080808080ff, 0x1e8400),
  (0x64c5325385258a93301a0a1808080808080ff, 0x1f4400fa0407a1803d050007402f024001d0800e8100740400141000508010600040c),
  (0x64c532538625498e301a0a1808080808080ff, 0x1e1400),
  (0x64c532538625898d301a0a1808080808080ff, 0x2003100c80df4080fa20007e08114605e048000141000508010600040c),
  (0x64c5325386264b07301a0a1808080808080ff, 0x1c820),
  (0x64c5325386268a87301a0a1808080808080ff, 0x50280280de048000141000508010600040c),
  (0x64c532538645498d301a0a1808080808080ff, 0x801c4000f00142880640a03203400320401280402a0101300406b382820640a0320340032100189e048000141000508010600040c),
  (0x64c5325386464a87301a0a1808080808080ff, 0x50280280de048000141000508010600040c),
  (0x64c5464b15470b0e301a0a1808080808080ff, 0x7408),
  (0x64c5464b25470a8e301a0a1808080808080ff, 0x805404022220111080a40404251f401f1180f80e0409030014188ba04e750028460589404334100770003b0201d40400141000508010600040c),
  (0x64c5464b25864b0e301a0a1808080808080ff, 0x64202),
  (0x64c5464b25868a8e301a0a1808080808080ff, 0x2015010088840424d014431405200310100b060a0295c04cad0247f0020581856c08f88c07c07022f81100a0c46d0273a80142302c4a040770003b0201d40400141000508010600040c),
  (0x64c5464b25868b0d301a0a1808080808080ff, 0x402a0201114a4c02426041ec00024120090903d0401e40400141000508010600040c),
  (0x64c5464b25870d07301a0a1808080808080ff, 0x1e1301),
  (0x64c5464b84670b0e301a0a1808080808080ff, 0x7408),
  (0x64c5464b84c64b0e301a0a1808080808080ff, 0x64202),
  (0x64c5464b84c68a8e301a0a1808080808080ff, 0x80344305010214180b84005c08800642003100b808108502015010088840520800c40842801209002830014143bc00ad6047c4603e03813b4108de046e460142302c4220620303108118840400141000508010600040c),
  (0x64c5464b84c70d07301a0a1808080808080ff, 0x1e1301),
  (0x64c5464b85458a8e301a0a1808080808080ff, 0x88500442402212005060028299c141ce8206f4007f0203b9101f1180f80e07702839d400b9180508c0b128081d81000141000508010600040c),
  (0x64c5464b85470b07301a0a1808080808080ff, 0x1e1301),
  (0x64c5465315470a8e301a0a1808080808080ff, 0x50302),
  (0x64c5465315470b0d301a0a1808080808080ff, 0x50302),
  (0x64c5465315864b0e301a0a1808080808080ff, 0x50302),
  (0x64c5465315868a8e301a0a1808080808080ff, 0x50302),
  (0x64c5465315868b0d301a0a1808080808080ff, 0x50302),
  (0x64c5465315870d07301a0a1808080808080ff, 0x50302),
  (0x64c5465325270a8e301a0a1808080808080ff, 0x7c120424a4402426a9290685200102a1804c08fa00d78407d0603ca301ad180900a83d0503d81412f410812060028303d8118ba04ed500284605a140400141000508010600040c),
  (0x64c5465325470a8d301a0a1808080808080ff, 0x62112001900202a2345043d02750810a8084c022401c02a00190800c49ea00ef10017100942302d420201e0800f0200780800141000508010600040c),
  (0x64c5465325864a8e301a0a1808080808080ff, 0x1a9400)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x64c5465325864b0d301a0a1808080808080ff, 0x1ba400),
  (0x64c5465325868a8d301a0a1808080808080ff, 0x80384001e002442a00190800c4401c2000f0012215000c84006234051084414473030fa8003d40b501100740a4006240032216a1300388680a26a0223008882160a03a0510882a00190200940402c0080a802035e12818da04ad101d681080740a8006420031000781a8480d40606f1001788094230200141000508010600040c),
  (0x64c546532587098d301a0a1808080808080ff, 0x2c211200190200940080d032142006910030a048a402442984700d21402290518aa0200190800c403a052cb015e5009000c81004a020161401a04022202c094f5004090507682196a04ef1001a4600c230200141000508010600040c),
  (0x64c5465325870a8b301a0a1808080808080ff, 0x1a80c080064004058100b0800c43ac02bc501750810f18042fc00d5a0863e8023f4012bc108120607b0231e4095ca02ef10003f8014230200141000508010600040c),
  (0x64c5465325870c87301a0a1808080808080ff, 0x13d401),
  (0x64c5465345264b0e301a0a1808080808080ff, 0x4c302),
  (0x64c5465345268a8e301a0a1808080808080ff, 0x152028010154003223701313c09ad48042c86424250945255aa0256a40024a48081120fc086a4840242455212002c0c01509009048014180240a664504bf003e8301e5180900a83d0503d81412f410d48c0284605a140400141000508010600040c),
  (0x64c5465345268b0d301a0a1808080808080ff, 0x6615040078192440c0260601112a6813000c8401c2000f00804440482401212080250020340910a80064200310ef003e22812fc00b5a0879260369301f4140820543b02825782136c08d64c03248110930200141000508010600040c),
  (0x64c5465345270d07301a0a1808080808080ff, 0x1c9301),
  (0x64c5465345464a8e301a0a1808080808080ff, 0xa9404),
  (0x64c5465345464b0d301a0a1808080808080ff, 0x100a9296100094c01d018891402049820111009090100a8048220080d194c0d50089000c85404240032100189534092fc00e6d004af0422f8118da04ee900324811a840400141000508010600040c),
  (0x64c5465345468a8d301a0a1808080808080ff, 0x80d0321400e814a804401c0540032100708003c080064200312af00399501ec0a0d48502a6a031b501cc2a0c4d4262781353900a9c0440032002034125068cc0cf60504190a152140a9a80c6d4040e80d9854196c08c4d4262781353900a9c0400e06009048048142bc10d48c0284605a840400141000508010600040c),
  (0x64c546534547098d301a0a1808080808080ff, 0x402a594064c6606a8044800642a021200190800c4aaa0497e0065b0232d4118fa008fd004af0422f8118ea0487f00184605a840400141000508010600040c),
  (0x64c5465345470a8b301a0a1808080808080ff, 0xd08650101508484809030d08650240c0080a80202d1e409d42047605066c81263303a90a02a011084415000c8801a440032000780800c4801a4084a1012a15f0481dc0a0ba5017e0183423808f204e60527788013c408a90846a1100242901210a048832a021200190a804410903548c0284605a840400141000508010600040c),
  (0x64c5465345470c87301a0a1808080808080ff, 0x300980800c400a036750067a80355409ec880e65407c2603e1281cc8a0c75027a2601a840400141000508010600040c),
  (0x64c546534586498e301a0a1808080808080ff, 0x1a9400),
  (0x64c5465345864b0b301a0a1808080808080ff, 0xe38050c424780b05c680a6f801d5a008be04600190800c455a02ee900324811a8440d4060196800cb0206520200141000508010600040c),
  (0x64c546534586898d301a0a1808080808080ff, 0x468a01244801a08833014d68213340835908633813904284ba028b50545a42a53303acc0407d01220151a8404211030620a08054009112048850620a0805400101a0101340032031090800c4849a01008888d140248900341106602a201504220620150200310200d0d682136c0899a041ac84319c09c821429d0145e80a2d415d42020620a009028048243bc0095e085846046682000141000508010600040c),
  (0x64c5465345868a8b301a0a1808080808080ff, 0x92240424241881832c021940188441421206d4060400320100b0080580101500405a00190800c456a02d48c02846046581000141000508010600040c),
  (0x64c5465345868c87301a0a1808080808080ff, 0xc02602003100280d9d4015ea00b95017b220399501f0980f84a07322839940956a02f44c00cd0406681000141000508010600040c),
  (0x64c546534587098b301a0a1808080808080ff, 0x848500404c628a05542281d0295308ba804403a030721000700d000c803a030701200700d000c84006238cc0184605a8440201506a0300c74006380431901072080390201c80800141000508010600040c),
  (0x64c5465384670a8e301a0a1808080808080ff, 0x84415000c815303c2d12700891000c8400627e400684701804c0f4300ee410732283a9600c43806e5007d06035a301f4140f605079460008106a1181685011106808830200141000508010600040c),
  (0x64c5465384670b0d301a0a1808080808080ff, 0x77801),
  (0x64c5465384a64b0e301a0a1808080808080ff, 0x781003c040a48876840710e01d8301ec0a09da0846f0238b409d9a00685012106810830200141000508010600040c),
  (0x64c5465384a68a8e301a0a1808080808080ff, 0x4a302),
  (0x64c5465384a68b0d301a0a1808080808080ff, 0x77801),
  (0x64c5465384a7098e301a0a1808080808080ff, 0x200e120019040222040a40120a0028280202631501102848210c010850cc8a09de005b4603d81413b410cd60406f023ca30061181685012106810830200141000508010600040c),
  (0x64c5465384a70b0b301a0a1808080808080ff, 0x77801),
  (0x64c5465384a70d07301a0a1808080808080ff, 0x189300),
  (0x64c5465384c64a8e301a0a1808080808080ff, 0xa9404),
  (0x64c5465384c64b0d301a0a1808080808080ff, 0x77801)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26730000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x64c5465384c68a8d301a0a1808080808080ff, 0x108600842801f00aaf00207c080428354e400210c01085003e0101d01a6b02207c080428354e40007030048240240a1de0047b0235b1012bc109d6046a660142302c4220620303108118840400141000508010600040c),
  (0x64c5465384c7098d301a0a1808080808080ff, 0x77801),
  (0x64c5465384c70a8b301a0a1808080808080ff, 0x5c060a02c20031200191000c840062042180210a0f58018f204bc601009030422881004a1860180780c003c030d0108481a780a05b10329c8194cc0e281a02129003411100888210a0010163bc0095e084eb02342302c4220620303108118840400141000508010600040c),
  (0x64c5465384c70c87301a0a1808080808080ff, 0x281401406c4220620303108118840400141000508010600040c),
  (0x64c5465385258a8e301a0a1808080808080ff, 0x1e0681c02607d0207c8503bd001f4180f28c07d0503d8141daa00568c0284605a140400141000508010600040c),
  (0x64c5465385270b07301a0a1808080808080ff, 0x1c9301),
  (0x64c5465385458a8d301a0a1808080808080ff, 0x10034803e040424480702407c02c02607d0207c8502003c0fa0409c604f780814234001c09000f00210c0108503ec0090e80aaf00277801d6a00d5c404af0423d811de20054cc0284605a840400141000508010600040c),
  (0x64c5465385470a87301a0a1808080808080ff, 0xc026000501a84605a840400141000508010600040c),
  (0x64c546538585498e301a0a1808080808080ff, 0x1a9400),
  (0x64c546538585898d301a0a1808080808080ff, 0x77801),
  (0x64c5465385858a8b301a0a1808080808080ff, 0x20160100b00202a0080b40032100189000c8032057d02071c813a840830d0206206080540044241090a295817e0503a84805ec00bd4015ca80a5f8011fc00d5a0875a802578211ec08ab5017788014230200141000508010600040c),
  (0x64c5465385864b07301a0a1808080808080ff, 0x1ab401),
  (0x64c5465385868a87301a0a1808080808080ff, 0x1804c04006200501b5a803e1301f0940ab5017866014230200141000508010600040c),
  (0x64c5465385870987301a0a1808080808080ff, 0x1c810),
  (0x64c546538625870d301a0a1808080808080ff, 0x48302),
  (0x64c5465386270707301a0a1808080808080ff, 0x48302),
  (0x64c546538645470d301a0a1808080808080ff, 0x22b81e01d0344900003c022d0118704b00e81a2480001e01168080b024108600842866850774081fa001fc080f70406ba203d8141dd200554c0288605a240400141000508010600040c),
  (0x64c5465386470687301a0a1808080808080ff, 0x1804c000a036a501686607c930000141000508010600040c),
  (0x64c546538684c70d301a0a1808080808080ff, 0x78061004a2990954c84a024180120a780e0588700003c0cd030404c48c9140003c020150042180c90446530332501688303342825f8011fc00cce046ba202dc8216e090b74404bb203d81412ec108de04588605a240400141000508010600040c),
  (0x64c546538685470b301a0a1808080808080ff, 0x88510800c430c030060980078061a021094801109880444108501090900906088415000c8400621860180304c003c030d01084a4080444108500080b6685074490021206d10606013000680ddc101ec0a0d30c0288605a240400141000508010600040c),
  (0x64c546538685868b301a0a1808080808080ff, 0x77801),
  (0x64c5465386864707301a0a1808080808080ff, 0xc02602003100280dab401f8140f64407c2603e1281ec0a0e2d02792601a240400141000508010600040c),
  (0x64c5465386868687301a0a1808080808080ff, 0xc02602003100280c7e801f8140d6c405b9043c3301b1980f84a04210a1d81412f4109da04686607c930000141000508010600040c),
  (0x64c5465386870587301a0a1808080808080ff, 0x1c820),
  (0x64c54a5325864a8d301a0a1808080808080ff, 0x74300080a8200c80f14015e04bd0a01e800cf0804325403d1017501102160a321033401100e015000c832540190819a0108608840380540032100189f8400e82026a1203501800f9000788101e0800f0200780200141000508010600040c),
  (0x64c54a534586498d301a0a1808080808080ff, 0xcd00866204334021988103b0101d1083350019a0803b2001d81000141000508010600040c),
  (0x64c54a5384670a8d301a0a1808080808080ff, 0xfc200fa180636603e8281040837a101616606883404418101e0800f0200780800141000508010600040c),
  (0x64c54a5384a64a8e301a0a1808080808080ff, 0x2411012048210c1b90410f08800506287812e94053045042f027c380061c040f09005248332283e1601840e0781a0710e01f02812bc109d6047e2801f1080d0a0207840a106810830200141000508010600040c),
  (0x64c54a5384a68a8d301a0a1808080808080ff, 0x40032007014803068d9803d2001e81001b8080d8843d0010362050834084181192080c90206480400141000508010600040c),
  (0x64c54a5384a7098d301a0a1808080808080ff, 0x4214009050108500241400809802035881448414402042a00190803848006402052100188778013b4108de046106810830200141000508010600040c),
  (0x64c54a5384a70c87301a0a1808080808080ff, 0x189300),
  (0x64c54a5384c64a8d301a0a1808080808080ff, 0x42180210a00780200141000508010600040c),
  (0x64c54a5385258a8d301a0a1808080808080ff, 0x4003200c81406406fa2007d020236601c44048498106e400370201b10200141000508010600040c),
  (0x64c54a5385270a87301a0a1808080808080ff, 0x6013000280de140585981ea4c003d0401e81000141000508010600040c),
  (0x64c54a538585498d301a0a1808080808080ff, 0xb015000c83044201602a00190800c4800640100a90018802026cc8a0874500122a005822084280421803b2001d81000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24480000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x64c54a5385864a87301a0a1808080808080ff, 0x300980800c400a037a5007c2c03e1281f0a0287a4003d0401e81000141000508010600040c),
  (0x64c54a632586498d301a0a1808080808080ff, 0x1d0480001e010982812a0da844094904084a204241442206680220485102420c0910a94044400323a088021606001e004942b5090129108048a40244282420cd008421142108818424152804880064200313a0809a840800141000508010600040c),
  (0x64c54a6325864a8b301a0a1808080808080ff, 0x19c8083e204d004494044400320ce4041f102680424a012200190800c42fc008fe004af0422f81133d0007e403a0809a840800141000508010600040c),
  (0x64c54a634546498d301a0a1808080808080ff, 0x1f8400),
  (0x64c54a6384664a8e301a0a1808080808080ff, 0x77801),
  (0x64c54a6384664b0d301a0a1808080808080ff, 0x210c0108500842801208809024778012f410fa9004ed04237811f9200709011106808830200141000508010600040c),
  (0x64c54a6384668a8d301a0a1808080808080ff, 0x1003888006402041a362120b30bc40a4220a120019008106400621de00636602768211bc08c2cc0d106808830200141000508010600040c),
  (0x64c54a638467098d301a0a1808080808080ff, 0x200710800c4040a2328811106808830200141000508010600040c),
  (0x64c54a6384670a8b301a0a1808080808080ff, 0x77801),
  (0x64c54a6384670c87301a0a1808080808080ff, 0x189300),
  (0x64c54a6384c6498d301a0a1808080808080ff, 0x210c0108500842801208809025f8400c4220620303108118840400141000508010600040c),
  (0x64c54a6384c64a8b301a0a1808080808080ff, 0x77801),
  (0x64c54a638525498e301a0a1808080808080ff, 0x33428202816c0222017029801c018160032030620480c85010860040890100a8028299a1410140b6011100b814c00e00c0b001902802828064060c409042180102240202680064308610082d0064060c40900a0580c85010860040890100a802828400a4f8840400321001892d8091ec04cb5024bf0023f801dc808ae6047ca802578211ec08d95027e2801a140800141000508010600040c),
  (0x64c54a638525898d301a0a1808080808080ff, 0x7d02038890129208211037103030098006406fa200711012526010930200141000508010600040c),
  (0x64c54a6385258a8b301a0a1808080808080ff, 0x77801),
  (0x64c54a6385264b07301a0a1808080808080ff, 0x1c810),
  (0x64c54a6385268a87301a0a1808080808080ff, 0xc026000501b026092b209b5900d8d805790238b301f0940812090ed0423e811b1a04b9501616607a930000141000508010600040c),
  (0x64c54a6385270987301a0a1808080808080ff, 0xc02602003100280de540196a04fa4807c2c038b301f0940d9502516607a930000141000508010600040c),
  (0x64c54a638545498d301a0a1808080808080ff, 0x108a100c814800c480064000f000ee06da14013b017c0301b018046602f0340cb502750810ca60523302495824845080640a400624003200078164681cd0a0cb502750810ca605233024958264ac06077036d0a009d80be018046602f8140fe02002e607f840000141000508010600040c),
  (0x64c54a6385464a87301a0a1808080808080ff, 0x1e9401),
  (0x64c54a638585498b301a0a1808080808080ff, 0x401300402a0101300405a50111000c80402c0100a80404c0101694024400321001887d8013bc0095e0847b023a840800141000508010600040c),
  (0x64c54a6385864987301a0a1808080808080ff, 0x6013010018801406f4a00f85807c2503a840800141000508010600040c),
  (0x64c5621b84670a8e301a0a1808080808080ff, 0x28302),
  (0x64c5621b84a64b0e301a0a1808080808080ff, 0x1a8300),
  (0x64c5621b84a68a8e301a0a1808080808080ff, 0x1a8300),
  (0x64c5621b84a70d07301a0a1808080808080ff, 0x29302),
  (0x64c5621b84c64a8e301a0a1808080808080ff, 0x20069020284800644ad02740d01a8500d41806a050310881880c0c420462101140700a030200141000508010600040c),
  (0x64c5621b84c68a8d301a0a1808080808080ff, 0x20069020284800640ad02f40d01a8500d41806a050310881880c0c420462101140700a030200141000508010600040c),
  (0x64c5621b84c7098d301a0a1808080808080ff, 0x40890800640ad02c0e8140482815c81902240210a00101a2bc1095e04740d01a8500d41806a050310881880c0c420462101140700a030200141000508010600040c),
  (0x64c5621b84c70c87301a0a1808080808080ff, 0xa9404),
  (0x64c5621b85258a8e301a0a1808080808080ff, 0x221401109002829d90116cc08ea8c06d4603e82812bc1096e0464e81220206d2a02ca8c0d40700a030200141000508010600040c),
  (0x64c5621b85270b07301a0a1808080808080ff, 0x1a1300),
  (0x64c5621b85458a8d301a0a1808080808080ff, 0x140289000c88098c4a544008849d40a009c8804e4088114163281f6040c9d40752a01a0700b3a00cbd006ce403633012bc109760464e81220206d6202c8cc0d40700a030200141000508010600040c),
  (0x64c5621b85470a87301a0a1808080808080ff, 0x1a1300),
  (0x64c5621b8585498e301a0a1808080808080ff, 0x7806021540620600502c408a0084300100a8028286580a2807004a418310300281600a0a01e0188114010860010134b50244c414a01448006408081a00691000c810103200313b2020d9810ee800d76004bf002578212ec08e2502140700a030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22005000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x64c5621b8585898d301a0a1808080808080ff, 0x33c01280b00ce404500d00bc8104214338282569210cc8806644081140408906b410f74006bb0025f8012bc1097604540700a030200141000508010600040c),
  (0x64c5621b85858a8b301a0a1808080808080ff, 0x5f801),
  (0x64c5621b85864b07301a0a1808080808080ff, 0x1a1300),
  (0x64c5621b85868a87301a0a1808080808080ff, 0x1a1300),
  (0x64c5621b85870987301a0a1808080808080ff, 0x1c810),
  (0x64c5623384c6498d301a0a1808080808080ff, 0xa8404),
  (0x64c562338525498e301a0a1808080808080ff, 0x5f801),
  (0x64c562338525898d301a0a1808080808080ff, 0x10018804c14084280205400282c408a00221422cc0f081c0500e00c0b0062048811401086004089008098bf003e42812bc1096e0440c80d09302d024068030340811a040400141000508010600040c),
  (0x64c5623385264b07301a0a1808080808080ff, 0x1c810),
  (0x64c5623385268a87301a0a1808080808080ff, 0x281401406d024068030340811a040400141000508010600040c),
  (0x64c562338545498d301a0a1808080808080ff, 0x13d0101f0084f40407c0202c09042180210a05f801acc08d9c807b0282578212dc0889cc0cce40426602d024068030340811a040400141000508010600040c),
  (0x64c5623385464a87301a0a1808080808080ff, 0x281401406d024068030340811a040400141000508010600040c),
  (0x64c5624b85458a87301a0a1808080808080ff, 0x7408),
  (0x64c5624b86258707301a0a1808080808080ff, 0x1a9301),
  (0x64c5624b86454707301a0a1808080808080ff, 0xc026000501b1680b2530300141000508010600040c),
  (0x64c5624b86458687301a0a1808080808080ff, 0xc026000501b188092230200141000508010600040c),
  (0x64c5625385854987301a0a1808080808080ff, 0x3009800740200141000508010600040c),
  (0x64c5625386454687301a0a1808080808080ff, 0x6013000280da940583981be2000f10407881000141000508010600040c),
  (0x64c562538684c687301a0a1808080808080ff, 0x300980800c400a031fa004bd0427681100141000508010600040c),
  (0x64c5625386854587301a0a1808080808080ff, 0x601301001880140600141000508010600040c),
  (0x68c98a1a53868c96301a0a1808080808080ff, 0xd820),
  (0x68c98a1a63868c95301a0a1808080808080ff, 0xb820),
  (0x68c98a1a93868b15301a0a1808080808080ff, 0xe820),
  (0x68c98a1aa3864b15301a0a1808080808080ff, 0xd820),
  (0x68c98a1ac3464b15301a0a1808080808080ff, 0xf820),
  (0x68c98a1ac3864b13301a0a1808080808080ff, 0xf820),
  (0x68c98a1ac3868a93301a0a1808080808080ff, 0xf820),
  (0x68c98a1b13864b0e301a0a1808080808080ff, 0xb408),
  (0x68c98a1b13868a8e301a0a1808080808080ff, 0xd810),
  (0x68c98a1b13868b0d301a0a1808080808080ff, 0xe820),
  (0x68c98a1b23864a8e301a0a1808080808080ff, 0xe820),
  (0x68c98a1b23864b0d301a0a1808080808080ff, 0xd810),
  (0x68c98a1b23868a8d301a0a1808080808080ff, 0x12090090280b80800141000508010600040c),
  (0x68c98a1b43464a8e301a0a1808080808080ff, 0x10035060260081a20110280481200a0a24d42404055008e08018908182980980c0444090b001204802831000d096c08acd025c0510601444006408081900690800c8101031003123f0031d81107c1003e040c07006030200141000508010600040c),
  (0x68c98a1b43464b0d301a0a1808080808080ff, 0x2910a00a828200622003204040c08814024090090a002034100680080d4003423f003a53018ec08c94c0fc2600d240807c1003e040c07006030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x68c98a1b4386498e301a0a1808080808080ff, 0x801a830130040d100481200a0a049419201502060a6026030111013028068240600d062180110300481200a0c400341c0510601444006408081900690800c8101031003123f0031d81107c1003e040c07006030200141000508010600040c),
  (0x68c98a1b43864b0b301a0a1808080808080ff, 0x161300),
  (0x68c98a1b4386898d301a0a1808080808080ff, 0x88280440c02206009048048148fc00c76047c26000fc0007c1003e040c07006030200141000508010600040c),
  (0x68c98a1b43868a8b301a0a1808080808080ff, 0x161300),
  (0x68c98a1b43868c87301a0a1808080808080ff, 0xe1300),
  (0x68c98a1b83258a8e301a0a1808080808080ff, 0x110a0088480442400a0c005051ce802a740972a0283e080c07006030200141000508010600040c),
  (0x68c98a1b83458a8d301a0a1808080808080ff, 0x200d208018820284400643815001e804c04c0620700080a802034800c8702a003d0098098003812084300421415e803a330153a04a8cc0fc26000fc0007c1003d020c07006030200141000508010600040c),
  (0x68c98a1b8385498e301a0a1808080808080ff, 0x210c008828020150050501105008818084300080995a812e0288300a22003204040c8034840064080818801880fc0007c1003d020c07006030200141000508010600040c),
  (0x68c98a1b8385898d301a0a1808080808080ff, 0x84280220a008851000d00080d2b5025c0510601444006408081900690800c810103100313c26000fc0007c1003d020c07006030200141000508010600040c),
  (0x68c98a1b83858a8b301a0a1808080808080ff, 0x161300),
  (0x68c98a1b83864b07301a0a1808080808080ff, 0xe1300),
  (0x68c98a1b83868a87301a0a1808080808080ff, 0xe1300),
  (0x68c98a3293464b15301a0a1808080808080ff, 0xf820),
  (0x68c98a3293868a93301a0a1808080808080ff, 0xf820),
  (0x68c98a32a3864a93301a0a1808080808080ff, 0xe820),
  (0x68c98a3313464a8e301a0a1808080808080ff, 0x9a4610600b658c032528002426b080a022053c0120d254080470400e40290c014112080b001204a001a1008e001213200320801881016002409400340110480141800a0a740d062860492302f0a007842001f0400f81070240380301c0810e040400141000508010600040c),
  (0x68c98a3313464b0d301a0a1808080808080ff, 0x24e2240282c400c44006402205004850800c80080d7c0a07a03820481249434816060cc04ef02a0692a0400e41841c02161280470005059c484025313a446003005811029813100a43004058009025000d08fc00f44c07a06831d811ca980450c081f0400f81070240380301c0810e040400141000508010600040c),
  (0x68c98a331386898d301a0a1808080808080ff, 0x4414012052001a00101a8fc00f44c07a06831d8112918103f0001f0400f81070240380301c0810e040400141000508010600040c),
  (0x68c98a3313868c87301a0a1808080808080ff, 0x28140140670240380301c0810e040400141000508010600040c),
  (0x68c98a3323464a8d301a0a1808080808080ff, 0x282d000d00803202205004055000d00080d75050546816800c80c43003005a001a0088140101540034002034a340b400641003123118018850800680621801e804800c803805381201c0180e04087020201e0800f0200780200141000508010600040c),
  (0x68c98a332386498d301a0a1808080808080ff, 0xd810),
  (0x68c98a3323864a8b301a0a1808080808080ff, 0xe820),
  (0x68c98a338325498e301a0a1808080808080ff, 0x42180210a00f80207a017842004cc040f82070240380301c0810e040400141000508010600040c),
  (0x68c98a338325898d301a0a1808080808080ff, 0x1086008428400340110240f82070240380301c0810e040400141000508010600040c),
  (0x68c98a338345498d301a0a1808080808080ff, 0x210c0108500ac81000f002ea05580c01330103f0001f0400f40270240380301c0810e040400141000508010600040c),
  (0x68c98a3383464a87301a0a1808080808080ff, 0x28140140670240380301c0810e040400141000508010600040c),
  (0x68c98a4aa3858a93301a0a1808080808080ff, 0xf820),
  (0x68c98a4b13458a8e301a0a1808080808080ff, 0xd404),
  (0x68c98a4b13868b07301a0a1808080808080ff, 0xe820),
  (0x68c98a4b23258a8e301a0a1808080808080ff, 0x110a0088480442400a0c005051ae802974096a20203e082407012030200141000508010600040c),
  (0x68c98a4b23458a8d301a0a1808080808080ff, 0x1a1300),
  (0x68c98a4b2385498e301a0a1808080808080ff, 0x90a2200322402a0c04c060242080848110300141829142200d2040424014148006820032080188ad4091fc00a7d0053a8120fc0007c1003d022407012030200141000508010600040c),
  (0x68c98a4b2385898d301a0a1808080808080ff, 0x1a1300),
  (0x68c98a4b23858a8b301a0a1808080808080ff, 0x161300),
  (0x68c98a4b23864b07301a0a1808080808080ff, 0xc04c020062005019b68029b409f0980349012407012030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x68c98a4b23868a87301a0a1808080808080ff, 0x30130080188014064fa00b8cc0536812a3303f098003d022407012030200141000508010600040c),
  (0x68c98a4b82c5498e301a0a1808080808080ff, 0x141800a0a0390801c8100e40400141000508010600040c),
  (0x68c98a4b83458a87301a0a1808080808080ff, 0x7408),
  (0x68c98a52c3258a93301a0a1808080808080ff, 0xf820),
  (0x68c98a5313258a8e301a0a1808080808080ff, 0x4428022120110900283001414e81a0c60c0924605e1400f08403850101f041600c000141000508010600040c),
  (0x68c98a5313458a8d301a0a1808080808080ff, 0x1881c00640a00a0b400340202c008814022140080aa001a00101a53a04a0032002034288900320300e028110480442407a0258021100190400c4e8980f40d07266009230207e0003e0801e811600c000141000508010600040c),
  (0x68c98a531385498e301a0a1808080808080ff, 0x401c404841880188800c84ea04d80e002ca05d80c135a0283d0080c80c403840a0852003208018812106ec0a0f60304d680a0f40203203301303a06829430229181785003c2100e140407e0003e0801e811600c000141000508010600040c),
  (0x68c98a531385898d301a0a1808080808080ff, 0x40129000d00080d6740253a8123f80157a00f44c07a068360084200622003215a8125230207e0003e0801e811600c000141000508010600040c),
  (0x68c98a5313858a8b301a0a1808080808080ff, 0x42424212060620c0320900c815000d00080b100310202c00202a40064584a001f800088280221403e0801e811600c000141000508010600040c),
  (0x68c98a5313864b07301a0a1808080808080ff, 0x30130002814800c855a04b8d01628605600c000141000508010600040c),
  (0x68c98a5313868a87301a0a1808080808080ff, 0xc04c02006200501ba2603d034169980248c081e811600c000141000508010600040c),
  (0x68c98a5323258a8d301a0a1808080808080ff, 0x1416080320110a004055000d00080d29d02500190200948006800406ac0108800c82006220032016014d4404b006002e080170200b80200141000508010600040c),
  (0x68c98a532385498d301a0a1808080808080ff, 0x100710003c0090a203402900190200948006800406ac01080d00a400641003101f8000f408b00600360801b0200d80800141000508010600040c),
  (0x68c98a5323864a87301a0a1808080808080ff, 0xe820),
  (0x68c98a534325498e301a0a1808080808080ff, 0x293224112a0125060a0852403814a81663407179010721801e804064220320501901980980014145280db411805440c0f0120600d0591801e80560090032110190280c80cc04c000a0c400341c2810800c80a0b00505200c848014180803400809ac0108800c820062400d40007802a22280068402383c28000f802f08403850101f041600c000141000508010600040c),
  (0x68c98a534325898d301a0a1808080808080ff, 0x180980014166a0600501900c80c0141601013500152001a0044288006800406900190200948006800406ac0108800c820062400340110243f80115981b510201f041600c000141000508010600040c),
  (0x68c98a5343258a8b301a0a1808080808080ff, 0x2121280068011092001a0010161090320032100690003c01090320032080188d4408b0980584a001f041600c000141000508010600040c),
  (0x68c98a534345498d301a0a1808080808080ff, 0x1008e002c05400340110280402a8006800406900190200948006800406ac0108800c820062760504282149d4090b981f6030302604c04c007a0103f0001f041600c000141000508010600040c),
  (0x68c98a5343464a87301a0a1808080808080ff, 0x602601003100280d600c000141000508010600040c),
  (0x68c98a534385498b301a0a1808080808080ff, 0x18850800680621802f204003c00b2816603001e804064220c43003d0098098161300b094003f0001f041600c000141000508010600040c),
  (0x68c98a5343864987301a0a1808080808080ff, 0xc04c0200620050184e607600c000141000508010600040c),
  (0x68c98a5382c5498d301a0a1808080808080ff, 0x2c05200320d510ac044802c05200320801880e4026026008a88b02680c04c002c0903808a001a010850084300fe0041f8000f820b00600390801c8100e40400141000508010600040c),
  (0x68c98a5383258a87301a0a1808080808080ff, 0x7408),
  (0x68c98a5383854987301a0a1808080808080ff, 0x1809800740200141000508010600040c),
  (0x68c98a8b1345870d301a0a1808080808080ff, 0xe404),
  (0x68c98a8b13868707301a0a1808080808080ff, 0xe810),
  (0x68c98a8b2325870d301a0a1808080808080ff, 0x4428022120110900483002414f8180f84c07c0703f0141d49804a0c09a88080f81000141000508010600040c),
  (0x68c98a8b2345470d301a0a1808080808080ff, 0xf9080f48507c450227303c0988400d4200624202a0800684ae04784181f0301f0980f80e07e0283a53005218103f0001f0200f40800141000508010600040c),
  (0x68c98a8b2384c70d301a0a1808080808080ff, 0x1000d04006400406bc2603e0381f80a09d0c00c86040fc000440c0090601f0200f40800141000508010600040c),
  (0x68c98a8b2385470b301a0a1808080808080ff, 0x800c80201540238180e81003121015005158041521000d0602602f1087c2603e0381f80a08290a07b042088180120c46e0453c813713005218103f0001f0200f40800141000508010600040c),
  (0x68c98a8b2385868b301a0a1808080808080ff, 0x30130006824202a0800687c050411050044281ec10cae04646607713006a20203f0001f0200f40800141000508010600040c),
  (0x68c98a8b23864707301a0a1808080808080ff, 0x30130002814048229e410822060048311e8114da04b4d015e26012430200141000508010600040c),
  (0x68c98a8b23868687301a0a1808080808080ff, 0x602601003100280d3e8015e8108f608746602e3301c1188400d4200625e038110150400343e02833c82197408a8cc0de26000f40800141000508010600040c),
  (0x68c98a8b82c4c70d301a0a1808080808080ff, 0x24180120a0210907b043b13003218103f0001e8100f40400141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26865000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x68c98a8b83258707301a0a1808080808080ff, 0x210c010850044114e2082710212830200141000508010600040c),
  (0x68c98a8b83454707301a0a1808080808080ff, 0x3013008018801406f8180f84c07c0703f014172980290c081e8100f40400141000508010600040c),
  (0x68c98a8b83458687301a0a1808080808080ff, 0xc04c000a03100310210a1f0141044120110907d0433a81151981ec8c001e8100f40400141000508010600040c),
  (0x68c98a932325470d301a0a1808080808080ff, 0x3841800340a4006470830006814800c8200624ea0147d00a07c08e106000d0180f8100b81438012200320020340442603e040f20947884a700240120c009051001900d00a9f400bd90047d043f2400782020360801b0200d80200141000508010600040c),
  (0x68c98a932385468b301a0a1808080808080ff, 0x6824800c8020154f600579042bc4215ea008f6085e08080fc0007a0403a0801d0200e80800141000508010600040c),
  (0x68c98a9323864687301a0a1808080808080ff, 0xe810),
  (0x68c98a934324c70d301a0a1808080808080ff, 0x1e090014560c0988604a4302680f04406026002204a001a11f8011fc00bd90047d042024148dc089d9017e48000f81000141000508010600040c),
  (0x68c98a934325868b301a0a1808080808080ff, 0xf4400),
  (0x68c98a934345468b301a0a1808080808080ff, 0x200720003c00a0b000d04a001a0288a007a0109182a826800340a01a0320032004035000d00a0a405042a827000340a01a0320032080189680c007a013013001f8000f81000141000508010600040c),
  (0x68c98a9343464687301a0a1808080808080ff, 0xc04c02006200501a7d002f94019e4108220523d0227940500141000508010600040c),
  (0x68c98a9382a4c70d301a0a1808080808080ff, 0x1c20c007a01301303841800f40260260026048210c0108501fc008fa0841f8000f40800141000508010600040c),
  (0x68c98a9382c5468b301a0a1808080808080ff, 0x3412400640100a87f002084281ec10ba10101f8000f40800141000508010600040c),
  (0x68c98a9383254707301a0a1808080808080ff, 0x180980400c400a034fa005ce8023e8210120c4ea0454e812e340500141000508010600040c),
  (0x68c98a9383258687301a0a1808080808080ff, 0x602601003100280ce440400141000508010600040c),
  (0x68c98a9383454687301a0a1808080808080ff, 0x602601003100280c87303bc4004e2082710200f40800141000508010600040c),
  (0x68c98a938384c687301a0a1808080808080ff, 0x602601003100280c0f40800141000508010600040c),
  (0x68c98a9383854587301a0a1808080808080ff, 0x30130080188014069f400af20855e8023e8210440c4ea0455a8120f40800141000508010600040c),
  (0x68c98ac382a4c707301a0a1808080808080ff, 0x130810),
  (0x68c98ac382c4c687301a0a1808080808080ff, 0xd404),
  (0x70d1931192c4c70d301a0a1808080808080ff, 0x1f800),
  (0x70d19311a2a4c70d301a0a1808080808080ff, 0x1f400),
  (0x70d19311a3254707301a0a1808080808080ff, 0x604c01006200501bc0583e01c10fc0007d0003d040108140120a07a0402e8101740400141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst, b5.map Prod.fst, b6.map Prod.fst, b7.map Prod.fst, b8.map Prod.fst, b9.map Prod.fst, b10.map Prod.fst, b11.map Prod.fst, b12.map Prod.fst, b13.map Prod.fst, b14.map Prod.fst]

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
    if !(!(pA.elem 97) && (decide (pA.length ≠ 2) || (pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112))) then true
    else
      (chooseList poolD kD).all fun pD =>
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
    if !(!(pA.elem 97) && (decide (pA.length ≠ 2) || (pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112))) then true
    else
      (chooseList poolD kD).all fun pD =>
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
private theorem checkK_2_0 : checkKMod 2 8 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_1 : checkKMod 2 8 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_2 : checkKMod 2 8 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_3 : checkKMod 2 8 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_4 : checkKMod 2 8 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_5 : checkKMod 2 8 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_6 : checkKMod 2 8 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_2_7 : checkKMod 2 8 7 = true := by decide +kernel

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
    · refine all_of_mod _ _ 8 (by omega) fun r hr => ?_
      have hk : checkKMod 2 8 r = true := by
        interval_cases r
        · exact checkK_2_0
        · exact checkK_2_1
        · exact checkK_2_2
        · exact checkK_2_3
        · exact checkK_2_4
        · exact checkK_2_5
        · exact checkK_2_6
        · exact checkK_2_7
      unfold checkKMod at hk
      dsimp only at hk
      have h1 := List.all_eq_true.mp hk pA hpA
      simp only [hfA] at h1
      have h2 := List.all_eq_true.mp h1 pD hpD
      simp only [hle] at h2
      exact h2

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
set_option maxHeartbeats 180000000 in
private theorem checkK_4 : checkK 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && (decide (pA.length ≠ 2) || (pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112))) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (_hfD : (true) = true)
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
    (hfilt : (!((filterPool poolA A).elem 97) && (decide ((filterPool poolA A).length ≠ 2) || ((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112))) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex hcond hA0
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h100 : ofMask 100 = ({2,5,6} : Finset (Fin 7)) := by decide +kernel
  have h104 : ofMask 104 = ({3,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have h0out : ({0,5,6} : Finset (Fin 7)) ∉ A := by
    intro h0in
    have hbad := hsubP {0,5,6} (by simp [h0in])
    have htwo : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ ({0,5,6} : Finset (Fin 7)))).card = 2 := by decide +kernel
    omega
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => h0out (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hA_pool : A ⊆ (poolA.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7))) = (poolA.map ofMask).toFinset := by decide +kernel
    rwa [← hEq]
  have hlenA : (filterPool poolA A).length = A.card := filterPool_length (by decide +kernel) (by decide +kernel) hA_pool
  have hAle4 : A.card ≤ 4 := by
    have hsub4 : A ⊆ (({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7))).erase {0,5,6} :=
      subset_erase.mpr ⟨hA, h0out⟩
    have hc4 : ((({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7))).erase {0,5,6}).card = 4 := by decide +kernel
    exact (card_le_card hsub4).trans (le_of_eq hc4)
  rcases hcond with h0 | ⟨h2, hp⟩ | h3
  · exact (hA0 h0).elim
  · have hfp : (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112)) = true := by
      rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [(elem_filterPool_A 98 (by decide)).mpr (h98.symm ▸ ha), (elem_filterPool_A 100 (by decide)).mpr (h100.symm ▸ hb)]; rfl
      · rw [(elem_filterPool_A 104 (by decide)).mpr (h104.symm ▸ ha), (elem_filterPool_A 112 (by decide)).mpr (h112.symm ▸ hb)]; simp
    have hfilt : (!((filterPool poolA A).elem 97) && (decide ((filterPool poolA A).length ≠ 2) || ((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112))) = true := by
      rw [hf0, Bool.or_assoc, hfp]; simp
    exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [h2]; exact checkK_2) hfilt rfl
  · have hne2 : A.card ≠ 2 := by omega
    have hfilt : (!((filterPool poolA A).elem 97) && (decide ((filterPool poolA A).length ≠ 2) || ((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112))) = true := by
      rw [hf0, hlenA]; simp [hne2]
    have hck : checkK A.card = true := by
      interval_cases h : A.card
      · exact checkK_3
      · exact checkK_4
    exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex hck hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 :=
  R38Unit21Proof.solve_all
