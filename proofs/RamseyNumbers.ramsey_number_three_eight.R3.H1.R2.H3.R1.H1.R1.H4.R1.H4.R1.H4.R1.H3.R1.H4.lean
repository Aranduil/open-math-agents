import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.lean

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
  (0x68c51a1b25870c95301a0a1808080808080ff, 0x7820),
  (0x68c51a1b45470c95301a0a1808080808080ff, 0x7820),
  (0x68c51a1b45868c95301a0a1808080808080ff, 0x120900902818848ce420400340050251f8016ea00c7a044ba813dc4000dc8006e08140700a030200141000508010600040c),
  (0x68c51a1b45870c93301a0a1808080808080ff, 0x762100c080c40488101030401a00c034038240402c0401a00204ce54055016008081900189989410e42040034005024a038050181072080390201c80800141000508010600040c),
  (0x68c51a1b46470c8d301a0a1808080808080ff, 0x7810),
  (0x68c51a1b84c70c95301a0a1808080808080ff, 0x7820),
  (0x68c51a1b85864b15301a0a1808080808080ff, 0x42180210a1000d00240918d020c68081d9000ec1007604140700a030200141000508010600040c),
  (0x68c51a1b85870a93301a0a1808080808080ff, 0x1c810),
  (0x68c51a1b86470a8d301a0a1808080808080ff, 0x1a89040988566201180190a02c0e602258ca05d880be1280039440ad40c46e07dc04005283730301c0a0860288302031012204040d988040c41204c428c05100a50a09c81662103310400a50a600643b101788583e128015a8188dc0fb8081cc0c03020340034002034188140988502942827205dc0400528373030331080e050460064180a20c080c4048820242280b004040c800c4ce0a0b00320c080c07802202440808180e014a03805018101e0800f0200780800141000508010600040c),
  (0x68c51a1b86864a8e301a0a1808080808080ff, 0x1e820),
  (0x68c51a1b86864b0d301a0a1808080808080ff, 0x1086008428400340090251f80192981b29021948081d9000ec1007604140700a030200141000508010600040c),
  (0x68c51a1b86868a8d301a0a1808080808080ff, 0xc00c83020300e02880910800c4050b0028520070240806801c0510122100188108600842806e02140609a0310d0148339014ce8081b8085018200e06009048048148fc009bd0063b0224f4090dc8006e08140700a030200141000508010600040c),
  (0x68c51a1b8687098d301a0a1808080808080ff, 0x1c820),
  (0x68c51a1b86870a8b301a0a1808080808080ff, 0x1c820),
  (0x68c51a1b86870c87301a0a1808080808080ff, 0x1c820),
  (0x68c51a2b25470c95301a0a1808080808080ff, 0x7820),
  (0x68c51a2b25868c95301a0a1808080808080ff, 0x290c006016080324523000c02c404880402c026522352821f90005c84200c18170900301a0300b052180100b0800c42024208082840511908c00140902e12007030038280300b052180200c8028128006847e005ba8031e811ee200012091b88081f82000141000508010600040c),
  (0x68c51a2b25870c93301a0a1808080808080ff, 0x10018880306502851178120538027602940a428142980890803063014220031180190003c0af400f6050546606ac40bec420572103901806040a8006801806ab9081c80c03020500e09009030048285028504e4818089011160024144b804a011c001026af4008b502eab00a55c05ae4024ba04370282d54055198189cc0e5029080306ec420572103d0281c80c070160180a10c0814800c420242101220090500481810105400340050251e81100141000508010600040c),
  (0x68c51a2b45468c95301a0a1808080808080ff, 0x462526011c00c860080340321400c02d18949804700321800c02c1006880068662504222911a9410748804e480272104048820242181028c040ddc80078a0400e0600705006016c64206320410060d708c108885200c1bb10815c840c400a562121c05806028430205200310809082020a1014440034005024048148f408f71001b8809880c000141000508010600040c),
  (0x68c51a2b45470c93301a0a1808080808080ff, 0xc41a00401a005540374218047072012180190803060402a17e004bb803d814151981f62102b90806040af8044f42300c08144048820242080828290c00601a008132003108090802aa001c1208082809030048288006800a04ae88131f8016ea008de084fa8031e8113aa04b650143f041880c000141000508010600040c),
  (0x68c51a2b45868c93301a0a1808080808080ff, 0x7820),
  (0x68c51a2b46468c8d301a0a1808080808080ff, 0x1024c100686c210361021c0a100742211d4008e84180190404881014418102880c0ddc800f094063210242701888c0401834ce402001a00601609c84200c1bb10815c8406c22018081a3f0021cc200141147a0840902917811ee2004ccc01b08092130200141000508010600040c),
  (0x68c51a2b46470c8b301a0a1808080808080ff, 0x8156000aa400e824d84400a430400341b01806040a0403200405a001a0d80c030205101220809082020a8a4600180a8070282020a02414012063e05031f801d198080a08a3d0430f81191981f84c03c2500d840400141000508010600040c),
  (0x68c51a2b84c68c95301a0a1808080808080ff, 0xc8404),
  (0x68c51a2b84c70c93301a0a1808080808080ff, 0xc8404),
  (0x68c51a2b85464b15301a0a1808080808080ff, 0x63408)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22275000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x68c51a2b85470a93301a0a1808080808080ff, 0x6028440062325415c6601e85008844808f40ccf801c8408e4202620d01c0581100e00e60801f0800f804003c031940400341c6880a3302cc40809a8080b80c188140240c0060580d0240682233224f2110180890e02c000c0b450262201c0222a0008130501a00f805108900c40a0120600302d000d031940300320c0508034066022200409980888222220341100d08a001a0108500843007902a2112018814800680180680302c10860024140080a83c815108900c40a00605a001a006812034050421800204de128166a0289cc0c5c8164e4490fc1072110180890e02c031940180a100680c800c4202421012203c815108900c40a4003400c03401816084300120a0040541e40a884480620500302d000d00340901a028210c001026f0940b350144e6062e40b2722487e08390880c04487016018ca00c05080340640062101210404142028831b0018d020c6405880c000141000508010600040c),
  (0x68c51a2b85864b13301a0a1808080808080ff, 0x8430042142001a00481275a00ba9024c68106340400141000508010600040c),
  (0x68c51a2b85868a93301a0a1808080808080ff, 0x66a0298ca000680c404881014404218009028048240240a0421800204c800c4e406018d800c68106320200141000508010600040c),
  (0x68c51a2b86464a8e301a0a1808080808080ff, 0x42180210a1000d00240947e0063b0221f82000141000508010600040c),
  (0x68c51a2b86464b0d301a0a1808080808080ff, 0xca404),
  (0x68c51a2b86468a8d301a0a1808080808080ff, 0x1c820),
  (0x68c51a2b8647098d301a0a1808080808080ff, 0x80068530320142448030601013004069466069e821cc4102003100502c8a206a6064200c1802034a3303e60606603010018802816301422003100078021212b2064a8cc0d0060c0101a8006866204005529000d00080d5911258550ac044801e03484523c4502a330340183790305c058060284400623003231819080306050834845210018843a06301031018188740d640c901e0348452140e04602844006210e8198088803c06001e02003114540e201c851981a00c198019165409b284498102a001a0058124006200a05aca1120141640062008098020340581280068042140210c0800c40140b2003100502c10860084285942240f82007412109092003100502c10860800685950262f022048280240c00aa5009051000d00080d595027c4502e02c03014218102900188404842024400aa5009051000d00080d595027c4502e02c030142181029001884048410105080a20ce8112130200141000508010600040c),
  (0x68c51a2b86470a8b301a0a1808080808080ff, 0x1d0180202cc044433a0101f0080d02406822f0908604c43300c1100e088d0a664c0031048140688fc009bd0063b02210860cc8a0784c008091020288f09400120a0ce8101f82000141000508010600040c),
  (0x68c51a2b86470c87301a0a1808080808080ff, 0x61408),
  (0x68c51a2b8686498e301a0a1808080808080ff, 0xeb401),
  (0x68c51a2b86864b0b301a0a1808080808080ff, 0x108600842840034009025e828175a00e94c05c680b25303f0980784a0194810ca40400141000508010600040c),
  (0x68c51a2b8686898d301a0a1808080808080ff, 0x388c0014160a02a6503000e80d6908920244080a210018841216203033011100282d6908920244080a210018810860084285a50263f0029e82167a009bd004090291d81135a04b390143f0412130200141000508010600040c),
  (0x68c51a2b86868a8b301a0a1808080808080ff, 0x1108900a03201604a001a1000d00080b200312211201406402c0940034100188048240240a20031009048010163020573030035045940c0ca02801604a001a010850084307a0304d6812e02c0301421810290018840484202447a0304d6812e02c030142181029001884048410105080a23c2601e128000141000508010600040c),
  (0x68c51a2b86868c87301a0a1808080808080ff, 0x61408),
  (0x68c51a2b8687098b301a0a1808080808080ff, 0x1c820),
  (0x68c5263324c70c95301a0a1808080808080ff, 0x7820),
  (0x68c5263325864b15301a0a1808080808080ff, 0xb2404),
  (0x68c5263325870a93301a0a1808080808080ff, 0x1a80c05420c30045826a800811a088b04023800302cc330348070500b00100b01006440062004099508302060a50064020468222480805808032008aa10060c60416d40600204698022c13540088b04023800302d402c080470006058100b0800c461981a4038004055008e000c0b4023800302c1006437204d7204586606900e0024140080a809030800c401a0300d02826a05008e000c0b0120a0040540811ac004a2403800204c9a541d42026a0212dc0121354037204bc421610690e1285a01604023800302d000d0024140080a8100b1e128109a8100d0280680c800c410242081222001a0402121fa008f9026807014030200141000508010600040c),
  (0x68c5263344c68c95301a0a1808080808080ff, 0xa8404),
  (0x68c5263344c70c93301a0a1808080808080ff, 0xa8404),
  (0x68c5263345464b15301a0a1808080808080ff, 0x5124402b2413e80132981c7a10734283ba400dd02066a10245190e84060d42404d4202489003406088a432041900189108c801a0564a300350901350809224044520222140340a4006208121040911000d0024092c902164809c8300e40a0620302807014030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26685000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x68c5263345470a93301a0a1808080808080ff, 0x1aa0d36089e4082320418242c001026011540711205a80e6720211b014c832790208c8106090a420031330a82995412bc10dc822710088800c474a02848520110c8b00e00428d0120600204c360a9a64888de0846e843c811011950500c4026a40b950101a0304d40824290034064006208121040910bd4011fa008dd0257280bc8300e40a0620302807014030200141000508010600040c),
  (0x68c5263345864b13301a0a1808080808080ff, 0x89c608c6a271428b0e815d42024ca2218a6040741459940512c0140a0c44a8022510112840358102060a4018306212325181188c05906000d01840910100688047000409b31282188484006240034009024bb401592042c9012807014030200141000508010600040c),
  (0x68c5263345868a93301a0a1808080808080ff, 0x10068863a0211b01100a408042440aa003e1000d0280f805402c05022220031338180678800d484670504c660623602de02000d02900188188480c40c0120900204c0481401a0304d40824290034064006208121040910e5405fe000add0047e8023e4095aa02ef1002807014030200141000508010600040c),
  (0x68c5263346464a8e301a0a1808080808080ff, 0x1846080068100a40100c9000d02014800506002828014182244807d40372101888c05c06004852024214800c410242081222001a0048128fc00aed00476813b94000fc102e1012807014030200141000508010600040c),
  (0x68c5263346464b0d301a0a1808080808080ff, 0xaa404),
  (0x68c5263346468a8d301a0a1808080808080ff, 0x28b2221e92009c844564443d2401390801c0c0120900902813908024120484a03d24013920b2c08cf20823d042048240240a04e4228b223bc0209e4100f908434a40081260080d008aa00e825000d00409300406a001a003818024120401a1708801a54023a81d00b008e60617502ce0a0ab141466a12081260080d008aa00e825000d00409300406a001a003818024120401a1708801a5400c22411d40e80580473030ba8167050558a0a1a5088006810084b781001a508090a40484290018820484102442f90047e80237409de2002e1012807014030200141000508010600040c),
  (0x68c526334647098d301a0a1808080808080ff, 0x8895408181881540674023390105d4080e80c04c148a0540120a26251201416401832203800404cb80c0050830401a00203410068010132003123d0420101a010134502a00780c0481803e0801f00a29140100680080d0401a00404c800c49e05006940a3d043459109e4100f908434a4002026080340120a2001a00101af1140a0031040908204881024408121174a01000d00080d51e0475480b35409800681008497c8023f4011ba04ae1012807014030200141000508010600040c),
  (0x68c5263346470a8b301a0a1808080808080ff, 0x1c1300),
  (0x68c5263346470c87301a0a1808080808080ff, 0x8122040908800c400a032f5004050451e8211ea04ae1012807014030200141000508010600040c),
  (0x68c5263384c64b15301a0a1808080808080ff, 0xa8404),
  (0x68c5263384c70a93301a0a1808080808080ff, 0xa8404),
  (0x68c5263385858a93301a0a1808080808080ff, 0x1720caa10510060c022a80e20a06a04a201c001026f0940b8ca06b9022232a0039502b501446c0440aa03020b0b912436a051089040970760446a122027600139100130500302c0202a00c0b02016100189842c90260a06a04a201c0800c400c0b013050100b19c048c4224784a04af042ae40952e028bb024578066330331e0118e80846c05bc0400d0b00204680302c08058010b42003104c5101cc040e224440380866475091013910200d1100188080580260a0bf004af042ae40952e028bb024c660663c0231d0108d80b501800811a00c0b07205210691e12816a842ad4215c250b9c0c00d0a420031040908204888006810084846445a8440c4228442280a704643323a848810288880425000d00842804218338282204881024201d00bb028340380a018101d0800e8100740400141000508010600040c),
  (0x68c5263386458a8d301a0a1808080808080ff, 0xac404),
  (0x68c5263386470a87301a0a1808080808080ff, 0x8122040908800c400a030bd026807014030200141000508010600040c),
  (0x68c526338685498e301a0a1808080808080ff, 0xaf007100e0a0160019088210c1000d020148200d1100189000d0201090421800404c0141800a0a0190181ca040c14803203200310409082048871a0297e0055e8022f40955a0287e082807014030200141000508010600040c),
  (0x68c526338685898d301a0a1808080808080ff, 0x8c0e00101304d41b38180ac0c0032030201a3380c00202696c04c760265a8131f801ce0a08311200c80c800c44607000809826a0d9c0c05606001901840910204844f410abd0045e8121f820562042b1012807014030200141000508010600040c),
  (0x68c5263386858a8b301a0a1808080808080ff, 0x1c1300),
  (0x68c5263386864b07301a0a1808080808080ff, 0x154810),
  (0x68c5263386868a87301a0a1808080808080ff, 0x20488102422003100280caf40117a04ab5016807014030200141000508010600040c),
  (0x68c5263386870987301a0a1808080808080ff, 0x1c820),
  (0x68c52a1b44c70c95301a0a1808080808080ff, 0x7820),
  (0x68c52a1b45864b15301a0a1808080808080ff, 0x1e0280),
  (0x68c52a1b45870a93301a0a1808080808080ff, 0x1e0280),
  (0x68c52a1b46470a8d301a0a1808080808080ff, 0x1e0280),
  (0x68c52a1b86858a8d301a0a1808080808080ff, 0x1e0280),
  (0x68c52a1b86870a87301a0a1808080808080ff, 0x1c820),
  (0x68c52a2b24c70c95301a0a1808080808080ff, 0x7820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26100000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x68c52a2b25864b15301a0a1808080808080ff, 0x40a8100b04021610144240293108a1508a080068080a2040414099480160a00c0983588060416f60088160a330293191490402c4a0523109800340ae010342032040390003c0101447002110060cd08243020b0842a022a0d4849080470240c938060908098e0048200c18007804021610144100252001a1908c008032400340090255e8012fc00db2045f48035c811012123690103f041c00c000141000508010600040c),
  (0x68c52a2b25870a93301a0a1808080808080ff, 0xe400c244892011c0003c02010b0201600204c1006420d1210085800780111062004a10085800780111062004a040192001a0900e009570818068190c00811a40062000f00100b0c841868b02e84c0d46605908c048982244c0b80605c021248070700242011c00202a4006210681b90030912248047010681800780402160402c004098200c841a240240c0120a0040540102603e1000d0288350841a062004a01206380108800c410105080a22b9021c00c000141000508010600040c),
  (0x68c52a2b44c68c95301a0a1808080808080ff, 0x3782039c141e24407120410060c2388801c0c01805b89101c0304401836c0e0666601c8404c002a44232062604108582010b012050c0c25000d010303000f015080c884840ca847002102229080306c246040238009048100682245011224338282ec405001e0081819001886940744242065423801081114808885000f0040c0c800c410105080a2100688800c4001e008082810888084488006800a04b70283c00c000141000508010600040c),
  (0x68c52a2b44c70c93301a0a1808080808080ff, 0x800681008580554041a0602414200d1000780672028047005218005024010265ea009f50067c0133c409dc880f88a048640c2028840062021113702823d40974a0298cc0d72a01c00c000141000508010600040c),
  (0x68c52a2b45464b15301a0a1808080808080ff, 0x38d0140b03004aa0329030201508042c2521280068700e004039011148001e0442320623106041a100e4081818248901116001a050401a022245c03800402a000f01c680a058180255001e092011c010068100e4044520100a8003c00408b01e0900a0341a8480922406a1200f04805416804700491200a0340340601813194c0f10680111600408b0401a100688003c0800686e1406011c1b814136209b2b012d9022ea405b600987e080350901110a08034048191241c01a86001a03494c0a011c021222490700481900a0340340a10911094849241c01206401a050848884a42405818088b0044520200d100390001e0200d12001a040216cc4a0a00c1a6289221222c41a0120c1b10890804c801a056631026a60125302e0450200c1822290030260922440034062190111220422c400340222c0111483020d1022900a034078240255006a120350c0124489420d06a18024890034060181318106822245108c8c41a05210602b24080306088a40c4320222441114801813049120108b1008e001a0300c09a6a600313020d20c6e0504350c00340a0d424069063606826041609224620d00007804021680068194c0f70282ea4050fc1011289081149484180255006a120350c1008e00922400d028424441006840062402380100a810068008150090a004848402160842c04448a001a010858800680160608844c6530309a840848882229011122012120401a062605108c81014408082a001a004812e006062030390021c800400141000508010600040c),
  (0x68c52a2b45470a93301a0a1808080808080ff, 0x2003110060d9894126a03cd8220ce8042360201a033270159340880306cc4a0a00c182429067202001e01370149a80e800c420d120080a8290c01210a4006210681883428048280240c0401a0025481006800813784a0770282e1285400620808284051037409e006062030390021c800400141000508010600040c),
  (0x68c52a2b45864b13301a0a1808080808080ff, 0x80344001e00401a00902480344001e00201606f042c84141f0148dc0a40485080344001e0062120095412830280470062180090240102679a00aed007c85023e40922903080a2100189b81415d204b8d014ca607c00c000141000508010600040c),
  (0x68c52a2b45868a93301a0a1808080808080ff, 0x1c4480c424000f03382823e4090e6041148183109080344401a202016370603b1301f8140a00c1b60702b3300191810620608042c44890080340190680680c954250e60411481b80120448900c40c40034009048010260240a0401a0242c01006800813000f00388919c14172a02b85814c260e80306090a408c8190018880384090a408c81b80108800c410105080a2370283c00c000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26685000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x68c52a2b46464a8e301a0a1808080808080ff, 0x33038219c04024a819980b80700a0702100e404852000780803061030310085840511008e001213088a80ce40467012090a4200c190060c12148012130610a0405102020ab2c08d9404f70282c940730a030807210060c206062010b080a2082908800c4c44604003423b0821ec204c2500671002d2401a5200909166450711181488a080068061180308500141400a0c400340090255d8018fc00d360443f041c00c000141000508010600040c),
  (0x68c52a2b46464b0d301a0a1808080808080ff, 0x800c42010b05444a211900101a0803400b0600282c08064080340040689f023a8341a3c08c84d00ce025000d0001e019c808210b00101a801a8000f00ce4041a4408006806818223892e24073310313a214d850a11948309036c052699500cc2849a884200c1b11181c00844006208082840511000d002409194c0e6a60121302e0060069080348101a40400141000508010600040c),
  (0x68c52a2b46468a8d301a0a1808080808080ff, 0x2721121058111111008583084802426f0a04644527c2601e1280e6040330092990400382201c0940034242231e501144070084848210b1000d009c24184818190c008064d8064848488444440381801c110401a0070148030609c84200c1807014800c410105080a208042c2020a0080d0080a8200d14c82001c1401205009049cc800a640873001242605c00c000141000508010600040c),
  (0x68c52a2b4647098d301a0a1808080808080ff, 0x10085802035000d0010130521808540c020260a43010a8190018842a140241401206080129000d00080d788a0770283b01499a0a418502a6a8133504871142f00211001882020a101447290166a812a3303ce220781a00c2c05ca4059aa04f81a00ce804774011ba0498cc0e42605c00c000141000508010600040c),
  (0x68c52a2b46470a8b301a0a1808080808080ff, 0x800c420903104818405102020aa6c08f04c0382501c00c000141000508010600040c),
  (0x68c52a2b46470c87301a0a1808080808080ff, 0x4f023b300987e0814268019160338091bc00c0078067202e0048052182001a1888c08006800a04abd0031e821a740898cc0d42605c00c000141000508010600040c),
  (0x68c52a2b84c64b15301a0a1808080808080ff, 0x210c01085080068012049d480bc00c000141000508010600040c),
  (0x68c52a2b84c70a93301a0a1808080808080ff, 0x200c18405102e069111110501a00982804828101440808288340c1f8200f830004099b280bb814160e0380d01900189e828074a01b84c0d4660407c2003e0100d088210c0003c011b01200d1100188003c01010502111010890ed40137a008bd025d280bc00c000141000508010600040c),
  (0x68c52a2b85858a93301a0a1808080808080ff, 0x355015aa80a9c0e0f41405a104b90821100e000813088a804c910402160260a00605804054018160402c354814ab80bb8141176048b91258b80b28340001e010681900188800c40081308888a001a010850084303b1205ca90223602401c24a052380108800c410105080a21d8902e54810381101d009da802e5405e006001d0800e8100740400141000508010600040c),
  (0x68c52a2b86458a8d301a0a1808080808080ff, 0x80d0882a008850222a09088c0807210060c804c830a0918405808849e82811115000406842425980c0111111008580405401416a840a0110a031049b814176202c8446080128800c44018320132044444614123080b0888880282c04428022126a0d073068121340001e000406842425000d0040321008580885061412110540110a00203558820e0048660182201c003822f03401858080f8100380a001e008e80880129000d00080d18481a4229023a02e004200e029001882020a101440160584213022222001e00040688042c202882004a0160588012820288022140080a8100c99a141aac08a78185342c203822cc03044224380121000d0cc06004e40a001a0038129082c08888802034402161014410289800780408a40c412011091001885e82109c81660302b10400382201c09400340210a010860ec40056204242605c00c000141000508010600040c),
  (0x68c52a2b86470a87301a0a1808080808080ff, 0xdc0a0dd0064ce810408a40c41240034080128880e00101528512380108212064006220132080128804c8024140120608144c0481801a147540459a903e4281ce0a097a0844240ccd40566250631303301815882003411400340210a010860402640808290018801406ec40056204142605c00c000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24750000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x68c52a2b8685498e301a0a1808080808080ff, 0x8068060b00305200502c0481a03212005060100d00202669c02ee0507506828034440183000f00854440c16017a80f82a041ca802dc09060a419a8090068880306215030201a0182c00c1480140b0120680c8480141804034008099a700bb8141d41a0800f008540c800c4020150b51258780a07c0417e0095a08c1ca400642240062008098028300141406091664506001a010850084300201a0045480806801013788a0770283c008440062080828405100141800a0a0394805ea021fc002ac09839182006a1e0680e0a40705012a30260141829c0987b083a1021c00904427001f0085ea022f103001e009cc0c210c1991410fc80072481d6802af40117a04b8d0143f041c00c000141000508010600040c),
  (0x68c52a2b8685898d301a0a1808080808080ff, 0x1001884021610909790a073828355811400620080980884807c0433e00000f00a74060202604034004068a7026108600842835881466606800c42150318e8083f801e068033a01100252001a00101af1140b5901770283c008440062080828405109e82157a009bd0045e812e64053198187e08242605c00c000141000508010600040c),
  (0x68c52a2b86858a8b301a0a1808080808080ff, 0x800c420903104818405102020a72a02f04c0382501c00c000141000508010600040c),
  (0x68c52a2b86864b07301a0a1808080808080ff, 0x8430042140090441086008428012088048500242475a00b8d014ca6062020a00a052ad02142605c00c000141000508010600040c),
  (0x68c52a2b86868a87301a0a1808080808080ff, 0x154810),
  (0x68c52a2b86870987301a0a1808080808080ff, 0x1c820),
  (0x68c52a3314c70c95301a0a1808080808080ff, 0x7820),
  (0x68c52a3315864b15301a0a1808080808080ff, 0x7a02003a205c00c000141000508010600040c),
  (0x68c52a3315870a93301a0a1808080808080ff, 0x90340444181023404c140300d0120600a82d2e04901a056a0120c08284009401154400c4a011c0408a400c0b00d02940191981510d0891810502220c120682004a0120a0100b19a141489817a10038010803406080b00040990018820484f40403a10103d041c00c000141000508010600040c),
  (0x68c52a3324a70c95301a0a1808080808080ff, 0x7820),
  (0x68c52a3326270a8d301a0a1808080808080ff, 0x80320045600203440216809c4700e00007801250693844d4205034a044021601154185809401900202a2010b008aa0c2c04a00c8008ac004069a1048900e0b2940ac1093c2500014161b07086041809828274490743001c52014290022a813074c00d4200624022a8001e0100858022b1040e849413ac1093a1020983020d281049419a1109c0380e0181280320c280c408a401e03700210022b00101a00a0b2003100455100312804700080a8020340b9028207424a09fa1020983020d281049419a1109c0380e0181280320c280c408a401e0300456017205c008440062004068c08298934100a0b70024380028900e00d281020b8000780232c9e004270005202690071483020a00505a0259001416e0048700051201c0181062004a260d00007804021648070700240040540101a0823406041880128014160c0a2040190142900b902074304003408042c022a82010b004561e050b8930345981a00c1be810199141c49a0f0021100189e128086c6003614140190d0824f0940192280811484021601154000f00c8150011582010b008aa0c2c0401158480700600984c1d20e860038a40285206c152d0814008ac74201140190100645821200456100188604148207424a09fa1020983020d281049419a1109c0380e0181280320c280c408a401e03700210022b0800c400a0b5960444c1d2604140c01300505880128100640c0837422008042d040e82004a005058200c945a1180189000f03a1008a00c807430028522001a00b90203c0101c028022b10d8c006c28280321a1048b0424f0940192280811484021601154000f00c81506041400a0b00456017204058120101540034010244081602004a40034002035c0084038052003104090820488e006001e0800f0200780800141000508010600040c),
  (0x68c52a3344670c95301a0a1808080808080ff, 0x7820),
  (0x68c52a3344a68c95301a0a1808080808080ff, 0x1822a0320500382809c90187820c3510a8608540a22811115080c800c4401836705041e6063d409e244066070780700003c088464000f00200d0800c4f4140200c1b09181008e02245011224128a4be04040b892660705e88081981805889700242001a006016224507a0a0100708003c0884640401a1001890b30280470018098372001b8200dc0402141a9402f008e0014b0112280c0828448900300b200310200d0448a00300b40034100188100680081566070780700003c0042830640a0070500481402412200e1100188003c010242081222001a002812e0060064500322101910200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26415000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x68c52a3344a70c93301a0a1808080808080ff, 0x1e144f848172128b0b303e0c82606513c08093c08970a0399501b70182b9500f414006540810a0c939055414407a081728093c209f094090c818070480601a00caa0401a00c0540601a0180b181050072881006801c1201806886425000d02790183cc0c00780100680300d00e090200d001026dc0a0993010ca80c800c400caa0401a00c0540381402414012062006a0003c021911400340290c08038440062000f0040908204880241401206010215000d0014092f50047a813c00c000141000508010600040c),
  (0x68c52a3345264b15301a0a1808080808080ff, 0x4023804a64625323080340160a022250024280121208181b60702378211b8908b4c0c190a1b01c1401c22003100484860414c946000d0299040c1d8102010b08181b60702378211b8908b4c0c190a1b01c13020a08122040908081120240913484c222c0081120240940034164810b2404e4180720a003b2001d8200e881700302106810830200141000508010600040c),
  (0x68c52a3345270a93301a0a1808080808080ff, 0x502224023810018812160040890120600204d360299b20480d01896c0612160119500120609282e6041404089198848290c0a044425309f208403d02012160040894003419280e03406e00420de0846e8423f4010fe00384a150018820484102440dd02790601c82800f410700302106810830200141000508010600040c),
  (0x68c52a3346264a8e301a0a1808080808080ff, 0x61404),
  (0x68c52a3346264b0d301a0a1808080808080ff, 0x2211900101a0c0a42003104090880306cc460e60704182241006888464004068190c00c1128006840238010244a04c000a0b184818c08280242801212400340090251f8018e980430c0964810b24040ec800760803a205c00c000141000508010600040c),
  (0x68c52a3346268a8d301a0a1808080808080ff, 0x82e0008ac004068045510035050064670507701820f30322a8999d0083d143981c11ba808cd42467113e12803020a00505802035108c8e0042466300ce8080a5064006207f000c25110031280470112280c08280380a00a0b200310200d00202a0080d01d04802034204880803400e06007025000d00dc0401704a211900a506220520680a00484c10068008ac01d01b80108108584006208121002035000d001c0c012090090291f8013ba008dd024372001b820e0060068500342401a10200141000508010600040c),
  (0x68c52a334627098d301a0a1808080808080ff, 0x27a01219112da06001f0400e8246041450064004068200d0a00c80080d4003406a8921d8400e8a001f0400e824604148006828a1940502c0202600a0b40034100188100680241401206338092148600101300f0188540c9e8215ba00b89817c85033d0090ec0402841b38282e640533a012003100502c1d8400e8a001f0400e82460414024140050580404c0101acc8a0c00340102440816045052008098102c1013488098502841830290003c071142f002110018820484102444d50263f002774011ba04a28c083b041c00c000141000508010600040c),
  (0x68c52a3346270a8b301a0a1808080808080ff, 0x1e820),
  (0x68c52a3346270c87301a0a1808080808080ff, 0x1e820),
  (0x68c52a3384a64b15301a0a1808080808080ff, 0x1108c0800680120483a205c00c000141000508010600040c),
  (0x68c52a3384a70a93301a0a1808080808080ff, 0x178a100c0b4422402320c1e04817a01b8501c5660463a0230e0308d8086c1c2119060f02402858087c0460418e840828032046c041692003e1001f009408880bb0320d030205200405401816040a40120a0090300340620d03200310834441085008430700e00007800b502401c22003100078020484040850812205e813c00c000141000508010600040c),
  (0x68c5321b24c70c95301a0a1808080808080ff, 0x7820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x68c5321b25864b15301a0a1808080808080ff, 0x214520454180f048a02c00803206905005828672200bc3011688200625480182045400d02b3828235503cc2a0f21042006a0452220c628520142001a1008e02144a2c049035820100640d20a0dc486388274809050160400342382269386101a0520031080130cb40959a0213e0446e242b0160a404840034200625c8410804700d448e011c037023929818045a100189341063390107d0083e204b0160e4208721022011c0408a802c1400d0180681437023cd4200de084100b1008e0a400c32a2200f028a02c0008b42003102822c012a802c144023808a44500312840640040aa90181480901e881c6144e0062435123e146030a3806e046120682004c4d005940580800c49a0831022a00b051400c801a050de0847a207c8440e42084023829018148050329819022a006814178600fc0207540b90881480c0a40285201214058190844c420a06b0108b44045228a420a40238290829008e0008b4400340801300d1126420a1022a0025501f804008b42003126820d080c865a048d540d9581005828008150de0857480a02428012122003104040d989411a981e42302001a0048122fc0087e08140700a030200141000508010600040c),
  (0x68c5321b25870a93301a0a1808080808080ff, 0x14c810),
  (0x68c5321b44c68c95301a0a1808080808080ff, 0x1848c00300b20031010889508c021d04080818050242d407042246123035820bc0a8915883a2122150a0841a88e0560a00313ad003dc80021d0408081805025000d0abc00b75006cd0227d4010241215e086ad0225d40976202f7100140700a030200141000508010600040c),
  (0x68c5321b44c70c93301a0a1808080808080ff, 0x200d1000d02004c0401a2001a040098cc4607a0a03909004620ae40602212205a20e27107008130401a080131988c0f414019501b909004620ae40602203205a20f02ac013883a80b014028954880008130401a080131988c0f414019501b90901c80c0440640b501d40580084480422201806807048400980240c00409809050a85043020b40034331181e828032a037203005a80ea02c00422420031140288212222010d0610a00602c0602a00a1520031010888048284006200409b3228257821a8450112282a1181000d00a4302003104040d000d00140955204140700a030200141000508010600040c),
  (0x68c5321b45464b15301a0a1808080808080ff, 0x811640062542303502212811202409020458801301006801a0500d01ad80266c4136d6006201104040c800c4ec42001204a001a15e8012fc00db2045f4802024242bc10d72045d480ba8300d40a062030140700a030200141000508010600040c),
  (0x68c5321b45470a93301a0a1808080808080ff, 0x1c490a0601aaa04410086824214804c8ae204781a038098003406090a4200312006a0800c40081302045b50221281127124281806aa81104021a09085201322b8811e0680e02606a04400680c121484006202045a50225f02815ca0282045880130800c4090a40204580c0340102604432100262d8032100683b204db2044d102e800c42004c204b800302c4021a008135a204ea80916c81108034052182001a01006801a120401a00204c03406090a420031152a0b548080803400d090200d00102601a0304852100189a81044006208081aa9021a8300d40a062030140700a030200141000508010600040c),
  (0x68c5321b45864b13301a0a1808080808080ff, 0xa8450402383908201c10a01214020468bd0125e4096f400e62505b5801508c08c46001204a311800811a01a031002604040c800c42004c4023829003005824012120401a0bd0125e4096f400e62505b5801588400c43001204a001a15e8016d20456204140700a030200141000508010600040c),
  (0x68c5321b45868a93301a0a1808080808080ff, 0x48045ac912370a81aa54096942426a10275052d50416222026a0823b0301a0310aa2140288800c4ee02010a82846414a014440062062122b1010400984006252014085414c841801a1210a86290030048240240a2003104040d5e8016f20097b004bc813dc800ee20056204140700a030200141000508010600040c),
  (0x68c5321b46464a8e301a0a1808080808080ff, 0xc230020190028299d801b21488f840e006242f01333c0811a880ce025c10908047004848a001a1d188050160784a002d24012160178818b8c0f33081888c08006801204a3f0025f801aac0887e08140700a030200141000508010600040c),
  (0x68c5321b46464b0d301a0a1808080808080ff, 0xf814099c048ce40441212a84606223000902410068884641002604040c080640803400406b31283888c00d03001204a001a157801b2980c94c0eab020a038050181069080348101a40400141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26370000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x68c5321b46468a8d301a0a1808080808080ff, 0x43a082090c0120510018820206abc00d96044ee80257c01aac0895d02540700a030200141000508010600040c),
  (0x68c5321b4647098d301a0a1808080808080ff, 0x8034004068200d002026aa4082a8c0140580800c4101422a841140700a030200141000508010600040c),
  (0x68c5321b46470a8b301a0a1808080808080ff, 0x1a1300),
  (0x68c5321b46470c87301a0a1808080808080ff, 0x3318801cc204006200501b312822b303c4460400340050255e8018f410d5204140700a030200141000508010600040c),
  (0x68c5321b84c64b15301a0a1808080808080ff, 0x42180210a1000d0024093ad004048485782135a04ba901540700a030200141000508010600040c),
  (0x68c5321b84c70a93301a0a1808080808080ff, 0x154810),
  (0x68c5321b85858a93301a0a1808080808080ff, 0x158810),
  (0x68c5321b86458a8d301a0a1808080808080ff, 0x804c80988504e408262140640a40062104a205f0061310a402640ad40c572062b3030fc10104a2018891980c0cc0600311200c8141310a4006250032056a07980c08845000e04a21120804c820944104828af012574093bc0099f00047c040c44433d0007e083301819804421d0450032087404a014420944200311405810035001154104a20088500202a15a81e6030221140804c820944004068af012574091f41099f001009900141602212004068045504128840062280b00070440381280068042140210c0800c41010319d02140700a030200141000508010600040c),
  (0x68c5321b86470a87301a0a1808080808080ff, 0x154810),
  (0x68c5321b8685498e301a0a1808080808080ff, 0x765080a0588013002026021541052210018807c04060a41370243d841111172004c0080980855017106060a40190900404c0806840062522283b22039b101cc8a083948014a4900312a40701960480f024800c4010132ad0140c8480141800a0a66c4041ca4001414cd802e8d016911102620a2ec049370259a812800c4010130100a8829100642200a0a680c41342c216323060b026c506e302361891e08600888886f0060141800a0a0394800c80c41488498a2f6410140288800c450160520382006244021a10344088a802422c40098010130050600855017106060b00305200c8480202600a0c0201a100189d9101cd880a7c40540581991411b88189cc0fc2500800c4010130100a88291006422400620080980283001414f4840e685042c6469b14111111784a03821801c8220fc0107e00839045108908006856220098d130031220a44030428801300202600a0c010aa04e20e0c14803212008098028300806840062562083b22039b1014f880a80b004e607991410fc8007248089444a02c011111784a00b11401c9200609126c506b1041d904080068042140210c0800c410103576004bf003d98000fc1056204140700a030200141000508010600040c),
  (0x68c5321b8685898d301a0a1808080808080ff, 0x444442191720454185050444444120a0101300505a001a0800c404034185060da81261608801a808888818891000d080068008098020344121804034176026001a0020260080d1048600884804428f4140ab9012001a17181111d05004068100d02222201013005058474140101a040340888880282c04428022120cc41c2422d58880b0d08c0034047606a014440062280b013d0420101a04034008099001880442453a02a805104444401416400620110a100188020264f410e64506001a01085008430008098100d0044288006800406bb0283588405016010482900188412884006208081abb0025f8010fc1056204140700a030200141000508010600040c),
  (0x68c5321b86858a8b301a0a1808080808080ff, 0x1a1300),
  (0x68c5321b86864b07301a0a1808080808080ff, 0x42180210a0048220121217a08402814cb40971a02d6204140700a030200141000508010600040c),
  (0x68c5321b86868a87301a0a1808080808080ff, 0x42a0a0101500a06a4022d48888402640848283105040098ba408a8541085510a01441010300501900188231170181310aa2140289000d01010300501900188108500843057a0059e8026f4010241217a0849e812e5405ee40056204140700a030200141000508010600040c),
  (0x68c5321b86870987301a0a1808080808080ff, 0x1c820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21735000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x68c5322b24c68c95301a0a1808080808080ff, 0x660517900896038031d0001d018c70101940630c445003210018820606001e0790a044e6066d409e4022580e0110c0c201c8401836423003280c0740630c445003213880edc404540a42218190060de08c1f40a0200310c74006380810303580b02001a00601601c140120500904994024a002c084888308480142602412186220c30301842400a1301209040c0d602c0b00a808488a006246381030c440610900284c0482410911081818007819c4049198150032002055c80508006805218081150060260a428240293900a0800c402412452300290a0148600300b186220c303020606b01600610900284d008e01091101209007051148c00a4280130a2001a0148600300b00e0a00902840098ce20248cc0a80190202881010518e0200c04c048242bc10d5a047b8801dc0405420337101150a04a8302c846006540900688800c4001e008082810888084488006800a04b901806320200141000508010600040c),
  (0x68c5322b24c70c93301a0a1808080808080ff, 0x540c4200c195029020606001e028142910908880c840183200311d8812a3303f414072030150814662020e4225b0225b280ac1e0560b0398d8093308b90844e4060580e0150700880c80ca0308072040c0c003c00888372101032a401cc040e43004e482011c0880c80c03404458022245c84040ca9007301027240880c80c034044580390481c8608047000409bd0501c80c00ca0304441900189908c00e43006501920148a814874a02b6501646607448c0014b0044492c0604138608047011228089120012a401550018068200c8800c4008131980600704804818024140120a0090302020a401a2200310007802020a04222021122001a00281200141000508010600040c),
  (0x68c5322b25464b15301a0a1808080808080ff, 0x8488a011c1008e00121400909310028b01a8204540842a0310a1000d0329080160a08b420e3409c400a0090a080130ea4056d202721012c070188044a006408072000780803061014407044880130820e8b01c0721012801908030610144521060240d09a4074807072110390820201c810911000f010060c2028848052620140310a1000d08047008072042444003c040183080a2120149880500c428400340310c1984074d203e69013908814841448070620052011c01886001214009091001899884080068012048ca405880c000141000508010600040c),
  (0x68c5322b25470a93301a0a1808080808080ff, 0x8ec02d00320cc014236020c42200d0280680c1d4060cc030807200078011106a006462005031028602903010962014040390003c0401832403800d0449d4050e60212a05c8815018814034091002600302c0342801a12088888dc8129b40505d0387e0803e808198060de0208c8180680c6608880470006058222c0803060408b0445800302c0202ac40286200501022c111600341100d0a00302d000d02004c0080a9201c01346001a1255a084c540423206b00a440238280190c8414cc8a06204483104811160cc0a4f200632118188302088b062044a011c01886000c0b28cc0b1002988050401832403800204c07c2001a030085a0222c00202a6090b8445800078188112c400a620141201c0448a02244819802b9009007c2001a05684c0f10605008e00c4300040994660480306cc4200660183300c1885008883240293100a0188248006800409831028800c41ba1087e0408d420236200095200d0909c832660180300d00605b100a08030648052066018268c00342401a05004a908013010064111111b90243f800912243014804441a001a040098480701800680204d88044c400a5b00640f8401881401a121b1064cc030222a00c4120120600905001816c4028200c19201481980609a3001f080068480340a0095206209009030010260823400d018042d01116000952620c0b31081008e00c4300660182621411106ab41081e01a880d1881120cc03062090222c00681200c0b662100cc051c8048330052208580254818824088b000605b21181c80182244828cc0b1002818814c4028200c19201c06602833005112240c052018814800680120a0090300202a4006208082840511880c000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25110000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x68c5322b25864b13301a0a1808080808080ff, 0x2003100680d17821a40482403812240c1a8600d424020161001894809048070244c08350c01a8480402c000f009d033c841092981c0238100188010262f40493a064358109122403c142003110060c6e80937204a94c0e011c001026090340491200680c003c080470004098240d01244801a0320031321048120680922400d0192780b908440d604244c82506041a8608047004458022244913200408d100260100b1c84109418106a182011c0010261a98184542a4a6079a84001a0324f0172108998941489812003102220d908c04bc029900a88115060212a40284023838152208868a4048180a42011c1000d0e4208520062011c0800c40081324489290030024240121424481835090912060c62402b1200680c6e80937204a94c0d0060c202881010540034009024ea40900141000508010600040c),
  (0x68c5322b25868a93301a0a1808080808080ff, 0x328089080c82406407111100990201c8001e004441b281809120640264080720042d011160001e0044418208d06280a2045400d0a0068480582235604a5d0140680c62888762028221a0290c0111601105400e6a6001a0080580280b052180222c01006400813662506c07000a948100e4000f00290c0201c8001e06503000b0440202a401837b00479902148050480701022a044150a52070a4300807200078080306480700040982220c6288811903044580100b00501601a1400d0900b0446ac094ba029aa422502902320601a0302a520318900202a0081301f0800680c0a94840183642300222c0080580280b00d0a00684803406054a4200c19201c00582208883004098290c0800c40402c0401910018801026a400c0120900902808868010154023800680c6280a3000d520302901200811ad08e09ab0272a80ba1285a400c244a10208d01110601a140080a8050340342801a1204d1800f8400102601a050445800a02c148600240a00d0a006814050160a430400340090280202a0402c200310404142028800141000508010600040c),
  (0x68c5322b44c68c93301a0a1808080808080ff, 0x7820),
  (0x68c5322b45464b13301a0a1808080808080ff, 0x521062011c0012a40922400d018801302020a01212004098200d1000d0400621d82240680df0481301097c0a048013020288a420c0401a00204d48414400621d90256e043c841000813020152011c01786001a030040990018804aa002c12080828bd0125e4095b8108090900485199141a8460400340090255e8016da008de085768035c81179204a6d0143f041880c000141000508010600040c),
  (0x68c5322b45468a93301a0a1808080808080ff, 0x10068804700401a00204df0281cc8a09423231008988014a8444080a20200d012160090a4048580242900342401a03080828200d00102640062375004090289d405ee400771002b9021880c000141000508010600040c),
  (0x68c5322b4646498e301a0a1808080808080ff, 0x7e1001d0c1508c002409400341368821f8400c214542282a1181000d002411061182ea01275409fa800dd6006bb0031f801f8a00bcd0057680201414aac08bc50253680a1f82000141000508010600040c),
  (0x68c5322b46464b0b301a0a1808080808080ff, 0x3444880131000d00080b7c2207312822d3033b00599c02b111802020af8240b8d00f02680003c03390119c048c844500350001e019c80aa11401a44080068068182a1181000d0024097c0a05e680276409d2980bc90264a607e1300f0940069080348101a40400141000508010600040c),
  (0x68c5322b4646898d301a0a1808080808080ff, 0x5403800d0458c044a84605422200404c100688006800406aa1090800c40240a5560453c80b6130090981184a00c24106120200141000508010600040c),
  (0x68c5322b46468a8b301a0a1808080808080ff, 0x2004c4003400202d8c0c006428184818c0425508c002c097c0a053a80a184240842c400342001a00101640062630300190a061206301095423000b025f02814ea02861090210b0800c44c242061120040540141a0c212042162001a0800c42004c01209009028984840c2240080a802834184240842c40034009049000d00080b7c0a04e6812800c410105080a23c2601e128000141000508010600040c),
  (0x68c5322b46468c87301a0a1808080808080ff, 0x66310039840212068006800a049ea802dd4018f410812052ad0222020a00a053c50253a80aa130200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24390000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x68c5322b4647098b301a0a1808080808080ff, 0x62211280190416061030306112117408201c8001e002841b11180038064d4128080980202c1850a05285662506e88139814945e02f068158740a1844845d0202841b11180038064006226a0940700d000d00080b0201910018802026a2d08fc0a04ea812038240240c0120a13504a03806800680401a009030020268006800405be0502754094006208082840511a330151981f84c03c25015481000141000508010600040c),
  (0x68c5322b84c64b13301a0a1808080808080ff, 0x42180210a1000d0024093ad005d4812ab40400141000508010600040c),
  (0x68c5322b84c68a93301a0a1808080808080ff, 0x100688202884006210026100188048240240a670507b8081940c003e1001f0080684410860001e008d80900688800c4001e0080828108880844800141000508010600040c),
  (0x68c5322b8645498e301a0a1808080808080ff, 0x40062008098080544148803211321b0516c0bd9800ec820228c12b30200202604234764102b3021400c8a8c09a98c090060c804c820a44100260c0035e06801331003918100188242a0050b00908882e6069b141050b0090888a342664a02001e0668500af006363032ac0998084bc0d01c1480e0260400c48af007400c8cc022228c100f014804c8401a2200c18829100a1444006201f01330180800c4010130100a8829101f802076509002600502c5581326e048dc40c4e606800c4100e41970200f8108bc05531816603003f004078064018320132082910202881010501f00b30680206841010503152031048064240101302019116a0a37103e8c08660301101c01f10213a81921b86a302798340d0889781a0114680a06c0133104a1386006a0242a01211118084bc0d01c1480e0260400c4ba2223991111b881f4604330180880e00f88101f00b362029f101001e009cc0f322820e520e8c081022a110148804c8011520808283e2044148413a81800f004e6060e460062a4008098100c99914132a8489d424310480642445a8287d4001ca401ec2005092050560ab032078120c412400340100c8800c4010135560440c8480141800a0a080a2040414014140115201e04b322222f103acc08400c4a201c1108900f8810620900404c0a106a840c1022a3820300281603214005050045488030601152200c1881150202881010564444d26226020261b88187c40b301800e4600140b005052001a1d1111cc888f46041101c007806518838100a8108d0028164006226c4146e207d1810cc0602203803e2041ec2003e0122d4140c850014140403266c4053e202003c013981e645043f2001a92040264200c1814288201c812111000f008291018054032140190890018820288020150050510018802026cc06006a480142459914180068042140210c01f82000141000508010600040c),
  (0x68c5322b8645898d301a0a1808080808080ff, 0x352041a806a0064080720007800a106ee02075030380980064060080d0301a11440d980600d48106a0883500c0a106ee0207503038098006406400627013000282c800c44006200809a001a010850084304003400404c0101a3080c011090088516130090981184a00c24106120200141000508010600040c),
  (0x68c5322b86458a8b301a0a1808080808080ff, 0x1a282799300c09811858084415061412010150301a0af007e4281c098804244b382831e821aac0886f00836a04e44890cc810080ab02605a9301cc9800301a03f005d1811cc030440380af0061f802090ac604c100f00c18824040322003100202d634118006819d043c2820500e833a01660141009918130203a0901701831048064062004c0201900202c0640a11111795006201c01f802cc0604403810018808064a0064604c11ca80aad4053b204a750143f8019930006034785800bf002e740108430664503c260020288f09400110a0ce8101f82000141000508010600040c),
  (0x68c5322b86464b07301a0a1808080808080ff, 0x33108004822cc420012088048500242410105005029c6812a130200141000508010600040c),
  (0x68c5322b86468a87301a0a1808080808080ff, 0x1c820),
  (0x68c5322b86470987301a0a1808080808080ff, 0x154810),
  (0x68c5322b8685898b301a0a1808080808080ff, 0x11d81800f03026094888801c0300e01900188022a44006200405aa34238134001c1100e04a001a0108500843039d007d0502af401d1980880829d8812a740551981f84c03c25015881000141000508010600040c),
  (0x68c5322b86868987301a0a1808080808080ff, 0x884e00341101805b2808840098ca00a56220291110214881090320031100688003c004034008099109c040098ca00a562202911102148810903200310210c01085067a00abd004404140140a74a048120511e80bdc80055a802acc02b1020a130200141000508010600040c),
  (0x68c5323314c68c95301a0a1808080808080ff, 0xa8404),
  (0x68c5323314c70c93301a0a1808080808080ff, 0xa8404)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26415000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x68c5323315864b13301a0a1808080808080ff, 0x19a8410240953a0455680ae840401a030812233508204812a740880d0190018914302489817a1003d0100e840800141000508010600040c),
  (0x68c5323315868a93301a0a1808080808080ff, 0x3b90021a80a09085662504152141210a001e00444195a80ae840401a0302a5202220c1a84801a03200310068140a9480888306a12006814034064006208121040911dc8017420206a0a00680c07c208018900d0a2011c01a80a09085044418202c00481401015012091dc8026e409489817a1003d0100e840800141000508010600040c),
  (0x68c5323324670c95301a0a1808080808080ff, 0x7820),
  (0x68c5323324a68c95301a0a1808080808080ff, 0x452300290a00481480068052183c8502bc405001e0021418409100b1128d48882e4808345016114815881002609760102b40502831a68269740043a0820d4452a8400904804814cc1a0a21c090060d908c00ca8102141840911ec201f214086cc0f29081908c040183000f010018964289c24602a101940888696095e202f802233028a003c004283081221001880810a040a440034005025e828000141000508010600040c),
  (0x68c5323324a70c93301a0a1808080808080ff, 0x150414a00c8541052803200905004818cc1a0a2cc0d62a0888702001e0200c1b21181000d0014092f50042220c081484006208121172809e828000141000508010600040c),
  (0x68c5323344668c95301a0a1808080808080ff, 0x6123000c02c139080408300a04b091800601609c8402041805025000d0abc00af50043f0407d4012bc10812052ad022754095e202fd1001106808830200141000508010600040c),
  (0x68c5323344670c93301a0a1808080808080ff, 0x24670409828030160301508122100188048284006200409b32282b94400caa015e086a1140a86040a43011884910609f0281f8440552202a1180028120300d00e0908013004818008130401a01020c800c410242542303c018046a102310905218005025000d05ca02552041106808830200141000508010600040c),
  (0x68c5323344a68c93301a0a1808080808080ff, 0x7820),
  (0x68c5323345264b13301a0a1808080808080ff, 0x3e410003406102440401a2011c00481200813200311e68035c810592042c9012106810830200141000508010600040c),
  (0x68c5323345268a93301a0a1808080808080ff, 0x66340604182004c014058102241f402fa040542280068155088801a03081223106081a848401830485200680c800c41bc1087f0006e843fc001ee400d7a0056e802774010240a572044ec812b5405fa20007e082106810830200141000508010600040c),
  (0x68c532334626498e301a0a1808080808080ff, 0x61408),
  (0x68c5323346264b0b301a0a1808080808080ff, 0x10164006254230009024400980080b200312a11800c8600608902058009025000d0f8140bcd005c680b8d300f0940430c0964810b240400141000508010600040c),
  (0x68c532334626898d301a0a1808080808080ff, 0x80d1022a082425f0281a844401f0080e80c081600341101805840911f40800803400406a001a0800c4102427d02003f00575801aec00c7e0053d042b74013ba00812052ab022754095b202fd10003f0408a30200141000508010600040c),
  (0x68c5323346268a8b301a0a1808080808080ff, 0xe80c0101602412008aa3026218115003a09016048200d04009803a0901604a001a0e74013ba00f94807e0502204883b204b95017e8801f4080f0940068500342401a10200141000508010600040c),
  (0x68c5323346268c87301a0a1808080808080ff, 0xf5401),
  (0x68c532334627098b301a0a1808080808080ff, 0x801300101601c1200506840909000d0080340120600404c01016400627c0a06001a198341c09882003100404c800c40080b604c42006a100312f8140c003401024408160c5980784a02a90208a30200141000508010600040c),
  (0x68c5323384a64b13301a0a1808080808080ff, 0x12088090241086001214042180090240102675a00ba90240680c081484006208121156809e828000141000508010600040c),
  (0x68c5323384a68a93301a0a1808080808080ff, 0x66a80324442b501457406a0444543022a0c110060c081482154400d0190018840098400620120900902823222f006010aa803382403c12084916503010274081322ca0280284880b0440342280068042140210c0003c005a81200e1100188003c01024202042840911e828000141000508010600040c),
  (0x68c5324b24c64b15301a0a1808080808080ff, 0x1a404)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21780000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x68c5324b24c70a93301a0a1808080808080ff, 0x401900204c022a830144200d10c6c05c8050f1140d390273028a111448006820031190830022a830144200d1100188c841431b0122505c0204c6682014a0baa5054cd0400482808032660d053282bc84106420a72014006844900e02244418a808cf8006740231b0106d022801900340a31540112240c540467c0033a0118d80b901801b140088a22003103628063602e4028389a07c0d012015080068480b00200c801816011540120606f04261913b2488098a80c9024622a054889a8644806d401006444a0ba8644b90820c84140d8a0480b02001a0a330311d8186d082011c007c204807000d08836240048280240c642300c5500668023310113922790901c80c044244044419109081b10280068080848222880340a4006202111010890668100da8006d012407012030200141000508010600040c),
  (0x68c5324b25858a93301a0a1808080808080ff, 0x1201c00202aa400c200c1880130022a86420c008aa0c051080306480700040993a80b9c0c0088830085a36220860416011540501a004055c8084b4140520243722029e441d89806c4410288906041600813784a062f043e5005caa0298082bc240a010264207438405f39081a0284b540818a048045506028860a0ba40290c041413502008130085a18282e900e0301050080a82220c1406880068520061aa80a633030889202a52005035008e08ac128201600204c0a9488ac12e80a10100b00216809a810444198282e4e4490a22428505f0012860288301056c4050280d008058f4408a8cc0d201c00202a8bc10e5501690090010260b8305aa043405080a95031409520142402a0022a830144400340100b1202c040062400340404259c141ce22001c0880e805203809018101d0800e8100740400141000508010600040c),
  (0x68c5324b44c64b13301a0a1808080808080ff, 0x1a408),
  (0x68c5324b44c68a93301a0a1808080808080ff, 0x2a1111a03044018318aa00c5110400980240a06c408b491203406c6882d00320362801214801a03021121001889f4012fa009790253a80bdc4000da8006d022407012030200141000508010600040c),
  (0x68c5324b45458a93301a0a1808080808080ff, 0xab044e2011100188170604ea20e645053a283dc800ee200770102ac113880444006205c183b8080074021010901c089ba8029d405d41806a050310181203809018101d0800e8100740400141000508010600040c),
  (0x68c5324b4645498e301a0a1808080808080ff, 0x3ca001e42090188078482407012030200141000508010600040c),
  (0x68c5324b4645898d301a0a1808080808080ff, 0xec060028418200d00101a080340080990018961300901c0480c08c25006121030901071080388101c40400141000508010600040c),
  (0x68c5324b46458a8b301a0a1808080808080ff, 0x1a1300),
  (0x68c5324b46464b07301a0a1808080808080ff, 0x643300859100b1064c260701300348800482200a03480540484440302610109400340c2830242220842c08084a001a002c18018130401a330a8256c0929e04a94c0dc260598c40e026004912009044014064006236d005a68132038090181069080348101a40400141000508010600040c),
  (0x68c5324b46468a87301a0a1808080808080ff, 0xb441fa8901202c03014419c809009919c4400d88102c41930981c04c000a032b4414c0510121483380318481a4058067202ce2207013000280c800c44fa0097d004ae8129d4050da8006d022407012030200141000508010600040c),
  (0x68c5324b46470987301a0a1808080808080ff, 0x984c005083005018200d0184600101370130030890014064006227d00546607548100da8006d012407012030200141000508010600040c),
  (0x68c5324b84c58a93301a0a1808080808080ff, 0x260c0130500e540111163020b200311c4d03f0811f8088a04d8046e07e06801998199b200e1826408a8011540301a00405401026400627210129c813dc400e420444038261220628121010901ca80098284009800c0b200d1100188c84144d8a083c180c502420212800686645053a28263c029016018a80bb8080074020843010a82a405806280aee0200345100a80c800c40843002111010891203809018101d0800e8100740400141000508010600040c),
  (0x68c5324b86858987301a0a1808080808080ff, 0x7404),
  (0x68c5325314c64b15301a0a1808080808080ff, 0x2dd0021d303b3440d92847c450214112cd0a0f8a200090256681122d010521808ae0655302a01c4680e0016a1019502001e0021418202c008506080b00090a004848800c4a00640211200681514302f42007a0201d0809a00c000141000508010600040c),
  (0x68c5325314c70a93301a0a1808080808080ff, 0x7a020036205a00c000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24660000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x68c5325315858a93301a0a1808080808080ff, 0x402640214582220d981490d0893390255a80a800c4a40243a1020c0829480182004c0214580a80d0031248950244e0010234804c841bc0068448c092060488489c0680e0026a0405406001e00040982220cad40574202680213c0542003c00d48106a088c914148050038114003402024410160489817a0202d0820e8410d006001d0800e8100740400141000508010600040c),
  (0x68c5325324a64b15301a0a1808080808080ff, 0x4805202141824888091222004c0040a9201c0a031222909788a073418366811269815ca2034060488702c846006d4000681419502cc2a0a403800681419502f0240781040c59001b402098914c2283c09000d1124026402448832a800b4481bc10c02380c0921a03800a08b042150092a062888d01c0068580122c00d11280068000f03c09001b4020ca81004aa1201c1e0410801894023802822c05828008155d2044c0831908c040183680c40c51080d1120da80240290068141950204283181212800b1a00844006210026340700604183020a18a220210a81244401a05400340200c80102a3020c200310102140814809222040190c0828085064805200d02832a05e0480f0208500322006a045222a002c6c0093c09000d112402640655001689009122804700de08480131a0380040a418106004848024288006801204836811a00c000141000508010600040c),
  (0x68c5325324a70a93301a0a1808080808080ff, 0x1b4200d8900fd0046f80237821488c2201322006a0a011601a032013201059060488001e0200c199022c644285008b02c41b40028803060803222cc0b40120900e001a1100d0a16290a022a83024400605a61141a0090d000a200c19201c0604844006208025004550082c810d03181220007804b60325981e64416801905e4090da0406912004054378215ca0286c4102224821a06401a2020b201760663a0225b0192cc0c368100340a98c82680c100680da0084a006420132163209e0480d01c018122361100b1485011541812200302d308a0f02081188a340121a00144018324038340700440a83020c00605b4070060418034091002600302c06822001e01102a0401285e4090da0406912004054378215ca0285e480c98201b1043020a0444900f840b1485011541812200302d308a0f02081188a340121a00144018324038340700440a83020c00605b4070060418034091002600302c06822001e01102a0401285e4090da0406912004054378215ca0285e480c98201b1040d890181050222481b4200d8a0044490090506048801a05044511001880810a040a406d40036205a00c000141000508010600040c),
  (0x68c5325344664b15301a0a1808080808080ff, 0x960130401a00681412064a8460044e200f049a8204a844404d42032a040242429c4484819024890920c8090320491205c04e0340a1bc108bc0945882e111483020c18105080130024240889415e024a7813d81412698184d42022250024280fc100204183f040108583020a1002600484810068a00646a0810368081114804083200313c1503000d00240915e08750601a82800da04680301106808830200141000508010600040c),
  (0x68c5325344670a93301a0a1808080808080ff, 0x9094080858328882b603091c406c5000681403406302440ad80d209c1e04800588506d0800f840121483024400d0908043420216e81c0f40704c0828400980240c0401a00204c08106159038485201020c800c4aa4086a0c03505001b5000d881680301106808830200141000508010600040c),
  (0x68c5325344a64b13301a0a1808080808080ff, 0x400d404a444124488006852006a011c018160400620040986f042628a051892900260200d02d303d01c009488a011c1e0410a414409484b40121a00143020a18106290035008e00c0b02003100204c378213145028c4945a60640098d01c01810600484802428401a252082aa11809194586981f8a200c51101b4400d8a000d018c0910800c404085020522001a0048126da00b6902436811a00c000141000508010600040c),
  (0x68c5325344a68a93301a0a1808080808080ff, 0x43540202160842c0160880a02c248a00d0140080a8200d0604883020c6900900a02d840640140d402380302c01006800813664c0732283a5405d000a542220090290911701015004098200d19914193c0899e041b4813a5405d000a54222034050048142004c0401a006848100680081329d017c09000b10601a0320031036a001b408d0060068500342101a10200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26010000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def b15 : List (Nat × Nat) := [
  (0x68c5325345258a93301a0a1808080808080ff, 0xc083056489804701810502889014064090850150180204c800c4090a41810602425064c100b890020449023c04009815909ea0840c9820171204006204858010225000d0d41806a0a0340181083408418101d0800e8100740400141000508010600040c),
  (0x68c532534625498e301a0a1808080808080ff, 0xc0a40700a05c4470031203211400343540494038845112019a814684a2760203205241383407000a064001e00284181821440098010132003100c8481006845181785003c2101e10100f210680300c28206140830a02070500382401c10200141000508010600040c),
  (0x68c532534625898d301a0a1808080808080ff, 0x3904535082885981c2288a00625c04c00f0141812401420c014160080d0401a1001881e0240508337018436606199020d2812503803c0c006406010137208a6a10510b3030f0140284180404d6181384511400c4bc09006049030a090401a00404c0101a3020a27a085281c01406403203200310200d00202600a0b18504944a2a940a8d01c001e0483c0501814817411a7a087322821e0220a2240401a0c091001554080340401a00404c9e8216aa04804068200d0020260080d18105340120d5409570128ba094566061e0240c0a4181060088480442800aaa0110a100188020264f410e64506001a008122040b007e08114605a00c000141000508010600040c),
  (0x68c5325346258a8b301a0a1808080808080ff, 0x848190018804424400620040584242467a0033b0019e04302680082e0001e008484a001a0e740172a0299f00342601a1280d0060068500342401a10200141000508010600040c),
  (0x68c5325346264b07301a0a1808080808080ff, 0xf02402003100280cf340169a04b8d01618605a00c000141000508010600040c),
  (0x68c5325346268a87301a0a1808080808080ff, 0x174119930425802da0014a8444400c48491400481480068690092a1110904e0801890922808013004824080342b501426a102b30340264181220a1191a0084a842400d09026a10048240588320031056606604884006202c4193a20a1a0280d08478120100188014066ba009dd004ae812e5405d0060068500342401a10200141000508010600040c),
  (0x68c5325346270987301a0a1808080808080ff, 0x205801024500312f02402003100280c9b300aa408228c0836205a00c000141000508010600040c),
  (0x68c5325384a58a93301a0a1808080808080ff, 0xc0b20031004551000d010d0919222100188018160101518106340700003c005a8101d0080302c800c401154086848007800b50203a01181220c08300f10222644442280472460e4488845020132014244070228807004244bc09006048801154200c1804054010264006203912100990604880381102d40b407006049005a81181212800b1a008402a030040990018840098d01c0181060c08280202a072240de0840e045000d008428042180c91100181602a03400340210a00202a3020c2003101021408148d006001d0800e8100740400141000508010600040c),
  (0x68c5463324c70c8d301a0a1808080808080ff, 0x7810),
  (0x68c5463325864a8e301a0a1808080808080ff, 0x75041200720d016031203084868884244220a10305750c000c035a80901084c6a030210130048128006808122200720900e07820335209160849d4104d48401890280c035290183130118901b501800e91007089340582710c06242431203600251608c1a80c0502606a4041e280bd814122109402380804440944802409020161001891f8015da008050623b0223b409a21816a500152810a940400141000508010600040c),
  (0x68c5463325864b0d301a0a1808080808080ff, 0xb2404),
  (0x68c5463325868a8d301a0a1808080808080ff, 0x1088a80803201205004055000d00080d670504c66062b40bd40606a0222101902048805c84200e10290c0003c004889100a80172052d811dc0a0ea01205e8061486004889400340409090d98105c8418cc0f501802b40b10305596207c25024220ab2940bd021407014204848406402016009028800c4fa002bd1017f8002be4011fa008bd02778800bc40400141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21960000 in
private theorem ok15 : ∀ p ∈ b15.map Prod.fst, Impossible p :=
  of_valid b15 (by decide +kernel)

private def b16 : List (Nat × Nat) := [
  (0x68c546332587098d301a0a1808080808080ff, 0x1f4081090836705056c80a63303de2006f0100ed0433c81031981ea030012215989418ec08873043211800101a02c09195028815202060ad4060420320122900910acc4a0c760472118018c600823401d0480e8140581206034008098180d0058120080d400342001a0020260080d0120600905005812028151142a0803c01216000a0b000f032118002816090b04003408440c04828010136423000502d000d0680e0108818242c0048280101320031024244d2120849880411a00282c091480488504841b21180028168006840034002034ba405ec0a0b485008440c0482808234005058122900910a09083240382001a0048280080d0080990018820484102444023800b0240c8609e41018cc0f501810931080189024449a4240900e020150100889a4600c230200141000508010600040c),
  (0x68c5463325870a8b301a0a1808080808080ff, 0x3f401),
  (0x68c5463325870c87301a0a1808080808080ff, 0x409102048400a0500a08aad042048188f4088f50257280b4230200141000508010600040c),
  (0x68c5463344c68c8d301a0a1808080808080ff, 0xa8404),
  (0x68c5463344c70c8b301a0a1808080808080ff, 0xa8404),
  (0x68c5463345464a8e301a0a1808080808080ff, 0xa9404),
  (0x68c5463345464b0d301a0a1808080808080ff, 0x2211900101a5420a2c82800e824448a022109100a800902410068470138160600282c40222012120401a00203444212024094003423f002bb40139a04d74404af0431d811102440ed026ab20155300a21812c902164809880c000141000508010600040c),
  (0x68c5463345468a8d301a0a1808080808080ff, 0x1b8141319818304988044410068800680040681022c17502c41a0108a2040910003c023981e70504272115d801abc009de0057a802774011fa0095e084090291d8111ba04ef100178809880c000141000508010600040c),
  (0x68c546334547098d301a0a1808080808080ff, 0x3f401),
  (0x68c5463345470a8b301a0a1808080808080ff, 0x1000d00080b02441840911000d00080b024419001881692096c08c0034012225e1301f0940e24c0312281880c000141000508010600040c),
  (0x68c5463345470c87301a0a1808080808080ff, 0x281401406102440f50257280a402220141155a08284605880c000141000508010600040c),
  (0x68c546334586498e301a0a1808080808080ff, 0x42129000d04006208121352101b9101f1180f80e0738283b814133181bc8c0331283b9800ccc2040034009024bb40100a0a4760456680b44302611816a500152810a940400141000508010600040c),
  (0x68c5463345864b0b301a0a1808080808080ff, 0x725003829045206e846086212100188204848c46040034009025f02815da00f84c07c2502ab405e2980510c0964810b240400141000508010600040c),
  (0x68c546334586898d301a0a1808080808080ff, 0x8351046a022050901f0080e80c206060300b100a800d045f4081211037c0a04409101884840062576006af0032d8117b010b5a0856e802774011fa0095e084090291d8111ea04ad901778800c230200141000508010600040c),
  (0x68c5463345868a8b301a0a1808080808080ff, 0x338283080c807a814e82240e80c4220a10305200312101902f403de020000f03ca00ae5405f6800abd00440911f4081f81408fd007ca403e1301f09408f90255a80bbc40000141000508010600040c),
  (0x68c5463345868c87301a0a1808080808080ff, 0xbd401),
  (0x68c546334587098b301a0a1808080808080ff, 0x80344001e019c80b710819894103a030721000700c2048803e0201d01838090038064006238cc07c2503c330061181072080390201c80800141000508010600040c),
  (0x68c546334646470d301a0a1808080808080ff, 0x47a10675081578019bc00eea003f0203dc101ae880f605048044404822ae4108090522f023ba400aac80554c0288604b840400141000508010600040c),
  (0x68c546334647068b301a0a1808080808080ff, 0xce40414860801a808c84ae510206812bb040c3e047f0103f0281ec880f0cc06c6603e128180068760504804455c821a3c08d0cc0f92600b840400141000508010600040c),
  (0x68c5463384c64a8e301a0a1808080808080ff, 0xa8404),
  (0x68c5463384c64b0d301a0a1808080808080ff, 0xa8404),
  (0x68c5463384c68a8d301a0a1808080808080ff, 0xa8404),
  (0x68c5463384c7098d301a0a1808080808080ff, 0xa8404),
  (0x68c5463384c70a8b301a0a1808080808080ff, 0xa8404),
  (0x68c5463384c70c87301a0a1808080808080ff, 0xa8404),
  (0x68c546338585498e301a0a1808080808080ff, 0x28c0bb08d0140e8040a1233210400e4200624188180408d019580392041c8128844800f0180502c402a003211042182001a00805800a0a01902984605a9400d48200190190018820484d40602a5021528086620200141000508010600040c),
  (0x68c546338585898d301a0a1808080808080ff, 0xc7405a8440c422800f04984701100e00cc0910078081424003c0048892103a00404c0141604885085849401900101a8807006604812225000d0420740818280404c20606420740818280404c20606400621de00446e06003c031d0118980b50180402a08006800505900188240a810b0a100a8008850044244006201901a00720091480140b0080980282d000d0201500110a2001a00101a032032003104090820488048a8400340007804022208428042180af042c230200141000508010600040c),
  (0x68c5463385858a8b301a0a1808080808080ff, 0x546018c74041f500c098109982040c1420606d406042032036a04539030fe00780b0650890003c020d0328032040c0c800c4840646858104cc1018068d4b004403815e802e5405ec880f84c048054020488f094084218332282044282bc108bd0255a80bd130000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26685000 in
private theorem ok16 : ∀ p ∈ b16.map Prod.fst, Impossible p :=
  of_valid b16 (by decide +kernel)

private def b17 : List (Nat × Nat) := [
  (0x68c5463385864b07301a0a1808080808080ff, 0x210c01085002411552082a90214430200141000508010600040c),
  (0x68c5463385868a87301a0a1808080808080ff, 0x281401406102422b5017501806320200141000508010600040c),
  (0x68c5463385870987301a0a1808080808080ff, 0x1c810),
  (0x68c546338684c70d301a0a1808080808080ff, 0x3c0703a20c020111194c0dd8600ae4214f210e68504bf0032b409ae880b72085b8242dd101ec0a0976084048291b81117a04ab9016b3200c430200141000508010600040c),
  (0x68c546338685470b301a0a1808080808080ff, 0x3488880344221440305205d112935053ac01eaa200ab2079a4402aa81a4541c2aa0d9a0c0c09a0000f00cb405a20c001a0308122040909000d00120c4003400202c800c4801a8400340007804022208428042183d0503d9101f0980f84a07b0283d130000141000508010600040c),
  (0x68c546338685868b301a0a1808080808080ff, 0x68242048402212004058040346e80917604b720878660363301f0940900a82001a010850ec0a097a086a702343303ad480744c0158810ac40400141000508010600040c),
  (0x68c5463386864707301a0a1808080808080ff, 0x210c01085002411552082a90214430200141000508010600040c),
  (0x68c5463386868687301a0a1808080808080ff, 0x15e801),
  (0x68c5463386870587301a0a1808080808080ff, 0x1c820),
  (0x68c5466324c64a8e301a0a1808080808080ff, 0x10035080068000f0010891008e0211050080aa52031a9010224500610900484d0035080068000f0010891008e0211050080aa5203066210224500610900484c0141800a0a510c0b52801a9040d40602a50215280866a0020111012088cd0406620200141000508010600040c),
  (0x68c5466324c64b0d301a0a1808080808080ff, 0x1a404),
  (0x68c5466324c68a8d301a0a1808080808080ff, 0x319040848625a4224b30396c08900a80b50c32d81192b0883d80c342904730323b0101d0481089014860f0160c00342cf0036581117a04ea0300c74006320200141000508010600040c),
  (0x68c5466324c7098d301a0a1808080808080ff, 0x80344001e00120a00404c900e0d4028400343e01821a406480700080988440d000d0f806086901a4019008448042222403800404c42206800687c03043480c08448400626a0302001a02121280470016048491412d811d4028400d42001a1e00e190988400c49a4241a80c032c1024038042424402a020111348c01846046581000141000508010600040c),
  (0x68c5466324c70a8b301a0a1808080808080ff, 0x368241b112234500922403e8041a50221105080868c5404800c40d2030080ab5a023a1a113350018aa00342c018068d4908604c41201c04370333e00340581201c020098d4908786804042d1d19004406455e0047e8032d811ec880f84c0480541e1281042246645040905057821b2c088bd027a26006682000141000508010600040c),
  (0x68c5466324c70c87301a0a1808080808080ff, 0x2112010888800c400a035da0048044402822ab410d08c08cd0406681000141000508010600040c),
  (0x68c546632585498e301a0a1808080808080ff, 0x2501802021a201504a0240102340642416e0495a40c81424d64200240d74a0802ca04900e003205400c48805400402a6918034848184605a94009400c00506352020a940800141000508010600040c),
  (0x68c546632585898d301a0a1808080808080ff, 0x8e4241c86030d08100780242c0003c0048894a0302500a0212122390907218000781e0291b4c08186843e0182121226909004858012225280c01090940034252420d2120048894a0302500a02121220150100889a4600c230200141000508010600040c),
  (0x68c5466325858a8b301a0a1808080808080ff, 0x805880068004059001882b61154b08000f00200c9e1205e88824203213e8023f4016aa02f64407c2602402a0f0940e64504088505782117a04a75017a26001fc0000141000508010600040c),
  (0x68c5466325864b07301a0a1808080808080ff, 0x1a8410012144a006340909a04c04006262130100188014065da00aad0253680b4430200141000508010600040c),
  (0x68c5466325868a87301a0a1808080808080ff, 0x280a808058311096500533038263303200f0000f0200625884c0542444a03008054004814940484a02200280d89310804700822a0c54040886808234400d404242c03428d420820132250031a0484d026062130200625840a4c004a4a006040434088680598590882bc8502034240181301c058110d0021681004c4a024352421008e031501084858208d003428d4208621120110d128018d0242681303109810031280068650090042d0432062d88194cc083e20500312d02602a112250181280509402419c808007810035080068000f0004054080580a430080260110d1280900a43040034080444402a00402c0120500280c800c44fa008fd0045e8129d40500141000508010600040c),
  (0x68c5466325870987301a0a1808080808080ff, 0x12c810),
  (0x68c5466344c6498e301a0a1808080808080ff, 0x2001a008448400627c2207c1503b98008006801204aeb002bb40100a0a4d60453680b44302611816a500152810a940400141000508010600040c),
  (0x68c5466344c64b0b301a0a1808080808080ff, 0x1a408),
  (0x68c5466344c6898d301a0a1808080808080ff, 0x175801),
  (0x68c5466344c68a8b301a0a1808080808080ff, 0x23501c0b024402a0800680c23200b024402a00080b400340108900844433e000bd0475a0232d811f6800f96006cf002af401fa040fc0a047e803e5201f0980f84a040904876821b2c088f90255a80bbc40000141000508010600040c),
  (0x68c5466344c68c87301a0a1808080808080ff, 0xbd401)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26640000 in
private theorem ok17 : ∀ p ∈ b17.map Prod.fst, Impossible p :=
  of_valid b17 (by decide +kernel)

private def b18 : List (Nat × Nat) := [
  (0x68c5466344c7098b301a0a1808080808080ff, 0xd08a501c030401a010890020264006201206100188010161004c20031010888048184006200405a5a423a921096c08f60507e0183d01c1800687c220487405d08c101c1140034080444402a0f8140dd6007c2603e1281b2c08f0cc0269020c230200141000508010600040c),
  (0x68c546634545498e301a0a1808080808080ff, 0xb290780e041022c42206f81408594801022db8141d482020031176802014144da02ee600273020c2302d4a006a404152809880c000141000508010600040c),
  (0x68c546634545898d301a0a1808080808080ff, 0x7d4001b2252131080189308e000f024f408910909100a80200d00202608034020151e8052d6028022140802627b002758093aa0497e005ad0429f4011fa0095e086730223d4094f20287f00184605880c000141000508010600040c),
  (0x68c5466345458a8b301a0a1808080808080ff, 0x10018809106f0980f84a04088487682156a02e24c0312281880c000141000508010600040c),
  (0x68c5466345464b07301a0a1808080808080ff, 0xbb401),
  (0x68c5466345468a87301a0a1808080808080ff, 0xbd401),
  (0x68c5466345470987301a0a1808080808080ff, 0x4006200a05be1102501a80240c780e0584700401e0001e00401a31068024a121010d6a1040c90246480a9e60068130200624402a00803462014310028048281004c620d0040435b8840f8044cd022310088422060a43020031080540200980240c02015100990800c400a0327d0047e802754096d880a6d4047a8129b405699804d204184605880c000141000508010600040c),
  (0x68c546634585898b301a0a1808080808080ff, 0x200980080b00809b02608080588006800405900188100681010d2a58427108018860001e07c220487404d6821d4c08b1e0177900007c040e604604c1042c2804428022127c220407045000d020111100a8271010038140b0942b5047c2423a9210d4208604c400885128018f8140af5007c2603e12815e20470cc0271020c230200141000508010600040c),
  (0x68c5466345868987301a0a1808080808080ff, 0xbd401),
  (0x68c546634644c70d301a0a1808080808080ff, 0x10098200d00340a0c230000f03441802121220150061182001a19a141b9c00f70407b02820241499c08a7901598600c430200141000508010600040c),
  (0x68c546634645470b301a0a1808080808080ff, 0x3441802248401a03061180200d1003508018968830044908034060c2300401a00078018424400620090610018801016040322003100202d9a141b1c08f84846c3423000d0040322003100202d9a141b1c08d86847c0523000d020111100a83e0503d9101f0980f84a07b0283c930000141000508010600040c),
  (0x68c546634645868b301a0a1808080808080ff, 0x46c20402a080068760506c702343303e4980071080388101c40400141000508010600040c),
  (0x68c5466346464707301a0a1808080808080ff, 0x140a00a03061182006a0448a080068510c40ba2435d1011ba04b74406b9203d81412011101208ab9042024149b408acd0253680b4430200141000508010600040c),
  (0x68c5466346468687301a0a1808080808080ff, 0x176801),
  (0x68c5466346470587301a0a1808080808080ff, 0x24cc220168410b0c072090308901842400a0320031009030800c40100b5ba005b62025d821e1980b8cc07e0503e228120150400343b02835c821b3408b0cc0f946013481000141000508010600040c),
  (0x68c5466384c5498e301a0a1808080808080ff, 0x64a02001e00852200c80c800c4d086003940b1218007c02032056843000780c0640a0320302112010888800c4010130050600805410860611816a500152810a940400141000508010600040c),
  (0x68c5466384c5898d301a0a1808080808080ff, 0x10f808803c0003c08018908484880540044280221268584087c0550160a0581100889842c1a80c0801890848498468003c128006850cc0c0f80539051a80b0425849780c150902a81812d03835018003c128018908484880540044240101300f0180c80c0844804222400d42001a0003c020111042140210c1758013bc0095e086e3020c230200141000508010600040c),
  (0x68c5466384c58a8b301a0a1808080808080ff, 0x77801),
  (0x68c5466384c64b07301a0a1808080808080ff, 0x210c01085002411552082a90214430200141000508010600040c),
  (0x68c5466384c68a87301a0a1808080808080ff, 0x2112010888800c400a036f004279021fc001fa400dda0055e802048243b410dd20445e812ad40500141000508010600040c),
  (0x68c5466384c70987301a0a1808080808080ff, 0x134810),
  (0x68c5466385858987301a0a1808080808080ff, 0x7404),
  (0x68c546638684c707301a0a1808080808080ff, 0x60a0a0403401509080541000d00842800c0580078022488221032003113c8828f4414f0a0ee8102f5002af401fc080f70405ba203d814100a052ad024048288f405dd400334c0271020c430200141000508010600040c),
  (0x68c5466386858587301a0a1808080808080ff, 0x800c4028132b5207c2502e168154b4088da02001a010850ec0a088d84080444044243e410dca04402814ad40953a02b0cc0fa46013881000141000508010600040c),
  (0x68c54a3344670c8d301a0a1808080808080ff, 0x7810),
  (0x68c54a3344a68c8d301a0a1808080808080ff, 0x33038300390401c2000f0010a0c1a82840183024448362100382801c0c01805809028028128bc08fd1003e81011b300782403c1012126041b10200141000508010600040c),
  (0x68c54a3344a70c8b301a0a1808080808080ff, 0x13c0198006800405a5e022604249e204f84815c2c0bf02817824055e0061f023e9201c5980f84a040504556821a3c08c2cc0f52600f040400141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26595000 in
private theorem ok18 : ∀ p ∈ b18.map Prod.fst, Impossible p :=
  of_valid b18 (by decide +kernel)

private def b19 : List (Nat × Nat) := [
  (0x68c54a3345264a8e301a0a1808080808080ff, 0x10d8150300d1008980484c400a409094200c1be0503998418ec20a65504af0430f81107909c32842011c108290090b0400340102240481200a0a476044e6813f1400f88403c1201e08081e9000f41007840a106810830200141000508010600040c),
  (0x68c54a3345264b0d301a0a1808080808080ff, 0x62404),
  (0x68c54a3345268a8d301a0a1808080808080ff, 0x24250d00c831103280320020346260403a0347e005ec80277401c4182200c1be05021b808040890120523b02237409fa2007d0201e0900f04040dc8006c40a106810830200141000508010600040c),
  (0x68c54a334527098d301a0a1808080808080ff, 0x1148c002815005059001880101a0241410889084445000d00a43002ec0e1b42119b000ec804523000a05401416800682003100404c148600488500a058090501484802c094503210060cd00c80080d436841e018042206f814086d4087e8021fc0001013004068200d0a0444ba440016048290c10da100fe0007d40036a05082908006842070084508800c410242081223e0502800c43130240034010225354098fc00bd9004ee8023740978202076042106810830200141000508010600040c),
  (0x68c54a3345270a8b301a0a1808080808080ff, 0x189300),
  (0x68c54a3345270c87301a0a1808080808080ff, 0x40910204844006200501abd002f54010141155a084ea812f04040f41007a042106810830200141000508010600040c),
  (0x68c54a334626470d301a0a1808080808080ff, 0x44232009024024148bc08fc90000681403406f9040474c0218604f0480782020764003b0401d10200141000508010600040c),
  (0x68c54a334627068b301a0a1808080808080ff, 0x2001a003412919881810926c81203406f0902b85817e0502f04808fc00c9e047d24038b301f094082048ab90430f81185981f24c01e08081e82000141000508010600040c),
  (0x68c54a6344664a8e301a0a1808080808080ff, 0x77801),
  (0x68c54a6344664b0d301a0a1808080808080ff, 0x401300101a0803440034100189f0880e046040034009025378013bc0097a085f480225a1044182474c04ed0430d3039ac08349011106808830200141000508010600040c),
  (0x68c54a6344668a8d301a0a1808080808080ff, 0x4e4201020c0380a0240a4d60446e812dc405fa4007d1001106808830200141000508010600040c),
  (0x68c54a634467098d301a0a1808080808080ff, 0x7c0a05b4809348106518022070042510800c4040a2328811106808830200141000508010600040c),
  (0x68c54a6344670a8b301a0a1808080808080ff, 0x189300),
  (0x68c54a6344670c87301a0a1808080808080ff, 0x176801),
  (0x68c54a6344a6498e301a0a1808080808080ff, 0x175801),
  (0x68c54a6344a64b0b301a0a1808080808080ff, 0x4003400202d3c01804085200c1b02609f02815da00cb60465a4236d201b2d008f90271a603e1281012121da086cb022ba40971a02c34c0f52600d240400141000508010600040c),
  (0x68c54a6344a6898d301a0a1808080808080ff, 0x6007001a0890060c422061094401d01ae91000810a984440401a002034100680101302052100189758017b2008120526b022d6405fa4007d1002526010930200141000508010600040c),
  (0x68c54a6344a68a8b301a0a1808080808080ff, 0x10018805026800684003400b0240740611544604c1261110400a4b3c00b9d004ee803e9201f2900fc0a07c25021a120024121da086cb022e5405fa4007d1003e8101a930033e00068500342101a10200141000508010600040c),
  (0x68c54a6344a68c87301a0a1808080808080ff, 0xf5401),
  (0x68c54a6344a7098b301a0a1808080808080ff, 0x40130400a401c12012061001880101696908ea4843e05037580196c08fa480716603e1281b2c08a2cc0f526013481000141000508010600040c),
  (0x68c5521b44c68c8d301a0a1808080808080ff, 0x157801),
  (0x68c5521b44c70c8b301a0a1808080808080ff, 0x1a1300),
  (0x68c5521b45464a8e301a0a1808080808080ff, 0xf02a09408911a88200624422a02111119c80b33081508c0a84500120485e0261216015883ea041084510202060340c0180682d0c02d017101030401a002828800c4cec00e625065b0232d013ccc2001204a001a15d801abc0095e0863b023a8300d40a062030140700a030200141000508010600040c),
  (0x68c5521b45464b0d301a0a1808080808080ff, 0x803400406a001a12d1119e880c76406ca602578218ec08c94c0da4811a8300d40a062030140700a030200141000508010600040c),
  (0x68c5521b45468a8d301a0a1808080808080ff, 0x41a88024120ac41f50208422881010310e82087410048240240a080819001895d801abc00cb6044ee80257c012bc10c76044ae813a8300d40a062030140700a030200141000508010600040c),
  (0x68c5521b4547098d301a0a1808080808080ff, 0x101a2005400809b502082020608034004068200d00202610103200312aa813548088fc0097d004af0431d8112ba0487f002a9041a8300d40a062030140700a030200141000508010600040c),
  (0x68c5521b45470a8b301a0a1808080808080ff, 0x1a1300),
  (0x68c5521b45470c87301a0a1808080808080ff, 0x2006a061222c40280521805e206633038708987c4081e225508c02245000a04836245508c0224481122805e2072e0131780985218005025000d0af400c7a046a9041a8300d40a062030140700a030200141000508010600040c),
  (0x68c5521b4586498e301a0a1808080808080ff, 0x15d801),
  (0x68c5521b45864b0b301a0a1808080808080ff, 0x1a1300),
  (0x68c5521b4586898d301a0a1808080808080ff, 0x15d801),
  (0x68c5521b45868a8b301a0a1808080808080ff, 0x1a1300),
  (0x68c5521b45868c87301a0a1808080808080ff, 0xdd401),
  (0x68c5521b4587098b301a0a1808080808080ff, 0x1a1300),
  (0x68c5521b4646470d301a0a1808080808080ff, 0x157801)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24480000 in
private theorem ok19 : ∀ p ∈ b19.map Prod.fst, Impossible p :=
  of_valid b19 (by decide +kernel)

private def b20 : List (Nat × Nat) := [
  (0x68c5521b4647068b301a0a1808080808080ff, 0x1a1300),
  (0x68c5521b84c64a8e301a0a1808080808080ff, 0x8430042142001a0048122da04fe4006af003e940175a0095e084028295581135a04ba501540700a030200141000508010600040c),
  (0x68c5521b84c64b0d301a0a1808080808080ff, 0x210c0108508006801204aaf002eb40154282280c1029221653012bc109ad0264a607558106520432901140700a030200141000508010600040c),
  (0x68c5521b84c68a8d301a0a1808080808080ff, 0x6f401),
  (0x68c5521b84c7098d301a0a1808080808080ff, 0x101a010131002a2c2512206885d082aa14104040d4d04901e03552101405802020604224200312ba0134d409abc0097e005d68026f4012fa0095e0849e812ea404aa41055204140700a030200141000508010600040c),
  (0x68c5521b84c70a8b301a0a1808080808080ff, 0x1a1300),
  (0x68c5521b84c70c87301a0a1808080808080ff, 0xa9404),
  (0x68c5521b8684c70d301a0a1808080808080ff, 0x5f801),
  (0x68c5521b8685470b301a0a1808080808080ff, 0x1a1300),
  (0x68c5521b8685868b301a0a1808080808080ff, 0x1a1300),
  (0x68c5521b86864707301a0a1808080808080ff, 0x15e801),
  (0x68c5521b86868687301a0a1808080808080ff, 0x15e801),
  (0x68c5521b86870587301a0a1808080808080ff, 0x1c820),
  (0x68c5522b44c68c8b301a0a1808080808080ff, 0x7810),
  (0x68c5522b4546498e301a0a1808080808080ff, 0xf3401),
  (0x68c5522b45464b0b301a0a1808080808080ff, 0x2382921244823903109222683118804471a02b2d014a0190d2404f01c0e04e0040390003c004883080a2012225000d0012124003400202c09106400621d90274a6032530369204624c0312281880c000141000508010600040c),
  (0x68c5522b4546898d301a0a1808080808080ff, 0x1000d00101300406aab01350828b8a04dc60223f002774016b410b590853e8025f4012bc108120523b022734094f20287f00242605880c000141000508010600040c),
  (0x68c5522b45468a8b301a0a1808080808080ff, 0xfa02604e0024214500c8100e404852000780091060488940034009049000d00080b23d014e421012148048832003131260189140c4060188a00c44106220200141000508010600040c),
  (0x68c5522b45468c87301a0a1808080808080ff, 0x161983000d008034620112e501006016c64080731004240d000d0014093d5005ba803568210240a47a0453a80a2020a00a053c502142605880c000141000508010600040c),
  (0x68c5522b4547098b301a0a1808080808080ff, 0x244480202c0202608034080720007800910601c03080a223829207406048830808280700c800c47b2009d9084ad84374409aa40468cc04ec812a3303aa410624c0312281880c000141000508010600040c),
  (0x68c5522b4586898b301a0a1808080808080ff, 0x11d8186212302680c7405fc080ee4404f48126240ad1980ee05073828381304101053e1027b80800780251981f72003b8801a9300ac40401e0800f0200780400141000508010600040c),
  (0x68c5522b4646470b301a0a1808080808080ff, 0x15e801),
  (0x68c5522b4646868b301a0a1808080808080ff, 0x308c0003c0c0988180a8044424034120c23000d04a001a05e421ee40036108046c041cc20ee200572083466012230200141000508010600040c),
  (0x68c5522b84c6498e301a0a1808080808080ff, 0xeb401),
  (0x68c5522b84c64b0b301a0a1808080808080ff, 0x108600842840034009025991054d882f60505d68029b405dc880e94c0732282ab40592981ea4c0194810ca40400141000508010600040c),
  (0x68c5522b84c6898d301a0a1808080808080ff, 0x3b808014054ca06001f00840510800c404222004068801500202600a0b080a21001880844408430042142d2813578018ec08b78085ad042cf40137a0097d004af04204814aac089ad0259c80b2130200141000508010600040c),
  (0x68c5522b84c68a8b301a0a1808080808080ff, 0x4003400b0240581208430042143ba003b9101ce880f6050732283dc040d4980188a00c44106220200141000508010600040c),
  (0x68c5522b84c68c87301a0a1808080808080ff, 0x108900844400a052a502152808a130200141000508010600040c),
  (0x68c5522b84c7098b301a0a1808080808080ff, 0x12c18903a0322032040390003c010144221213b01802f403960a481d018108900844457a00f60504de8029b4054d882aec40556a036c409d1980e64504dc812ab40551981ea4c02a90415481000141000508010600040c),
  (0x68c5522b8684c70b301a0a1808080808080ff, 0xee401),
  (0x68c5522b86868587301a0a1808080808080ff, 0x10850400620120910018802016ce0a0f7010328180068120a0322003100904808068c11a055a046b1021dc040ca06001a048210c1000d076a00f72000404140140a74a0468cc02b1040a130200141000508010600040c)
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
  let kD := kA + 1
  let kY := 4 - kA
  let kZ := 4 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97) && !((pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112))) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !(decide (countBit pD 0 = 2)) then true
        else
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
    if !(!(pA.elem 97) && !((pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112))) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !(decide (countBit pD 0 = 2)) then true
        else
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
    split_ifs with hfD hle
    · rfl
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
      simp only [hfD, hle] at h2
      exact h2

set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && !((pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112))) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (hfD : (decide (countBit pD 0 = 2)) = true)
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
  simp only [hfD, Bool.not_true, Bool.false_eq_true, ite_false] at h2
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
    (hfilt : (!((filterPool poolA A).elem 97) && !(((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112))) = true)
    (hfiltD : (decide (countBit (filterPool poolD D) 0 = 2)) = true) : False := by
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H4 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex hA2 hnp hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h100 : ofMask 100 = ({2,5,6} : Finset (Fin 7)) := by decide +kernel
  have h104 : ofMask 104 = ({3,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => hbr.1 (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hfp : (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hnp (Or.inl ⟨h98 ▸ (elem_filterPool_A 98 (by decide)).mp ha, h100 ▸ (elem_filterPool_A 100 (by decide)).mp hb⟩)
      · exact hnp (Or.inr ⟨h104 ▸ (elem_filterPool_A 104 (by decide)).mp ha, h112 ▸ (elem_filterPool_A 112 (by decide)).mp hb⟩)
  have hfilt : (!((filterPool poolA A).elem 97) && !(((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112))) = true := by rw [hf0, hfp]; rfl
  have hD_pool : D ⊆ (poolD.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3).filter (fun t => (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) = (poolD.map ofMask).toFinset := by decide +kernel
    rw [← hEq]; intro t ht; exact mem_filter.mpr ⟨hD ht, hsubP t (by simp [ht])⟩
  have hc0 := filterPool_countBit (by decide +kernel) (by decide +kernel) hD_pool 0
  have hfiltD : (decide (countBit (filterPool poolD D) 0 = 2)) = true := by
    simp only [decide_eq_true_eq]
    change countBit (filterPool poolD D) (0 : Fin 7).val = 2; rw [hc0]; exact hbr.2
  exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt hfiltD

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H4 :=
  R38Unit21Proof.solve_all
