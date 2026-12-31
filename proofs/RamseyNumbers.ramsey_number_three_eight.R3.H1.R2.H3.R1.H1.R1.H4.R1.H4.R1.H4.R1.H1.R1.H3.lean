import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H1.R1.H2.lean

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
  (0x62931a1b864b0e15301a0a1808080808080ff, 0x16810),
  (0x62931a1b868a8e15301a0a1808080808080ff, 0x1a820),
  (0x62931a1b868b0d15301a0a1808080808080ff, 0x1400c8008150201a0080b1201443014418101839010404881010340031100520202068006201016005048028144fc00e5a0469e8029781127a048764003a2812038090181072100390401c81000141000508010600040c),
  (0x62931a1b868b0e13301a0a1808080808080ff, 0x16810),
  (0x62931a1b868c8e0d301a0a1808080808080ff, 0x1a820),
  (0x62931a2b864a8e15301a0a1808080808080ff, 0x6641910911020190240d0003c00902c13281c108d080aa00222c03b0109344a040542dc10b1e00d8d0269681371a01000f0107404038120903400e089c260660206203031810290740412058b016020e808240b1602c03014218102a001884048420244286808050301205801c1100a0610052080212401090481614601480aa00140c20e808240b002818401090040a943405602c03014218102a001884048410105080a2005050028180e402072100390401c81000141000508010600040c),
  (0x62931a2b864b0d15301a0a1808080808080ff, 0x1a820),
  (0x62931a2b864b0e13301a0a1808080808080ff, 0x16810),
  (0x62931a2b868a8d15301a0a1808080808080ff, 0x16810),
  (0x62931a2b868a8e13301a0a1808080808080ff, 0x1a820),
  (0x62931a2b868b0d13301a0a1808080808080ff, 0x3b02254821593300c990207b0001d81140444302055b1024390104048810144400310050294b405d0981872100390401c81000141000508010600040c),
  (0x62931a2b868c8d0d301a0a1808080808080ff, 0x16820),
  (0x62931a2b868c8e0b301a0a1808080808080ff, 0x1a820),
  (0x6295161b864b0e15301a0a1808080808080ff, 0x16810),
  (0x6295161b868a8e15301a0a1808080808080ff, 0x1a820),
  (0x6295161b868b0d15301a0a1808080808080ff, 0x100a204040d000c42014408081a00188028240140a0764003a2812038090181072100390401c81000141000508010600040c),
  (0x6295161b868b0e13301a0a1808080808080ff, 0x16810),
  (0x6295161b868c8e0d301a0a1808080808080ff, 0x1a820),
  (0x62951a1b862b0e15301a0a1808080808080ff, 0x16810),
  (0x62951a1b868a4e15301a0a1808080808080ff, 0x1a820),
  (0x62951a1b868c4e0d301a0a1808080808080ff, 0x1a820),
  (0x62951a2b862a8e15301a0a1808080808080ff, 0x1b820),
  (0x62951a2b862b0d15301a0a1808080808080ff, 0x29302),
  (0x62951a2b862b0e13301a0a1808080808080ff, 0x16810),
  (0x62951a2b864a4e15301a0a1808080808080ff, 0x8d4a4100c86020620303500323918081ac206144830a0504b604095226020a580e0040390003c043509848160100c88021606d81d80b004b6059c90003c8116e086b02c39882001c1167a00731009400c8c80702008580704412058b028402541ac0700e029035a04e4038007045e2409ce0a032281cc040c40606a006418102a0060d843806004c580e004039023a0203c8103241a00708003c004a8300f01a0060c120580403202049831048800944010b04816002054120680b82432901e808919089045603f290104b604079020b8240201901920d080e0801836422428089003c064010b420c900f20417048064834203820060c1514830205020190022d00382224d908045a007044120583020518081a80191003064004a580e0180829c8605c6502610850310491d141cc060048160310481c8060c412042488240b00102a01c110520482e09018824c21827890272d023ca40484192610a402e0901882406483200252101c0038228018303241a101c10030601c110481a0392080806412d8104e482106498429003c8103241a8019080094840701810280704417048801830545203104808064008b4474504290241086008428640383001a0802164004a6603002902401168084305814220060d603807014820025330180131284010b052048020546b4090141400a060240b0188240140c07201831048109220902c00a06002054038220842801054008225601c06020a400e10082240281804a8342029200709003064045205204807044120580c412042140082a0028184004a580b00c05086040a8006210121080911601c06020a400e10082240281804a8342029200709003064045205204807044120580c412042140082a0028184004a580b00c05086040a8006210121040414202884fc00a7a0442f0401781000141000508010600040c),
  (0x62951a2b864c4e0d301a0a1808080808080ff, 0x801a2400312c0580003c00080d0481a02122403812020b005208802034120680a4110424480702410860020b0042140e6813f028139a048d4c0a7828398804a0224580b02808880c02601c09042141001289b811c44124202926a283ca4041398118d12680891602c03014206209200188e120445a03c20380290440381209034042180100c815148529818481a0070241086004032010580082451e821cc410494c0f3100900306a0064384808c081480a26c0068400c1840390e12040988c2022900780c120580a411020190022b01085002091202898020349e8210c41200a0600505080094c44420300980503080094084280104880203540448b0160180a10c0815000c420242101221c0520212124dc089ad0261860480216008ac04214008245080e092981c00c1a80190e120220244080a2040414e1600709403850202f0401781000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24975000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x62951a2b868a4d15301a0a1808080808080ff, 0xd31124122610911024488082a0e1a02c006820a24012244041500a4090760204244408068f054096e084d381265a03b4a04181028c040d4044401e0520a240082a002c1801614709817c85001ac2012f018a702e8019020606a022210181a0068900306202444003102b0300181a04034400d120060c1481220244400310210c00411208428400d10100d00411280183052048122500912280062101220210a004150040340040a8d681396204c900a610c10310500281401412042180210a0028240843000a090100d004112008154f0506c05806028430205400310809082020a101440764003a2801d82000141000508010600040c),
  (0x62951a2b868a4e13301a0a1808080808080ff, 0x1a820),
  (0x62951a2b868c4d0d301a0a1808080808080ff, 0x18240c6040a30103501111051400c14804034400d120060c40488101444003118240c6040a301035011101829008068801a2400c19051204048810144400310050480281470b00384a01c28101d900084300105803a2801d82000141000508010600040c),
  (0x62951a2b868c4e0b301a0a1808080808080ff, 0x1a820),
  (0x6295261b464b0e15301a0a1808080808080ff, 0xe0280),
  (0x6295261b86898e15301a0a1808080808080ff, 0x1a820),
  (0x6295261b868b0b15301a0a1808080808080ff, 0xe0280),
  (0x6295262b464a8e15301a0a1808080808080ff, 0x1006801c1118c028c601440aa0088a40444281920d080e008034400d10070240382280183300a1319008028186740298c0283c8101a82410911032140190880102a01c1100a060805204021231805300a10222901110a8006208082840510003c03190104458022290044581010500a060200d1840446340998e00800780632020c23000e04880424038220f22007a1003d8001e82000141000508010600040c),
  (0x6295262b464b0d15301a0a1808080808080ff, 0xc2a100202c400d120060d341c110911790a003c8801844410144400310100c80102a040320521223e8039e400014126390103d8001e82000141000508010600040c),
  (0x6295262b464b0e13301a0a1808080808080ff, 0xcd12902888c821419b039c9806003408042536409cca02dd0424c360734509c4b02b0680b134090930460d022d90243e80584448321816103210340c41a060b024024418405102020af0980f84a06c26061ec000f20405a0802d0201680800141000508010600040c),
  (0x6295262b86498e15301a0a1808080808080ff, 0x88c174024c011428424446001ae018118c2218002d98340c4702e22092101c108360c220a490d002c8301e0600f02400b050100c812068001e004816042150206060161200b0500780d080e0801a2400c1900128212a01030300b0900582803c0680062490d000078043a0201c0922305d001280d4060f03007812005828003c00902c18c029c0814212a03000d30081b11049080e0040320481a0070458cc04cc402420c930882924340318440781803c0900806409034000f00240b050b023000d062050240d040a220c4126b9007c45031e141cf20030081b3c0818e4044004a0842a040c0c02c240160a00f01a00688003c021d0100e04887404003c00448b102a8208190120683000d126c0c3d0201e01810950062050240b0188240161208181821225844148e8a0e601818002c600980c40a0481a20068802c14001e0081818100c8212a04004a588384c0035040c82055019c124c0130800940c40a0481a0100c9ae401f1140c785051980f9e400601036781031c80803812040320344181aa041e0608407000e08a0018900306920a418680a00688003c010303084888300a9000c400815062090240b003822084280421800503019a230c40a20025002054188240902c00e08805030402900842810084a48291080a4068a40070590114840aa010950084888c003402c14001e020025080424108600902c0620900503124148840520345200382c808a40903400b05000780800940902c06209081540212a03000d00a06080424108600081518c02980509000c410105080a2200689000c4001e0080828088880444800141000508010600040c),
  (0x6295262b864b0b15301a0a1808080808080ff, 0x9320c89d0643d0212644962489a00250c8191003060a8a430005b3c0801e0480160a6990264e81261a02001e0020190080b0148180a40c0101608052040212aa0a485206008234003c04004a100848080b00411a001e0200250080b0402120081557050580509000c410105080a20c8224212a002c89400c1821224148181014405452380580003c04004a10084880424202884004a010162b8282c028432181400313c850004058201090101600205421222f214000c09814888202888006202019031048641121095001644821224800943206418680a0060c148181014405452380580d6811cf020700b018002c18824001e0100848210c0080640842827e0075c8039e800cf2000090931c8081e82000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 27000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x6295262b86898d15301a0a1808080808080ff, 0x18680840c0d0034430d0108181a00688828900141200a0520060c028240140a18680840c0c003c030d0100a09040c0c09148001e0400c1b001a0c02063004c08488880520402121014400a09005029000c40dc5080509831050188180902a10084905120202888006220a24200188028240140a4785043584003c220842804218200689000c4001e0080828088880444800141000508010600040c),
  (0x6295262b86898e13301a0a1808080808080ff, 0x1a820),
  (0x6295262b868a8b15301a0a1808080808080ff, 0x605121028881983016c0404034011163884081e8100c02c06a093001a0840d0c2022300818c0130148149e0a0833060088b0443060f40806016035049800d042068300818c0130148149e0a0c00d120060c003c030d014b902419830080680222c6588172c809948040f40806016035048148149e0a0c003135c80202424d3202c00d1200188003c0801a20111601d8100181a0cc900245820018900306048b051044b080290a0e004885478504068140242404034084888088b0962070c41400b0601225004458018130040ab5c8032e4419e0a087b0003324009122962a08090934c80a21222084280421804039100306c0068210343080880912260103180260d20b0c0206c00684103420060c091480181307a040300b01a8240a40a4f050600189ae401012126990144244440290084281008481d8080a44801a05042180048480806810911180068804240ec040222c0421400484880094c720257050708108c028480062080828405101e82000141000508010600040c),
  (0x6295262b868b0b13301a0a1808080808080ff, 0x6132380062004098c821519305ac980b5a04600689000c4001e00101608052040212b8980e4d0172640bd1204801a2400310007801c048d5a00f90a025e803e1301f094088082a5c813a3405b0981872100390401c81000141000508010600040c),
  (0x6295262b868c8a8e301a0a1808080808080ff, 0x3e0182c0206601425e0505c0d000a160050a400f018080c8150580621403b8845460418058001e04f05040781408068111110310a029049000c4103036741018002c73019012131c8448760331e121f88088520901dc42180580b191c013221898040a2206224481b01c0d002060605091474504444440c4603486480f02ad0193003448018330081840c0c080680a41216e0258040c2060680062700b0240d802bc09c2b02b81a001b810003c031501560524b7012148243d80488181900128180580a412031180100d00202aae0a09ad02580509000c410105080a20c00340202a80264102888444440c4601030318a8081b8110034480183080a220018985c043000d0080aa0099040a22111110311801888820606315010370220068900306101444003101b80803c06050a40201a007814080680203247c4040078063303062304745041ca410d54107290088888188c01cc2006230042140405102020a00a0a0050605431100306c0068300818c01300c42401213081818028302028882113600340c01302028860142300818b7023856050721107604040c0c0c4240121300506100128e109011111100a40210a04021201e03031180188480a14800a0c0201a2006882020a010150201a002828040648f880800f00c6606108608e8a087e400352401d82000141000508010600040c),
  (0x6295262b868c8b0d301a0a1808080808080ff, 0x61202)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x62952633262b0e15301a0a1808080808080ff, 0x11c5118c1a0700b0042548195400688944029032a04082e05020a000f0100128402123780483444802550a041420109200250050500405860142134c0a00188204840202c0401900284c0f0188c1122d90414082930424900640101603028818026048850040a807044014268018310e808864141645060103010163088a0003c0982126910410144c0102a220cc700e00803a001426001e0102a8002054100640202c460d002d821e82813780480e088020540f10280183700e0002550a24242055000b050ce1120f8105020a100848805200102a88070060418105c100306001e0100848200c9908140202c47450640190c0206d2060081818804240102a2010901016037443b06058c1a0380a2012215200c85020a4715043f8001f500d220464205230681100e00ca81020b8000780402123780483e04002550a0414201090cd0942c8a0003c0801834c109081540012a8a60648604188839019502245813000580205416c105020a08181a4019040aa09821205b041408282060690064642051c05100102a20109200250080b1000c43780483e04002550a0414201094c10920060c1006400a13102a800255043a02219050591400078016c105020a64205240190c0206d2060081819c05100102a2010920025005050028188e288c60d0380580212a40caa003444a2014819502041702810500078080094201091bc0241a224012a85020a10084900128028280202c300a109a605000c4f214069120218a26800948018344038032a04082e0001e01bc0241a224012a85020a611140007810030698212102a802d820a0414103036903013d0220906870144004aa10012804058e008944029101148c028410242081220082340282826981100848200c8081600409119d024bf002b74011ba04ed9003488080f82000141000508010600040c),
  (0x62952633462a8e15301a0a1808080808080ff, 0x1b820),
  (0x62952633462b0d15301a0a1808080808080ff, 0x81505206080520c2812f3040c00d120060cc0206f2140081222001891a065109130d62263488a6130b8d0a288181b48180e0288801a2400c198040de428010244400310290905f801f3200cdd0046e813b64000ec0400a093488081d9000ec10064500322401910200141000508010600040c),
  (0x62952633462b0e13301a0a1808080808080ff, 0x112a00411a0202c2810526244959301f0902e85814105c109224f2140100848409100816000813010468200d00816000813400313c250309302d220205a0802d0201680800141000508010600040c),
  (0x62952633464a4e15301a0a1808080808080ff, 0x44302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62952633464c4e0d301a0a1808080808080ff, 0x1d8225408280141606083069140240b0128501da01ce110000780734092e881a858102f0205530244a8af00e01c45410c2220e2816003400282d3842070a02384050aa604e12045da008ed0275280aab40570144104828348310c224c00680cd067c0543c0380040321007400078100306c0068005059a7022178101030334e044020344120a59a04ee9000aa6047340939a049850188154089c1594a03ce108218445380a0c00682810500282c89c15205114e108218445380a0c006800505942c10e101430a03380a2040c14612069c060112b00815401ac200217003041800780a041400a0b000f0066c12a16045da008ed0275280aab4059c2204e03014280c380a80080d01244807025800d09c05038480a70180179000ac810565022a683080a4001e0300a118002c01416980546003414280c614060648a000f00c240c014164004a2cd025c2410a041450b0431e0442a2a001158060135405658040c120584004a4803214280d800d084070030098022b00115884070420292708101844806013004068200d0360a95020a0715003089003c064004a05454007024170485d60008182870151c02c0709014e03001804d0c340001e0112c082f200159020aca00401a028291000c4a608a10482840c14380a80a889005058022b015902dd2000305101820daa40471c0805c1202f08017140c446000e04a3a28345303c0068225545c4540c381430a03184818aa605385029a11143088a70141800d000a0b3aa2040f0a00c914038a813a055990284120a103054e0283001a0800940080d4307001804c3e8210248900e04900128014160ac8105650028291000c40aca00fa084ca6061515008ca80fa084ca606334190a8a8281053001a180054980546221102f080159408006206112038a813842070901035c0d40828088540a8a800e04852a0f3c14071c084e10835280aab4050f45081c428280540c14419b04a85810824142060a001e00610a2001884e8152090503009828290088540c2140045602f080159400d6104e110008244041609805460034082414014168a9a0c2029000780c028400a0b4c02a3001a0014164004a154c0966812e120863c088545401804cbac002258105e4002b204159400a0a440031140828380a806013400311001280141650b04380a200f0a015150098a40124482e09003812103053848089d02a078500a8a81048281804c141480aca002215035840184289c2200104885845417810094280500a81820c401d010305281050824140412200a0b0610a0110a9000c40803400a0a00503089515e01c0388a81870281c5029c21043088a70141800d050a03185018c240ce10142a98120025270141080e0c006828501a70180401d00403200456000781003069421210288840c0ce02885004c10482a8a607800d006b81822150250a01ac200e2112810501820c401d09c2204e03014280c734094da08cd088a708410c2229c0506003414280ca041419b04b848115680b04226c00683848086683240aa00d6080690602d04412058800624e030040c0c0c0264004a305050100c81006830a05420380250c0159402258105e4007d0434530332981b0f040c2c05642239c210600341c2404e38100bc084c02a3001a0a140630a0318481840c14e1014209052002500505002818201480104888042480094e088c420290085c00c0260a0a40401a0022b0401d040452102a8082414c02840902c00a06100128402900209100406a0018820484102444e1011c25001782000141000508010600040c),
  (0x6295263386298e15301a0a1808080808080ff, 0x124404),
  (0x62952633862b0b15301a0a1808080808080ff, 0x882a00680c012a85020a060540080b0d581153a04b00818302a0a04146a448e91040302a0455130e88106208bc150269a03205503922454082869a032055006054200689003065160208181b48181a40c040513700e014580840a22001e0352244302a0188222014810084b48180a04146000b00d01a0068900306001e0100848210c0108508b0640040a8080b10034480183000f0081444181500c41104214010244081600843004214031044081220e88165830040c0da40c0601423008180680d000c426981300a100680d000c4f214001016140828220a404885000f01805080340680062081210409111e1412fc00d74406b828202424d22020764003a2801d82000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26775000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x6295263386494e15301a0a1808080808080ff, 0x7a0a0493606da81170144400313d050249b036d40890e80aa870250b80840700040a8a1604188140c41204816140831a860580183380a220070845b02e01c0000f0335801888849006419482dc0511a8285dd2006a821008a0d0038480183300a10aa604170480ac8105c02a0018954341800622002500859004506001e010c8298002d003060b805420380070240382255a028481600a244080640b8142bd00537042d38110b82466030248415200c8c840a28105208e04178200c40a05c0a0025500506802283700c09c051040aa06000b60015002551000c4001e0514c0e0060d080e0008150620900584802c1401c090481a03104804506001e0400c19c0511003066000b000f0008a0c080640283426e0868a606988a0e0089660302101c0109120081504e4801aa04120580c4120424880a244189060902c0040a807044402902010919482c1122c03812090340424488042408916008151dc025b5022170280c40a00a0a005031e828126981900848805204021224d8192641f80700003c006a810040a8fe002db801ae880976404b72035c1412dc1080a061b5023e840533a0480a0a00503004148c840a0481a007024012a880183042448050500102a8407048032140828a041410303490b020060c028180216420025008a0d980840848940031100128042c800954400c1a101c0188140903400e0480a0d004506014140040a8100c80410a06a81000f00804241086008428400e1200188003c010242010428409102f40900141000508010600040c),
  (0x629526338688ce15301a0a1808080808080ff, 0x1a820),
  (0x6295263386894d15301a0a1808080808080ff, 0x18e80a40888a041416b046a9011855018005461501048150310500d0287014418e80a40888a041416b040620a1c0511e22056154078881545811243047014406b080332401d8080c414048153c480be8281c002a6a90123438202c180cc9007602105140a04140c41404815105120c281232981c905124870002c180cc90281060382a043e0201e0510074003035200c89022220a2414013020606d1302c81110c74052438023981ea901185404c2a800160c380a20332400d12006814400c18803a008068008150664824088803c22414481028880284c40aa031d0148d88487c0403c12902226a901185501800546140904815236243800546140900f04985501003067014400b060332400d1200c414102a81408284021220148700e000078021226902220050981b030c2812090322088998040d800d020511400d120060c828902014864805324049e42800ec800760803b0100450611d0548111007814828a06000b102a800255012054201090201a2a828a40a220902a0201a0020551c145c900a700e0031050003c0022830340a005028028240141200a052001880181a02164400d1008a0d000c4801a200a05380580d3811001e0100848210c010850801c24003100078020484102440345001a2100d10200141000508010600040c),
  (0x6295263386894e13301a0a1808080808080ff, 0x1a820),
  (0x62952633868a4b15301a0a1808080808080ff, 0x44302),
  (0x62952633868c4a8e301a0a1808080808080ff, 0xa1404),
  (0x62952633868c4b0d301a0a1808080808080ff, 0x18005470a0810288840c0ca04140a0a8052088805200101a5dc0089e02c3b0109f8018f410aad02456816a14069022200f02a3c0c3a3405800622ad0245d046a2c0832981f00e03201c0e12029f010c003100282c188180160c000f000203414150f8048b8480882414c0206c006841089807814141500080d062061408280101a0a41119680c40c1500306e01c028a22140131900e0c006828501a4088803c0a0a0a805208a001880101a060a44003100282c188180a411030520804240101a2014847a0863c0c2080688215203052100128402900080d0201a200188204841024419680c40c1500306c002a28501a4088803c0a1105428105031050141500a411100a400282c20488800620201a00485002424952044a9011c25001d900084300105803a2801d82000141000508010600040c),
  (0x6299161b864a8e15301a0a1808080808080ff, 0x40288201054003104040d2038090181072100390401c81000141000508010600040c),
  (0x6299161b864b0d15301a0a1808080808080ff, 0x1a820),
  (0x6299161b864b0e13301a0a1808080808080ff, 0x16810),
  (0x6299161b868a8d15301a0a1808080808080ff, 0x16810),
  (0x6299161b868a8e13301a0a1808080808080ff, 0x1a820),
  (0x6299161b868b0d13301a0a1808080808080ff, 0x80a104040c4020ae6204e7a0033c8012038090181072100390401c81000141000508010600040c),
  (0x6299161b868c8d0d301a0a1808080808080ff, 0x16820),
  (0x6299161b868c8e0b301a0a1808080808080ff, 0x1a820),
  (0x62991a1b862a8e15301a0a1808080808080ff, 0x1b820),
  (0x62991a1b862b0d15301a0a1808080808080ff, 0x81a884004c1012204040d000c4040b00101600504881a880140a2002608091020206800620101601b01418150040b00040a93f00396810e3a00b9d004210a09781163a04f89017888101d9000e8a0076082407012030200141000508010600040c),
  (0x62991a1b862b0e13301a0a1808080808080ff, 0x16810)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26640000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x62991a1b864a4e15301a0a1808080808080ff, 0x2542a101c0042d0008b4042180020540710a9016018101a001884048404a850254288091040484178818b4c0c0e215080e00c412062050022d0108600081504c4a100130139200b88128f0090415012068008b40040aa80190604060c40a0254a04ba07202c012d8184e480c0510149400a48120026080910828900388520a240c080c188248006210121100130028180141448051200189202c016c818b4c0e3c0a3160d152981a4834027240109224144800e088210a004150020894003104040c9f8010bc1005e042407012030200141000508010600040c),
  (0x62991a1b864c4e0d301a0a1808080808080ff, 0x8741c4b6061391069c08f50306582096050470a0220482a80190604062024450032102415d20c0ad06020026102415c00d001c091810184b60621d0709c8834e045885932c104b028238501102415400c83020310122080909000c48f03080e04829045000c41010347818407024041600209164e044050500101ae1a0485208a3c0c20381208430010580210a12c300960a0385801c2500e14080bc1005e042407012030200141000508010600040c),
  (0x62991a1b868a4d15301a0a1808080808080ff, 0x9f801),
  (0x62991a1b868a4e13301a0a1808080808080ff, 0x1a820),
  (0x62991a1b868c4d0d301a0a1808080808080ff, 0x505900130404881010340031005048080688f030f2d005d68029b81165a04f89015c2c00e128070a04076400210c0041600e8a0076082407012030200141000508010600040c),
  (0x62991a1b868c4e0b301a0a1808080808080ff, 0x1a820),
  (0x62991a2b862a8d15301a0a1808080808080ff, 0x16810),
  (0x62991a2b862a8e13301a0a1808080808080ff, 0x7111028088803c064105405205330382041160202a0060593d0221d10206c030205800204d1f801a00647c0306c0608d6810ee020e70504290289e811e22200744081b00dc40c08006274830007825c44400a8897103012f0221d11008430020580210a0108600842811681e3a6001d10206c03711020c040c40606a006418102a21148010260a40a7c0305cc81345605e20243111203a205c40c0b0160180a10c0815000c4202421012220018804116800620040993c0939c841ce0a0a7e0063704329a21732048520513c03319a2084990424893888100281801414042180210a045a078e9800744081b00c02828e220418081880c0d400c820244080a204041509302e22020764003a2801d82000141000508010600040c),
  (0x62991a2b862b0d13301a0a1808080808080ff, 0x1b820),
  (0x62991a2b864a4d15301a0a1808080808080ff, 0x1a820),
  (0x62991a2b864a4e13301a0a1808080808080ff, 0x1180d00a409476202125082350bb0160074408c05086040a800620a94a43b02061428501482002623e2025b82125e10f90a0036a402750313981a0a240b7042d68110d89420a24140520018164004c4607248b40e1d80406c0310e818100c80d80600c0b02441a101c01206800813789024c040c40606a00641810280f40e120688006206205200188010265218127a046301a01d810048910520480302d000c400c0b0201912f0221d8100a409042180210a0003c08c06805204a3b1010928411a85d80b003a204602843020540031054a521d81030a14280a41001311f1012dc1092f08496a43e42800da9009d40c4e60682890b01c001e81c240d01d80406c03042182b02c3498258e0a48f0526908481882406c030060581220d080e00a4090421800204d602c03014218102a00188404842024410122080908c0418b01c0000f0012a1403c068405220a24002548602843020504816029024018160843000409a00188404844004c0620901224802818014144754043f8001a4289a980c705243b0080d8060141412d01c100c80d80600c0b02441a101c0120680a4090421800505001026f120498081880c0d400c820244080a20404152054830203501122111288289001e030481a200188404840c40a00a0a200188010265218127a046301a01d81004891042140082a004112929818764003a2801d82000141000508010600040c),
  (0x62991a2b864c4d0d301a0a1808080808080ff, 0x1a820),
  (0x62991a2b864c4e0b301a0a1808080808080ff, 0x1e0300f01a00688080649a98086b080108d0042e013a81c30d004e6060d806040327068143a204480e8a4d02d00321402b0080644004c00405829044e120230103500320c0815a5301f09802082a00f40e141500080b501110c08152054801e0920a24104150201c813d0189cc0c00781000c40080b404c52326081d1040c40a062090240d1e340192981b8580080910202887094000a0a1c28101d900084300105803a2801d82000141000508010600040c),
  (0x62991a2b868a4d13301a0a1808080808080ff, 0x33c083e80c1e5a00dad0067a2031f101f4140d01110c08144048880062042140082a11d1410140a27a04440415e8409a5a02c94c0c2f0401781000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26190000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x62991a2b868c4d0b301a0a1808080808080ff, 0x200688003c0a0222400313b0180148220842801048a00689000c4001e00201a3c6803e8281e5a0098102bd0813c340592981b858008091020288709403850202f0401781000141000508010600040c),
  (0x6299261b464a8e15301a0a1808080808080ff, 0x590411805102020614c528444a1001314415030b8180dc2e32e00397008c3a030e20040c14c1a8013a03c32210804242b4070888500a06032a100c850088a44b1416392821e4084004c42038019028402120140c0401a0070452e4050f20209905c088b0184602010900a060200d0038220f2200611203d081202c010103400312c8600c38100f60007a082407012030200141000508010600040c),
  (0x6299261b464b0d15301a0a1808080808080ff, 0x5380552b41138504b500a07a040d26064029060d4030682183404195089018205642032a08159080c2120520600504802814f114080a09005028159080fc8007d401af003c68118fa00b1e0452e8139e4000f60007a082407012030200141000508010600040c),
  (0x6299261b464b0e13301a0a1808080808080ff, 0x200d1080a44004c01046880424040580803400409a5680b293009016005812200188202849488207b0003c811203809018105a0802d0201680800141000508010600040c),
  (0x6299261b86498e15301a0a1808080808080ff, 0xb26980062076410310481e04841054200261065101ec000f40807a08008a0c0ec048dc10f4a047c85012cc0582064186c0d80510c38800095400b09005828c3280414484785045580e120580c40a200260100c8012a814e03c91410c002cc0288008b4200262b02a018814349819a301cc002cc02880448b035028240d002c1410344042448180d08009847a04986c0cd120d245043000b300a201a2911d14114e03c00312101c00382201c11020190240b00c424016120bf0043c0905b2216b408cb30145b80a1e8200f40825c8258644043a206190400b0512e812188240140c00a0a0240b0188240621200509805828028188516486205008a0c02c1460d016390203c091040c8601440040aa3c2822bc2114e1188588835840038220842804218042c44120680161200b0500505012058103444914103c088c3a0060d0148051180511000c408428480b0100130028184004c0040aa3c283d28110849174824505120038222014804214080425000c410103078180020548009820148295225c26070448852a05f40b054e812974098e0a2c9141040c15201446014408081a00188044440222430e042407012030200141000508010600040c),
  (0x6299261b864b0b15301a0a1808080808080ff, 0x100c80405801212004aa0c002d283200f028088aa040d10095068407000d01802550600160095400d01a009900a4480160a0ae0a72d0219641095a0407a0404645060016008150090a100130c028843b0483914014890a3806c220a30680b088a02bc0595a020090a0080b00242801212611051c080d844480740a08d80806815004c807602154d003c0905d901ea408c74504c3606619076ac8007e40180510151484bc04a5d026386821e8100160a25c825ab400d53006a904062090048481e80480062054520310480242400815010468080b1000c40202c0201903104814818c220c00909002551d4811ea088f84a04804244029030f01102a800680c080640222a210340048508009820148306a00c3606c1a02900a2300a2200189202c0601441800583d008188240c40a05452180414c02883000b400313a90231d14190160100848210c01085080062080819af0029f8016ac0807a082407012030200141000508010600040c),
  (0x6299261b86898d15301a0a1808080808080ff, 0x5098100d00102a4004c100a4103510c1a02900a2300a204040d000c402222480510c002cc0288048b008081a001884021202222042180210a0db8014fc00f4a0471e802af4010141226e085a70228f409d3202e79002407012030200141000508010600040c),
  (0x6299261b86898e13301a0a1808080808080ff, 0x1a820),
  (0x6299261b868a8b15301a0a1808080808080ff, 0x2c8208c0288101030245200604c0102a01a05300a22c820819920ce0a0e7810240580202068006227e0075c802024244dc10e990173d0019e400b218007a082407012030200141000508010600040c),
  (0x6299261b868b0b13301a0a1808080808080ff, 0x30d0118601a402880a44405224480b024028861a021034400d01ae2208c0288101035705043d008443487034018680980510c020a30c03480b000680c0a448101034003101d8101c808cf4006790031c8112038090181072100390401c81000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25695000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x6299261b868c8a8e301a0a1808080808080ff, 0x226220403420026114d12c02880fc8006a481805100a148800623ce0045f8038a60992e0289f015c7801990c040a4409701cc5c04c2a02900a2300a2200189202c045b04837011178121cc2008428431300188900c42401213028522001880202a40a44039480142451d141084280311800282827c0351e0118f00839841202c006230474507e2023d18113198187e401c21202262200a0a100a40210a04021280062080819b70029f80169c08876082407012030200141000508010600040c),
  (0x6299261b868c8b0d301a0a1808080808080ff, 0x1e820),
  (0x6299262b464a8d15301a0a1808080808080ff, 0xe0280),
  (0x6299262b464a8e13301a0a1808080808080ff, 0xe0280),
  (0x6299262b464b0d13301a0a1808080808080ff, 0xe0280),
  (0x6299262b86498d15301a0a1808080808080ff, 0x1a820),
  (0x6299262b86498e13301a0a1808080808080ff, 0xe0280),
  (0x6299262b864a8b15301a0a1808080808080ff, 0xe0280),
  (0x6299262b864b0b13301a0a1808080808080ff, 0xe0280),
  (0x6299262b86898d13301a0a1808080808080ff, 0xe0280),
  (0x6299262b868a8b13301a0a1808080808080ff, 0xe0280),
  (0x6299262b868c898e301a0a1808080808080ff, 0xe0280),
  (0x6299262b868c8b0b301a0a1808080808080ff, 0xe0280),
  (0x62992633262a8e15301a0a1808080808080ff, 0x1183048c11233a045cd02269a03a4981e91103088a1b20c001c1151044a30449183040e4032cd02630605003069006402442a68c0a16c04d222069030040c0cce8110cd1281015091604c3a0060d01460c1230448ce8119c910460c123044919228c2224281062b2603e1281a4981e91103088a1200c8048850724083900d100e001c1148032022a15181c0270898ee08492e063170861c40306a0039280e3c00f3200b9d00688225a4050f0b00acd026e0c0ae360071a044608901229004116a4981cc5812882a134605d222069030040c0c148448c1a0084a9140831000c4a20890040a90c2b3682852498386e092882a1082a404885420a92081a082890109520591414083020606d2060020b8002054861590dc1202442a00709000c44004c05205288225100e00e403070540290a0148148c91461114308890195020823408181a40191183020e481004aa180510800980a40a0241a0122140411667408c608923040c181060488507250105120148500e40351044a201c1183400208b040190102c00812208a83440381448513130404834460c1040c0da40c0a218201045a8822900306040b001015230680c38200a40a0520904254804116e228830e201835001c94063608acd026e0c0ae360071a045105428822544112880700205801024534605d206008181b088a0212a40202a460d004254814814d2208784a04804244029084152020b803020c40212040b006009a20149a44080a41251044a1054814824a20890520920060d100e00c083020b80804240816000815400e10007800910a8006208121040911304240222c020488080a9100e05020c05205080424800981024407044829028091480c01300e089001300451ad2060081818105c01150a4004c100a40804241950288070020582304c014814048a4000f0080424081600222c4c1091cd0220382200a1302048866816b64089821244029105120800982014828106260848044580409144038140830148142010920026040910204848006229d02748810148240140c00a0a348808c381000141000508010600040c),
  (0x62992633262b0d15301a0a1808080808080ff, 0x902220225427480a1fc008c0e0060098112a00405802ca4210320200c81f90006c84000f0097046c001a0c01302442880424800980081513e00e0060de6081f21400c03a002054c411204a832022a01b280195400483444038032a04082e009430000f00804240c948044a80165220060c2060627c0193c40c9a6041286020109032520112a005948a008b300a20804240102a0202c40031008234040580417002442808234003c009430100848020544d302f3040f88a06001882048410244032520112a00405802ca4400c189f0064f1032698104a1808042410064040b0020489cf002cf8012fc00b9d007cc023c68119ba00b1e0454e813b6400014124d90103f041a440800141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21690000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x62992633262b0e13301a0a1808080808080ff, 0x1e4881e2488f90a003f0400e02ad220207238628aa3e42800fc100380aa28a2b11515d220805b04144851c68110081371a04497047003442051150055180510040580842a00409a201c1315048c0e0445456211280950a08c8a00409a201c0082e000c0b000f03c150331504a4d806910402d820e380461c0330d01980415a40c007015400e1000781100e00fc1005a053401a12441457024cd50141c215149156740844038348180a4448d220205a0500c0d02060a8807000409b8d02204058800624c6217c91022060af054097a0443f041a4404674080ee085cd02331c050842a442250105c0003c00303404215228aa23b0291591487e08228a2ba44100b60844038002855c68118e0a881016023229003848006246070000781315040c88206409222a2b1089408c8a0254281220c0102688070020b800302c003c08844a0101620018820484102444422518051154115070854524549f0064b8235b20433a00a201c0840d003428010162282aba44040b40a4454542d8201191460105081828080b0a340ad2240690241081a00e02a0c8824003100204dc68118e0a8900a4080425100e08006200409a37042190240140c00a0a23260109302d2204064500322401910200141000508010600040c),
  (0x62992633462a8d15301a0a1808080808080ff, 0x1b6400),
  (0x62992633462a8e13301a0a1808080808080ff, 0x200d00405423c0aa082a10013004054001e0510510250c040212080340205800204cc028810244004098200d1000c45ba00d95016ba2031d1419aa02ed900005050b6408a698007e08212605a440400141000508010600040c),
  (0x62992633462b0d13301a0a1808080808080ff, 0x1b6400),
  (0x62992633464a4d15301a0a1808080808080ff, 0x44302),
  (0x62992633464a4e13301a0a1808080808080ff, 0x44302),
  (0x62992633464c4d0d301a0a1808080808080ff, 0x142a806083102a80308500a05448464601150c280d20444001e07c0a0760512b0a894004c0104880282c158480542806b08008244042e00fc10430d001820c003c09c2204e0300c240c158480ac140505201804c041220a0a4030098022b080098020910505201804c8009802091004069408301006880062400e10007801414806013010488282900c026008ac0104880203410068f1140f8821600188204841024404216200188204844004c010488210b1000c44004c08122002034d381148e0ca8106005048028142710306112040c0d200c8a3103004563c07000c1060a0a4000f008e606a04180080d20026040911e2281f1102a858209c40c18448103034803228c40c01158f01c003041828290003c023981a81060020348009810244788a07c440ac1018609046cd00566813ba4009c202304a0182420c120200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x62992633464c4e0b301a0a1808080808080ff, 0x1001300d81406013050520803a008064001e05044508240cc02884004c0040584644c10068c022c430d02822a1080a46014400506b301a00141a4004c2ad015748102b407103037c030640190c001af8060ce110270180e1202f8140d70505a7022f24097900ccad0148240c120580160a285820815408009806c0a4202901804c14148a088a10481a822a1088d00601305052239283c381100c134222502d0440d814cc06828502a70180b3409d92044e10201b049080a406013050521001301006823981836050282900991406c8110481980510018260803420026105120473030160a2858201b04840aa00217020a241001300d814840520300982829141114001e0104818803a001016800620360501804c14148200e8020190007814111420903300a200202c0d8140601305052282228003c0209035045401b0280c0260a0a4472507870228289000c130401a00202d000c40141400a0601b0280c0260a0a4100740100c8003c0a088a10481980510028284004c00b05142c1040aa04004c036052101480c0260a0a45044508240d4115084468030098282911c941e1c0880609a111281682206c0a66034142815380c059a04ec9022708100d8248405203009828290800980803411cc0c1b0281414804c8a0364088240cc028800c130401a100130828902398180b05142c100d82420550010b81051208009806c0a4202901804c14148a088a000f008240c401d08444a05a0881b029980d050a054e03016681247303d92044e1022183800d8248405220a2401804c141484004c00a06005051000c42014810084b301a00141a10303048162111281682206c0a6603400202d9c0c123981d04c42701402350b0f450ea501774800ba40850a054e030218381148e10601303041a391820d806801c2000f00200d01414806c0a03009828290003c02090338482142c1082890201480401a005050010160140c2cd0260018820484102444721841b00cc001a209030481601820c141480803402019005030080640080b4203808042404160020914e101282604e128000141000508010600040c),
  (0x6299263386298d15301a0a1808080808080ff, 0x124404),
  (0x6299263386298e13301a0a1808080808080ff, 0x124404)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x62992633862a8b15301a0a1808080808080ff, 0x1a408800954300a21271132e405db04065a2021ca0b140e0ae088306a0038228095060c089022448105c1960c09515006054005828044585020c61032006815f4081d20605104502902804054f214001045a041d1200c8a208a0882a00680c012a860144200261568132e40534911820b807704269a033498198609a340d3a44089220a1a601f3c0831e14101a03162280058282322205a811028880822c09148018130882a002550c02880c4110040a8120d0198285020c478184068140102a3240be11122488286041604170281060302a0800981105200d028d900f6820734903e910224d808a2c0834503a8106040c0c181500a40a781c0240e08e1e0020f0307e08031540c1a8020550122c0983404206060c0a8020b809980f9e041cb060478505a982366405d2220400310c340c09148048850660a040c0c148140202a281060d34060405490382306883c0e0164700d20603878034888048b0260d0106054000780220a45020c02442806815000c44004c20026002054181500c411100a4080424040540417002541940830220a801a03004aa180510800980c0890424480822c188224807451045002550c028804834025418105c1000c4001e01a281cc082c20606d2060510c11834040411680183060540080a8082e0a6282d9141288228c1a204004c0040a880424938294045440031000780402120202a0520513704202428012126103200822c09148201090040a94083069823cb22018609b4888184450012121a608e408912e0250fc10011160d054b000c42010920026002055e82812c4504b901540830024240202a478504b7042181500c411020488102c0012a85020c690301830255c110f2140306a003822818112044890104580255080098f0940cb90161ca0a095068107400d018120d00910a5020c4b90141902d9c141ea088b5244404848041168f03080d02802055844489220a181059408319206801a050040ab088914411460d10304a8182450604165020c0090a004848f4811f214019205f481801481480062020b80007804021208430020580210a0220a45020c00909004850024245020c5a0a149340e48b0260d10306808302a0082e0801c2000f00048500910a20109042180102c00102acf020c7850406815000c410242081222b8281a440400141000508010600040c),
  (0x62992633862b0b13301a0a1808080808080ff, 0x23c0c20411a4004c0421800204c220a801a030812221268001816001e004218040c1402c1400c0b025428441500340610242020b801220d220e001a0300409a12680003c024581062500312056930151414752047a82235c1110202c4003123c2824b9031030500b0500302c0950a041700244184414803406800620812104415109340001e0122c083128018902b4980a8a0a3a9023d4111ae088e91041408311e0c1048830111500680c20488800624003100204d1e1412dc10c24d000078040a220c0a8062088210a008122040b04003100680d1e061f214069120008234108608006200409a6604b1b0250a40c46e08612640a0418012120090a019054040588006208121288a28692235141469104004851000c400813784a07a9023d4111ea048860540310444029008428020488804255d101ae0a0d64c0212605a440800141000508010600040c),
  (0x629926338648ce15301a0a1808080808080ff, 0xc922408181a00188920c89006410288980510038221024401041802054120680902c306a010512065a0332981d7050240191041c04105410288807045000c41024401041802054012a84004c4003101a80c0d40600954300a2100130204881024226e0849a606c1a20840700045a0182c00410617a04a0a24100130c1a809214419680cca606c02882a981c80320409100410600815062050240d0188240081520026040910828902051100e08880520402122010904816031048028180141430e80183404402120842830e042086810430200141000508010600040c),
  (0x6299263386494d15301a0a1808080808080ff, 0x1a820),
  (0x6299263386494e13301a0a1808080808080ff, 0x68034021224206068e2a08fc0845e8421f820849824203803324003c06801c20481a03320810860014144203800204d2f401f2900d74406ca603553018e8a0d14c0c1220c04148800620812125a809e428000141000508010600040c),
  (0x62992633864a4b15301a0a1808080808080ff, 0x44302),
  (0x62992633864c4a8e301a0a1808080808080ff, 0xa1408),
  (0x62992633864c4b0d301a0a1808080808080ff, 0x12a404)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25830000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x629926338688cd15301a0a1808080808080ff, 0x140830800981024440031008288028245020c2002600504808068900640245204091004106008157c80445e8421f42020511306808210a0a9a090140a6681403e0c0e3a00d00680bd0843e840c1a0220511100a40210a040212b3202b6e007a50232f4010fc102bd00537042d381155a04cb9016086810430200141000508010600040c),
  (0x629926338688ce13301a0a1808080808080ff, 0x1a820),
  (0x6299263386894d13301a0a1808080808080ff, 0x780b0048c90aa0c8a9882300a2130190206068ea80d84a15c05080d502801c240031040909453058ea80881220007819c441dd2004b5803c45032f401ce0a0f94806c680b5d101b2980d54c063a2820410ad6204cad0168a607e428000141000508010600040c),
  (0x62992633868a4b13301a0a1808080808080ff, 0x44302),
  (0x62992633868c498e301a0a1808080808080ff, 0xa1408),
  (0x62992633868c4b0b301a0a1808080808080ff, 0x80b2002618051020488800625705060018801016e8888a8b022ab0081582468c88d5c016aa209e82819b802d948164e80be5201b2980a002600202d000c4040344a0380085c0003c008430050541301a014822060150421400202cc020aa088a744446aa220a041882152050540148900c14800c1304214200189000c40080b34e044409100381a0160c4a8282381c2015580522400f01844148141500a4110305200304c1085000a0d40031040908800988f410a81060048480242882152050540182900806880062200260409100141a012124003100202d1e8218f030842180082c004122e8068d04451301a00590680062081213b0123411140c4140300a804850800984f410f46047a2222141500a411100a40210a004122201096ad0074680b55300952044a901282604e128000141000508010600040c),
  (0x62992a1b262b0e15301a0a1808080808080ff, 0x438324020548009861608711200070440d9028e4a083640904151a82890202c18005b888100f802414500245201b2040910a4fc00fa0a051e81374405e220262832412215c440801c11542092e0a0aa9303e220820a28185820c0414e224020a241859000685001c1138101a00990206886020a6a0a25ad0211c14994984010160c002dc44084145020a2401e210091480488503e4001f01138104a222420c82aac881c44040b22430a05388880155124144801644aad080d68400688902e180082340102aa047003e0087a207100e0e220830b04388881c40c06020a180058e280f400d010305180a40208d009068048850604188012950814e2208440380020540d11204170004aa1086245481750985a082a1051200d902034285023801b20411506410540241a03020c0910aad030d59100c002d1e141eb2004e00903020c0910a8e4a083e0087a207100e06164040132040d1001426c2224182098105c00914806889004aa108690c04148f0a08ee08742613d6400414482082a00d0a00f80206c81401321c080cc04144206418005802055c44080202c20026080129444c0e220205912185028c0414e206071102008234600160202c00a06005051000c48e4a0836408120d1004c8702032a4c0dad021c4408070a420a241041500f80206c810241a0122140f80854981b0a2101c290828904105403e008811480d9020483400a0a012215380240c0834a0a808012816814419147110103020c02828080320f440e201c008160040914003104040d383009c0a003e082407012030200141000508010600040c),
  (0x62992a1b462a8e15301a0a1808080808080ff, 0x1b820),
  (0x62992a1b462b0d15301a0a1808080808080ff, 0x11c05c851200f106c2224659101c7400e1a02a22222522210351120144800625381152911081a887014448051200188148480ec04480c107604a81a180ec0418084a40608148180141200a0513f003e6401cba00a5f0052e813e2405eb2000764003b0412038090181064500322401910200141000508010600040c),
  (0x62992a1b462b0e13301a0a1808080808080ff, 0x29302),
  (0x62992a1b464a4e15301a0a1808080808080ff, 0x4150020890444a18091018428b620280a0a032a40c04900ca90301240222440415002089381a0035841e4a01ca520e50d07284922d303b4242a5c8212a490e06800d610301210308489740990160400312d880a17808800620808193f00364300b214005e082407012030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23805000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x62992a1b464c4e0d301a0a1808080808080ff, 0x1004c800a0b00406900131a4289a4a0ad2205008245242a0616087068464854083a10616080610a2910288120ad2144a04863c8502974099608238501278a0168485160520545408012801158960824b00901804c25b0361608301051026a0820a80bc800564082b2801414802091640b24020343530349a0cb0b04180828812180803440031124190e120201c09200260020343530349a0cb0b04180830c04144090c3848234851348814020914b02809702b2c1044a9244b0411026a018424020910401a200188c281441d08384821c24201ac200c214204861c2820920c8040320045600702480098020910040686a606934196160838504180830c04144090c00a06005051000c4101034b0c0258280e16007094005e082407012030200141000508010600040c),
  (0x62992a1b86298e15301a0a1808080808080ff, 0x1b820),
  (0x62992a1b862b0b15301a0a1808080808080ff, 0x11459ad101c4410f1240f88a07a8502e06023000b54038240289c40c0c224405444808a2c10860040b0070520330501c1480cc1405444a40288840c80228b042180102c0188223000b0040a83b02187409e22047110400485080098101037483000680c1d102e2060480b004040d000c46bc00a7e007cc803e2405eb400759001ad0201d9000e8a0076082407012030200141000508010600040c),
  (0x62992a1b86494e15301a0a1808080808080ff, 0x251a0b58880e8144d603012e81297208f8140ce1416b1008178200c40a05c0a031048e0288b4282cb540248a082470206a8129700f94901580c016c81896c0c2b220161500bc1005640985900529152004a062050310481206815c8184e48007024c2c8016c81c2038021224038228e1a086b08185820042c8802645a2412d1209004c8900a240031240580120580c4120424480a24480098490642082a02e050600160902c05640985900c2c100d610010b2240581004c8008157892063c2820382208428042181c0d016850560244048160070441085008430042140070452812453a04da9016a01c0038220b824180058212240516008430048162386821701802164480b00100c8974094b90404e48031048800980140c00a0a240609d02c1e0260081a22d0a0aa520b4b9040b4c0ab018158044701444805104040d000c402085010522407012030200141000508010600040c),
  (0x62992a1b8688ce15301a0a1808080808080ff, 0x1a820),
  (0x62992a1b86894d15301a0a1808080808080ff, 0xaa0a28201a002054c048892282790a02a4049520144c44405444aa11800181a4c4442068603324015112068900340a1a70229b8112a0aa8201a00205415112602484212a1c0d00c048892282790a02a4049520140c4140340a10013081a880843004214200188028244dc10f890164070120304901810345001a2100d10200141000508010600040c),
  (0x62992a1b86894e13301a0a1808080808080ff, 0x1a820),
  (0x62992a1b868a4b15301a0a1808080808080ff, 0x20026016a10602906144820026006814c28900ec085003401224410850020a801044bc4903e2281f3200f91800048489b821f1202d90c02c85001d9000e8a0076082407012030200141000508010600040c),
  (0x62992a1b868c4a8e301a0a1808080808080ff, 0x1e820),
  (0x62992a1b868c4b0d301a0a1808080808080ff, 0x11c54168d08982a81c7801202c0f1140d990144ea06c04909215038504101151000c4040340090a004848db8014fc00c7a084282a11e061f1a00b4e047c480ae160070940076400210c0041600e8a0076082407012030200141000508010600040c),
  (0x62992a2b262a8e15301a0a1808080808080ff, 0x29302),
  (0x62992a2b262b0d15301a0a1808080808080ff, 0x29302),
  (0x62992a2b262b0e13301a0a1808080808080ff, 0xe20285001508342816c042010b05a05104151c40140b2147110400204c2b02b50148424a82800a841a069c054280a4212541400542010b0421508342804058801a200409a201c1181c0a8442020b800078041a1400c0b00409a201c1c405042064784a048042c4021600a150411a38882140314880704403800204d181c02004a106850080b1000c4e825071014185840c24a020d0a0590a08042ca021250148399046e280b61605b0982c00d1232141c40500b60205a0508042dc4050880702103208042d000c4f0940a082a08d22a2b10b8c0e005b0108042c1681441054100250080b0800982004a381a002c8301681420d0a5550155c050ae40973208ab80a03f041c4410616083010502c851c44040c8820640908340c202881010544038200188010262dc1094e094320480281801414799005cc8131930084981064500322401910200141000508010600040c),
  (0x62992a2b462a8d15301a0a1808080808080ff, 0x29302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25065000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x62992a2b462a8e13301a0a1808080808080ff, 0x1000c40081351005010245003440c0a42e80a3382829f8015d204c24890302908009808034000f000204d092240c0a40401a00204d000c4849824e4483801914404460244106818405102020a08034004098200d004054d9204ce448288028028280140c0ee0867a2031d1419c98007e08212605c440400141000508010600040c),
  (0x62992a2b462b0d13301a0a1808080808080ff, 0x388808808a80a41402441bc2502948885a4054781878680b1b061008134791072c880b4c0980062400d1200188003c00a424400d1029090bc80884982711010290500281401412400d1200188003c00208d0401a2370431e0618d830820580102451e141db200cf4406782822020ada204f59002726010930200141000508010600040c),
  (0x62992a2b464a4d15301a0a1808080808080ff, 0xa2182400e1040390c04888c26008488822244184600c224000f0180920195200ca9030124022244041500208906e884210b01112200a1306118030890003c00208930124180830c6a114bc048610916a812e02845ac040561220018802824a7202b1a84580830420a44bc04ad60202b090184240141204216080128003c00c230061090222c0028240803401044802054c04845aa04c0031040414202885aa04d39017c8c00e06805aa04d39017c8c00c2c100d61027e007c85001f82000141000508010600040c),
  (0x62992a2b464a4e13301a0a1808080808080ff, 0x47250483445c04c00489106118000780c04900ca900654818092009122020a8010449c0d001ac2033901902290250c00181600952000f0080128091241010500a060200d004112008134003129a80a5f801f2900cf4406ca603353018e8a0c94c0fc85001f82000141000508010600040c),
  (0x62992a2b464c4d0d301a0a1808080808080ff, 0x5428028150200d10c3400d41430e84182428808a82010b430c0a00990c04140c2240050588042c0101a05428028150200d10c3400d41430e84182428800980ac240560a20060c141482010b004068150a0034260842c050520022b018428861a006109000780342220842c100251001300101a61d086691021868018448ed2007290101804c15860008ac194894cb442b340949c0c91e8843f041b1409a7202d28090282901006880062400e1062a175a40461d080d0889c05084289060248061090210b1000c44004c0161601804c1844808034004560c240c184240842c400311001300101a0141200a05200688080640803400a050200d00101a020b0010488350900a8609e0a0528051270339a408a50120610900504818428861a0000f0294029920d001a150500a82829065223a006800406a3c8831e1410fc1024d126186059a440c9224430d02801a00101a3291187e08294048184240a0a400456005048184280209106118166812c3a100d61030b040350900a8609e0a0528051270339a408a50120610900504818428861a0000f0294029920d001a150500a82829065223a006800406a3c8831e1410fc1024d126186059a440c9224430d02801a00101a3291187e08294048184240a0a400456005048184280209106118166812c3a100d610284841c2820e160070a04284a0142410a120200141000508010600040c),
  (0x62992a2b464c4e0b301a0a1808080808080ff, 0xf81408d0c08348304da04a0982050521968232d301a4d0206112218680c04184004c301221001300412208034385020240b0184246020c594817c26002530706c12010580082440d91006c8205052200188cb811b4a02b8481082428408a460244012540085c00d8240a0a4580a9408244c1a51f01600610a218681c04c0001e004816200189403508405203009808244408a406c12050520007801205880062200261970236940561d0838481035840184242090a30b04081148c0488024a8010b801b04814148b0152810489834a3e02c00c214430d0380980003c00902c400312806a1080a406013010488811480d8240a0a4000f00240b1000c44004c32e046d280ac3a107090238484035840184242090a38504200188412062090a00a06180830800980140c2002600202cb34031a1813c902780190e140860244104818405102020af1a00c94c0dc2c00e128000141000508010600040c),
  (0x62992a2b86298d15301a0a1808080808080ff, 0x29302),
  (0x62992a2b86298e13301a0a1808080808080ff, 0x1c4480920e00bd00c578072d5000c0a802058007844c2c1001e09042180102c010850801a2400310007802020a02222011122ce802e7401aaa02cf44063a282e6409b2a02cb4c0212605c440400141000508010600040c),
  (0x62992a2b862a8b15301a0a1808080808080ff, 0x29302),
  (0x62992a2b862b0b13301a0a1808080808080ff, 0x1e6401)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26190000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def b15 : List (Nat × Nat) := [
  (0x62992a2b8648ce15301a0a1808080808080ff, 0xed200668301b50200d406f1240a8c222a01c0402160902c020190240d01881450148062050240d0800984dc10bca04547020a38208407000e08947400a380850d01080722083802028849064102291858202020a6020c30105124190c04144004c080a20801295e041ae0a01008580503012068f1044900858405100102a0903400a0a0240b1d401541054042488405100102a840700350183102812068008b40305800505018824f1240f88a06b00c0662136d40828ca0140520a30280141420e8814641083a0211d0100e04907440a300a0180d5601808042c120581010500a060240d00ba0709034562011c0d01004c860244080a20108d00d406008b403058005050188248407000e08aa01c0402160902c200260240d00381201c112483231419003822008154203801a80d004c8ac40228e0403102812068008b4030580310496c4059230228e80147010a1a02100e44107004051104284800620481603104802818b106490085880128028280902c06209200188201c8101440040abc4903e22811091100e088210a0108608006201041a086810430200141000508010600040c),
  (0x62992a2b86494d15301a0a1808080808080ff, 0x1a820),
  (0x62992a2b86494e13301a0a1808080808080ff, 0x24302),
  (0x62992a2b864a4b15301a0a1808080808080ff, 0x90a0048481f820f1240b81a0141540212223020b2905209940d9c1416020c10085ba4181e0380521813010508144c0102a841d000d0289940d442066020c10085ba4180c0414801c27c8207a51000a44805222000f0185121e2481f1140b5a045858200b50412a85a00260100c840094f9040884a80282c02122250148788a07a5100c2890f3200b01243cc403e2281f3100f88a054a81649a07d222411681c0680ca34494004c400e120060c1514826d0193281943405f2081f1240f48303c4502a540b24d03e911208b40e0340651a24c20c920060c081260a8a413680c9940ca1a02f9040f89207a4181e2281f320087e0808144c0102a01a0528d1258b407580c080183290c09434042d303205130045a02a290035482ed00c74c0585121e2481b5202fc0a07a4180d68116160806e8843a642d4a11ae500570c03b4801d20c001a0370130143404151480a89408072200708402162004a13285180831580c020513084888020540812684192400c1980830c04140081551081b808a1804586020c00b05288429920e0f1140a6e0869c80b4ca046020a050580310480a44805222000f003724002c1820452301060310480812601a05400310801280102a4004c280a4042444c04900a4095403820060c0340610854100858282c0148121091130124140520800982004a798807c45036a40559a04a4e0a6b480893a21a200b30a2818512081aa06020c00b0520842c03406008b4400c1b241c0148120640b3010609940c0102af1240d32810140d1e2281a720285058014888003c04dc10b010500485002424f230018681ab018015148ac04202912040c0ca41485208530106180829e2481f11409868182a2915a40412d81780e018083040216e026029052148214e06806024200d02a0070814812001e009542d80921003848018330106031048024242004a40031040414202880121400909016a08011684004c10025014888c2890e90603010508042c0a44805222000f03a510085c1340d09084a8042444a0212e9060570502b0180d58110dc9002c58185821f2081f1240f88a07cc803d20c02010b02912000781d20c02010b02912000780800982004a5a9017e4103e2481f114096e0854e812c04186020a062090100c8024240121479180002054408a400c0d05452180830c04140121203205831029580c0801c210085800780400948006208082840510141600a409042180210a0024280121202d410022d0800982004a02911185121d20c06020a100858148900a444001e074a2010b82681a121095008488940425d20c0ae0a0560301ab0221b920058b030b043e4103e2481f1140f99007a41804021605224000f03a41804021605224000f010013040094b5202fc8207c4903e22812dc10a9d02580830c04140c4120201900484802428f23000040a8811480181a0a8a430106180828024240640b062052b0181003842010b000f0080129000c410105080a20282c01481208430010448082a1e428000141000508010600040c),
  (0x62992a2b864c4a8e301a0a1808080808080ff, 0x26302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26190000 in
private theorem ok15 : ∀ p ∈ b15.map Prod.fst, Impossible p :=
  of_valid b15 (by decide +kernel)

private def b16 : List (Nat × Nat) := [
  (0x62992a2b864c4b0d301a0a1808080808080ff, 0x9580e402160c412062050022b01a82801e05102290310481482205224010b83b41000c1060080d200260022b040094a5602400c1942681000c430903780b01478110c340001e0088898801280101a4004c748a05a3423f028168a289008588012891459a444243070032aa093449800620655401f045508a02c45005208ab00c058551e0228569100c240d1c541b5202acd027b48015a404111131002500203480098f1140b8e801a3422d1c118c068420290310481482206013400311001319805884052400e120060c0c106008ac18481831049000c44004c00406bc480b6a4056020a05a2a41122d00384801830304182a29018814ac0605601802a0d01881405034010b8029044402168006200505980829980c80a411420292007090030606083004560c240c188248006210085802035e2481f1140b012420018840216050340201908042c0101af1240f88a07c4183e24412010b02912014888003c08f0a087e0823c0c21415093015740a444e8162702b602482002600282d5a40469d00b46847a0582d14510fc1056030380981c04503090365032600991003068e0a4c30d000078022226cb024a5e0254e81240a260ac14420290811490038480183054520c240d580c0060135a901431049000c40fc10065542b0181c04c0309034780a4308b10c340001e008889b24890978090601340031238a82d1c118c2a8da901566813da400ad2027c0a072868295b000601376820146a12d19112c45010c89814889000c420513000f03e05039055169c1087e083808a11e82124aa89002500282d00306060833055403f041580c0e0260701140bd043da0804004c400e120060c18824008ac400310c240d580c006013789016d480ac04140a0a80520880824404160f124090025348542a7409d3014a9c0a690a2b980680d414062053d48021415005034430c10182889e821a5282f6a003b4800da82006083400c183f041080e0801c2400c1a001884009400a0b01058008244c0414012140090920018840216050340090a0100c8402160080d789207c4503e20c1f1220900858148c00a44805222000f023c2821f8208f030842180082c01085011113100250210a0041220080d200263c4502a10185090878d005a7022e160070a04284a0142410a120200141000508010600040c),
  (0x62992a2b8688cd15301a0a1808080808080ff, 0x40390202888006208072040511000c40843004214137202a9509b3202d5901553210199200cc840244a005049000c40208326e086086810430200141000508010600040c),
  (0x62992a2b8688ce13301a0a1808080808080ff, 0x1a820),
  (0x62992a2b86894d13301a0a1808080808080ff, 0x24302),
  (0x62992a2b868a4b13301a0a1808080808080ff, 0x201a1480b040094001e00291200680c10860012120201a00822401026a9902c00312aa4092d501001e00291200680d000c4aa902791801c0d016b401ce0a0f94806a680b3d101b2980cb4c063a2822020ad5204d8d0164a607e428000141000508010600040c),
  (0x62992a2b868c498e301a0a1808080808080ff, 0x28560818828a9182400d10182919c14113581800f000404d000c40a4a00524402d0499c141831820b02a00c20c0242a800624003100404d2f40197280039088282a01482208428010488082c1ab401b5a00d4d0167c2031e141101056a5026c680b2e3008318130504182810c140400141000508010600040c),
  (0x62992a2b868c4b0b301a0a1808080808080ff, 0x1e3401),
  (0x62992a33262a4e15301a0a1808080808080ff, 0x816004091020488082a00411207c10381201c0810e040400141000508010600040c),
  (0x62992a33462a4d15301a0a1808080808080ff, 0x20a8010448322401910200141000508010600040c),
  (0x62992a33462a4e13301a0a1808080808080ff, 0x40b0020488102440415002089474c063a283093020f410381201c0810e040400141000508010600040c),
  (0x62992a338628ce15301a0a1808080808080ff, 0x1b820),
  (0x62992a3386294d15301a0a1808080808080ff, 0xd102),
  (0x62992a3386294e13301a0a1808080808080ff, 0x22836603840204c04506800622b80a505140a2428ce0a0eb4807d0503ac281616082b90265a600ae4097004820026080128604148006202441831204189400c4880624803124002818014146781044e817e00c053a048350281220d000c4020850105223a6031d14184981381201c0810e040400141000508010600040c),
  (0x62992a33862a4b15301a0a1808080808080ff, 0x1c140)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23580000 in
private theorem ok16 : ∀ p ∈ b16.map Prod.fst, Impossible p :=
  of_valid b16 (by decide +kernel)

private def b17 : List (Nat × Nat) := [
  (0x62992a4b262b0b15301a0a1808080808080ff, 0x3425820d11204170301050007804009410109280a2040424400940202c0f440cc05082d3028805240031140510600160c013049120020540405809222020b82041d1100e0041700481a308890c04140202c0401923c282082e00202c280a20c040c0340a04170280a2080128040581e881c20a90c05082d30288052400313c8501020e80903400d018120d00d11288070020b80200c8a02883000b0040a9cb02387409e220430105180830100640202c01016002054e581194981880a4040424040580095400c09824890040580081508084a0060d181c08c150471507c8501100e08805206540b889011d14106889301240105c0c0414001e0280a20240d0034060483403444b0e813c4408c2224301050080b03d1031698106540a201c0202120803202058010245d6400e2208009092ac8081f82000141000508010600040c),
  (0x62992a4b462a8b15301a0a1808080808080ff, 0x4004c44838026a101b02401a030401a388881440c0a2022291542241c0c28a080062200260080a803406092246590221044ce041230103280a21001301006801a05799007d0502e4c11b41504483800604c10068801a2400c180822c003c00803406c09278282040545014418005a241c0124480803400c098248900340680062400310c002ca0288a5112b0a280d902512488e2240528a85cd023000c43000b280a229444ac2c80614501b204a24911c4480a5150b0b041809214404408034010150200d00102a4dc10e4c0a72c8114e80549c14d3809426a1069303a7202810150200d01244801813010150200d00102ac9a04e5902180830120640202a06c0929444a16418a501380d0298582016418044a8000f0126912a1a803640919044900130192a0a501380d02800780c28a072608a91462d0541c44804ba04d390172c8114e02509a84301060322101902849a0c80c09a00188400944004c2002600205529303b01813012404052020212e220852809c06814c2c100b20c022540007809348950d401b2048c8225c4480c195085906322542a001a94981d2a09543031e64014dc10b9304548a31682a01010900d0180604c003c0a505286c09288109000c44004c25d0269c80b96408a7012f1104026a10c04180c88400909004851d6400e2202064500322401910200141000508010600040c),
  (0x62992a4b462b0b13301a0a1808080808080ff, 0x424980200d0c041404883400310080b09e809a1a8286c0a2d260080098b01c00520a2241c003406001e0004098200d00405880062252221c9123e4280e224001046a72602e68118d91005b020290311b8218499030106040425c44108907000d01800780040580081340031129110e48918d91005b020290311b821f21407112000823509320101097110418083002424012147590032c8110930200141000508010600040c),
  (0x62992a4b464a4b15301a0a1808080808080ff, 0x24302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok17 : ∀ p ∈ b17.map Prod.fst, Impossible p :=
  of_valid b17 (by decide +kernel)

private def b18 : List (Nat × Nat) := [
  (0x62992a4b464c4a8e301a0a1808080808080ff, 0x408a4001e0200260200d008064928a8e4c4263091093c0949a84d360144e607e11100fc804612803f041184c070340640d24c0508a01580803400909a30980e068049a84f8444210149000c4860e0580b00c002c60284c80e4d90892c03806028430103000f01402b0e0680500ac180a10085c0800980c2300401a0100c80c0268c2600300980484d184c00601306118030890908e0024a8580b02c02a0e381051510288a8242235901c930142280562c02a04160680183000f03c302326303c082c701a840780c5c861eca00580b01c2024e068084052400c181820ca01585000d180a10085c0800980c230009098200d00c144b0160180058c0509901c9b2112580700c050860206001e0280560308c010068040320300981820c5c8613000b000f008114820aa001e0300709014a146c824500ac0401a0100c80c026060836607041804c003c080062009098b90c260206b016038e043020b0a2a2051150280560200d002426040326905440484c908e060650430611402b1000c4501444b054390d029b409ec240030418b90c202426a002a121a94994490c3048e0a8f41a04bd043d9400b016038404b303820c14406013400310100c80242661350198c0dc7020e1012b00a878604630941981c1515010828881804c003c0040320305120018803c0649e0486708009224049508c260381a0182900c10900121340031080128800984004c0080a98212020290101090401a018288184240c2140300984042402426010150401a018288160280b08407908182820c140860a020585002c2401610200141000508010600040c),
  (0x62992a4b86298b15301a0a1808080808080ff, 0x95400d01900131d6080e22400114181554a082e006a8101142bac101d288021642102292341c20891220452580c098083080098c906406e093888200f02401a032545241aa040450aeb04006240bc45039c14103a84004aa0801288009801a0500d01bac101c4480e206001141a00189d6080e2240102898105c0089122045240031008a0dd60800c41120026008a15e228103a8430106004848024288d052804aa140510900e850d1002e88c0680d1a0e1e1340f00320c002ca028804834200263382820750806a8101142808a0df4081ca07028f801c0d00a1a20022832545463a283c40c0e220802e88cc002dc40c0a220a381a014344004506012140090938cc03c2e010dd10b0f80051604a1a020c0a8000f000485002424616080090a00484810860eb0400620880c0c80910a0228500b060030348009808430009092c0580a1a0250c0928602ba4181560c0ab02230b020210c00102a8f0a080d02a00188044440222401112004848024280121201112002055f02810c0a8062088210a008122040b042089880128800980121220026002055f028178c08ca4c0fe0122f08910c0a806208840520108500409108084bac801c440400141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok18 : ∀ p ∈ b18.map Prod.fst, Impossible p :=
  of_valid b18 (by decide +kernel)

private def b19 : List (Nat × Nat) := [
  (0x62992a4b86494b15301a0a1808080808080ff, 0xf81408d4c0af060178104b018228622143030b50185202c2903201e808074485000d4013220060c0a44480264400c18068143992178488adc02437240c2c10a5302b81a0290e0a97409f814084244ac06088009850144580e001aa8008126008150141a200188291175cc089e6047c85001f8201e8888e6444c002ca181200954280a201122c81a2804a83286808085900f40401a03004aa0c002d20116e0064290e02c0700a1a0206883000f0012a0c0340600954301220c002c0102a9e880cf0505f1022a02882004a30106200708400944004c20026002054c04901014808084943110a18184045410229208d08a40587034030121290e0bf0281084894f05056e0129740980183280a20c0508188248006208084900131603806020c301052d0249601146020a580c12682a20a44401a0503540a0099005122da00c8144881024d003060c412020193e1023f0111c3a04c20c92c0608a02882dc1088084900131603806020c009090048500806449c14d60112c0700c2c080160a2022a1808280a44401a050808480485008064008154003100821404148301425690106a605580c03000b01141a4022c4009402164004aa20060d080e06020a1800580a0d004506012140040a8100c80f50001a0503540be050235302bc1805e04100859160304602444f44067828348b0400c0d01d12006815004c808489411d018083002c144807404244a08e80c04180160a0090a004848f28116140a5298152e8131c34180183400d1100130a0288801a2004aa180830c04140160c029110030340340a80062200260048500102a0403201042808290003c010109042180210a00f40800141000508010600040c),
  (0x62992a4b8688cb15301a0a1808080808080ff, 0x310a920912804034010418048500102a500e4301052001880f4049e0a0d1981414890a188850c0c07e080100d0c04180121259081012291043044004c280a2041444a1a02084280040a90013020290084280808493704364300b214003d022086810430200141000508010600040c),
  (0x62992a4b86894b13301a0a1808080808080ff, 0x1c4418c040c0f40482360709a04ca607c04c0b01c0381a018091003406040340090a00484801026e0260381a000680d000c4cf020e705071e8031f4019e880c7c4066a6031d141020856390264a6060f40800141000508010600040c),
  (0x62a32633258a8e15301a0a1808080808080ff, 0x802a04011110084829088080581fa0080a060768133e4009620230e0803d8001e81000141000508010600040c),
  (0x62a32633458a8d15301a0a1808080808080ff, 0x13e400),
  (0x62a32633458a8e13301a0a1808080808080ff, 0x4015010084a00188010261fa00f84c07c2503354059f200604c0a588081ec000f20406a080350201a80800141000508010600040c),
  (0x62a3263385498e15301a0a1808080808080ff, 0x124404),
  (0x62a3263385898d15301a0a1808080808080ff, 0x124404),
  (0x62a3263385898e13301a0a1808080808080ff, 0x1a810),
  (0x62a32633858a8b15301a0a1808080808080ff, 0x802a040111200888805201085020109570506588081e81000141000508010600040c),
  (0x62a32633864b0a8e301a0a1808080808080ff, 0x1005408022220109042181005408022220148081222001880405833c0499d024bf00214818aac08cbd004af0220141817a04c950224a8081d81000141000508010600040c),
  (0x62a32633864b0b0d301a0a1808080808080ff, 0x12a404),
  (0x62a32633868b098e301a0a1808080808080ff, 0x4015010084a001880202697a00d8d017b4203e2301f11408050525680bd2300c11814950224a808003c060501072100390401c81000141000508010600040c),
  (0x62a32a1b458a8e15301a0a1808080808080ff, 0x12190100b03342930109702b02405811c5410d88404442a392822060af24026505140822c10068f201238209340249641045005231a094200d1440443010900e088c002c04054ca0a2d9041288089201440d42040031034091000c450013180a40222448022240150791014200d0038220d02420482a0018820206a620207b0003c811203809018106a080350201a80800141000508010600040c),
  (0x62a32a1b464b0e0d301a0a1808080808080ff, 0xf22000e04882c25f02815898186a0908ec22616106540a80406880129a810450985b82a002ae12171080288547250562606602902004a00e0480d0a00302a028a80144601024c0101a0442a400310100c8160480c2124003104040da8120301480144490054080222d418007b0003c811203809018105a0802d0201680800141000508010600040c),
  (0x62a32a1b85898e15301a0a1808080808080ff, 0x1a810),
  (0x62a32a1b86898e0d301a0a1808080808080ff, 0x1a820),
  (0x62a32a1b868b0a8e301a0a1808080808080ff, 0x37020080b1444c05040b005050c05200dc080202c5113014102c0141430148200a8100445e42813ac08837020080b1444c05040b005050c0520e082440150280099c100ce08848286400f0180a8909f801f2140c00313382830f4094114438201a8a8101c04841105382a01c15012014480062480b020018820206a2a0207a4003c2812038090181072100390401c81000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26550000 in
private theorem ok19 : ∀ p ∈ b19.map Prod.fst, Impossible p :=
  of_valid b19 (by decide +kernel)

private def b20 : List (Nat × Nat) := [
  (0x62a32a1b868b0b0d301a0a1808080808080ff, 0x40d102060a0e404081a2040c14188280403401016175042e0a8090160010160100d12014430b08009093342420511201212200a8100444202060522400505900444202060080d01016004848080688006227e004bf0029b8212bc088764003a2812038090181072100390401c81000141000508010600040c),
  (0x62a32a2b258a8e15301a0a1808080808080ff, 0xa1202),
  (0x62a32a2b458a8d15301a0a1808080808080ff, 0xa1202),
  (0x62a32a2b458a8e13301a0a1808080808080ff, 0x401500401a00204d4404460d0151681183408100680081308082bc2603e1281d8980604c0a988081ec000f20406a080350201a80800141000508010600040c),
  (0x62a32a2b464a8e0d301a0a1808080808080ff, 0x181509000c42004a40132238a831c34198a24d3181710680a1a0201c1100e0483c88018448001e00401a298c0a184484521380e0483d0800c8500c2124013218150944084c4182620d0030850003c0080340321108f4234c80401414032110200d002828401502008883c811080a4a2028102290007801006801414200a8288109000c410105080a203d8001e82000141000508010600040c),
  (0x62a32a2b464b0d0d301a0a1808080808080ff, 0x2006882028880062000f010044408064801a2400310007808022210105020190290915e400014125390103d8001e82000141000508010600040c),
  (0x62a32a2b464b0e0b301a0a1808080808080ff, 0x39280ac181467c00d3d004cf0221842433a089bd007c2603e128127c08d35017426061ec000f20405a0802d0201680800141000508010600040c),
  (0x62a32a2b85498e15301a0a1808080808080ff, 0xa1202),
  (0x62a32a2b85898d15301a0a1808080808080ff, 0xa1202),
  (0x62a32a2b85898e13301a0a1808080808080ff, 0x1a810),
  (0x62a32a2b858a8b15301a0a1808080808080ff, 0xa1202),
  (0x62a32a2b86498e0d301a0a1808080808080ff, 0xe450228c02a801a0c3c02c41a00780a248680003c041d0100e0890044403812801a240031018849243400d610000f010044412068ed400d33012b10095c14160d81f6240248290a1a022010b200a808012900306920a4384c0e48680a1a0260503000f00c2c042028810105011122b820b88160a220a07818031028014160160a062090240d00381202224042180210a0db8010141436a085a70226740900141000508010600040c),
  (0x62a32a2b864b0a8e301a0a1808080808080ff, 0xa2202),
  (0x62a32a2b864b0b0d301a0a1808080808080ff, 0xee1024009404093195c0240e0425380ac06010585140054206061010518580ac8d002530230b0810584900540108600403220088bb400bca4056bc0097e006dc803674016d41095e044ce8135e800af2000090929c8081e82000141000508010600040c),
  (0x62a32a2b86898d0d301a0a1808080808080ff, 0x14340420606801a2400c194340420606001e0080a2200188044440080d0201a1005404289001e09080a220018804444084300421433c04257015ab20254805031050028140141236e00537042d381100141000508010600040c),
  (0x62a32a2b86898e0b301a0a1808080808080ff, 0x1a820),
  (0x62a32a2b868a8a8e301a0a1808080808080ff, 0xa2202),
  (0x62a32a2b868a8b0d301a0a1808080808080ff, 0x40540080d029121c50441882850d01481b00c2d006160222b28000f00210a10034480062000f00100d14660530b080090a240d802068480062400c1a009906160222b2818584014890003c0084280201a0048502028810105105a40048494408410948200889005409f8012fc00a6e084af0221e82000141000508010600040c),
  (0x62a32a2b868b098e301a0a1808080808080ff, 0x200689000c4001e00201a100541000c4010135ad0065e80353405dd080f88c07c45022020a96a04d8d0175460182302a2a02072100390401c81000141000508010600040c),
  (0x62a32a2b868b0b0b301a0a1808080808080ff, 0x167401),
  (0x62a32a2b868c870d301a0a1808080808080ff, 0x1562050621211a8543d02166205319020ed026bc801564040e61014e8465681346a050c4140310a18140c188280a4120310920018884306540942a048a3c2832b40970981e10c08c65006320206214000f00210a00806810144080828c6c006321050054400310007802020a020320201a0048280101a21909084849005401086040111670504c68101e82000141000508010600040c),
  (0x62a32a33158a8e15301a0a1808080808080ff, 0x90302),
  (0x62a32a33258a4e15301a0a1808080808080ff, 0x311e03020a100858100b010064001e0510a42608483b421f2140d1085162248b31219404c20e281ad00b68088ea4020c4780c082840216001e07520124019168090001e05108508012808058800620fd005623416841041c50440381003c0003c0a2148040193622406041440548440382800a84021610303040190020555c14115a05da0222a1089680c005428400310100b11d141f21408bd024dc033f400559c1087f00299182402160614c20482880128014260600d0040a80704585303a214820088900541f0085102440401900205408058020a801044be080a9f8013da00a5e084050305e8111da04de9002d08080f81000141000508010600040c),
  (0x62a32a33262b0e0d301a0a1808080808080ff, 0x88302),
  (0x62a32a33454a4e15301a0a1808080808080ff, 0x168404),
  (0x62a32a33458a4d15301a0a1808080808080ff, 0x16624211128102444003110054010068020890444a0100b004150080340040a967043e60050c414076020082a00411208894658414310501d8080c40c00a09005029e24054fc00ced0052f0423b409bd2005a10103b2001d14000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26460000 in
private theorem ok20 : ∀ p ∈ b20.map Prod.fst, Impossible p :=
  of_valid b20 (by decide +kernel)

private def b21 : List (Nat × Nat) := [
  (0x62a32a33458a4e13301a0a1808080808080ff, 0x600d0401a039281b11204015001044a00188010266bc00ace087ca40395301f0940a5e0878a60181302b420206a080350201a80800141000508010600040c),
  (0x62a32a33462a8e0d301a0a1808080808080ff, 0x88302),
  (0x62a32a33462b0d0d301a0a1808080808080ff, 0x88302),
  (0x62a32a33462b0e0b301a0a1808080808080ff, 0x88302),
  (0x62a32a33464a4e0d301a0a1808080808080ff, 0x505800a0b081220050300101a0803402019288429b03805c0d0000f01005400505800a0b004068200d008064001e0200a828852017808a210a471504085a01846040111481418c2c04614069c2206e1402801a1b03801024410025378202ba8215d090ee048166813e8405dc28066148035840604146bc00a7e004082a19c1414f410b1e046708081781000141000508010600040c),
  (0x62a32a3385298e15301a0a1808080808080ff, 0x124404),
  (0x62a32a3385494e15301a0a1808080808080ff, 0x168404),
  (0x62a32a338588ce15301a0a1808080808080ff, 0x1a810),
  (0x62a32a3385894d15301a0a1808080808080ff, 0x85302),
  (0x62a32a3385894e13301a0a1808080808080ff, 0x1a810),
  (0x62a32a33858a4b15301a0a1808080808080ff, 0x4e8300290240c01a0160c481111024142060a0c40c050581005400242435a04d68300282c014812401500040abc480bea081f114080d02856a12003c0405092042a0290240c14801a0500d0184415060414401500090a0100b0204886a40a0601a0282c0a30245181418105018290024280402c400312d08081d900084280105403a2801d81000141000508010600040c),
  (0x62a32a3386298e0d301a0a1808080808080ff, 0x124404),
  (0x62a32a33862b0a8e301a0a1808080808080ff, 0x61404),
  (0x62a32a33862b0b0d301a0a1808080808080ff, 0x88302),
  (0x62a32a3386494e0d301a0a1808080808080ff, 0x114192e410120580c412780a1408a0d000c4ca980c70d052a604139103160838f000c58081ac2092304010b2000780953020c412400c18c01312440a09c8805640a801a01091208491670c06485102cc23a7220c391245184e9530209c8818b041c78001ac2080183081818c5808e388071940400c18025312440a09c88184a42801a003812f0940d60301c3404f380152981c00e1200188003c09006418580818ac0e1a02ac028184a213c142109120288900e04a801a11c541ac06056014007025400d00849138680800780f38015298189d02cc0828400940409300e04aa702210922c2981d620402e051588049022438680a408880846810303181051c681100344801830424888042c08064a002a400313d080b9c1214e490a6a484ce813d89002010b0620903102812068084890144488042c18824084890481a002034038124015020088a00709000c4001e008121040910041488c0684a1090c2c10612180b80c02049821244038224011100e048240b018824020a400a06005050db80108428670505b5042d381100141000508010600040c),
  (0x62a32a338688ce0d301a0a1808080808080ff, 0x1a820),
  (0x62a32a3386894d0d301a0a1808080808080ff, 0x801a229482e40888ad40910244400310082140129840111740680a7032045060ac0c062062a4049e4281921c0000f01c3501204443020a000f000a22402c1800a0b200888020344289017a04e68484182c10034440d0510a240025300c1604011101042802034041481024440031005048080686dc00e6a0873a2039c1410843026e085a70221d14000141000508010600040c),
  (0x62a32a3386894e0b301a0a1808080808080ff, 0x1a820),
  (0x62a32a33868a4a8e301a0a1808080808080ff, 0x61404),
  (0x62a32a33868a4b0d301a0a1808080808080ff, 0x55c04c81110c0828ab409102444003111a6042060640111081220801281d1020a40902912100444204880080d47150770242158183020a00b06004848080686dc00e6a084af0239a121ce880850580082a19c1410843026e085ab0232a408952020764003a2801d81000141000508010600040c),
  (0x62a32a33868c470d301a0a1808080808080ff, 0x62404),
  (0x62a32a4b25898e15301a0a1808080808080ff, 0x1005408022240111080a40404245f401af200531011470401e40800141000508010600040c),
  (0x62a32a4b45498e15301a0a1808080808080ff, 0x14c404),
  (0x62a32a4b45898d15301a0a1808080808080ff, 0x1005408022240111080a40404251f401af200531011c50201e40800141000508010600040c),
  (0x62a32a4b45898e13301a0a1808080808080ff, 0x1e408),
  (0x62a32a4b458a8b15301a0a1808080808080ff, 0x802a0401112008884052020212af2005310103d8001e40800141000508010600040c),
  (0x62a32a4b464b0a8e301a0a1808080808080ff, 0x1005408022240111080a40404251f401aea005150103b8001d40800141000508010600040c),
  (0x62a32a4b464b0b0d301a0a1808080808080ff, 0x401502008890044420290101095790029c8081ec000f410069080348101a40400141000508010600040c),
  (0x62a32a4b85898b15301a0a1808080808080ff, 0x4015020088900444202900842808084abc8014c40400141000508010600040c),
  (0x62a32a4b86898a8e301a0a1808080808080ff, 0x145404),
  (0x62a32a4b86898b0d301a0a1808080808080ff, 0xe408),
  (0x62a3321b258a8e15301a0a1808080808080ff, 0x720a243c808c32084094420482b602082020619a8190a243601088120a08a85440291401488120a0a412200a8002054028280140c4f140638a83345058e4a08d901c290c0c38026190144038100540038229b20287901187004038220f2200311203d081202c01010340031360600c38200f60007a042407012030200141000508010600040c),
  (0x62a3321b458a8d15301a0a1808080808080ff, 0x15e400),
  (0x62a3321b458a8e13301a0a1808080808080ff, 0xa1202),
  (0x62a3321b464a8e0d301a0a1808080808080ff, 0x200a8100444206889648210482ba05132c50523a0aea041030850412180640a079011864104128810103061120308500c8142090c2008884040c100688006234d025af002578110141415d02750600c38100f60007a082407012030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26325000 in
private theorem ok21 : ∀ p ∈ b21.map Prod.fst, Impossible p :=
  of_valid b21 (by decide +kernel)

private def b22 : List (Nat × Nat) := [
  (0x62a3321b464b0d0d301a0a1808080808080ff, 0x181510028140f2026a041082510202060a42401016005029202c010103400311af003574012bc0895d026bc801a83000f60007a082407012030200141000508010600040c),
  (0x62a3321b464b0e0b301a0a1808080808080ff, 0x2004c0404a813228400980080b4a54175020820206ca1a083a0514004c100680202c00405835049202c00b02408081a00188b9103f8050ea0482101c0212124015020088bc2603e1281d418007b0003c811203809018105a0802d0201680800141000508010600040c),
  (0x62a3321b85498e15301a0a1808080808080ff, 0x400980160a00b093245831c145401b0384c0ebc800e1c029228230680a402882020680062578103041d28120ac00b2384c0ebc8012450410103400312bc080e1c0261c01480b0183404802a001c11578100070448022208428042180c381410860e816099d024ae8131c1459228208182a402888120a101034003100888804448a620230e082407012030200141000508010600040c),
  (0x62a3321b85898d15301a0a1808080808080ff, 0x106a20801300102a20d0548051102414202068006201111083510400980081510682a402888120a1010340031008888108600842836e004bf0035e010ad40853d004de8020282469c1096e0449e81366405af200531022407012030200141000508010600040c),
  (0x62a3321b85898e13301a0a1808080808080ff, 0x1a810),
  (0x62a3321b858a8b15301a0a1808080808080ff, 0x8626018184a40288108600202a5303001882804116401505782000822d26505a620428580900541484880620a1002604040c592480a40a00d0280680c08058af02038f0001d80810860a6220480b004040d000c46dc0097e006dc8034c4100121234e086cc80b5e800af20007a042407012030200141000508010600040c),
  (0x62a3321b86498e0d301a0a1808080808080ff, 0x4015000b09005828c3208d408249141082510202060161200b05186410412180c412004068240d01882401c09200a8100445202c01010340031008890c32081010300b0508e8335e04031e0818504b502801e06001c09011120210c0108500080d20088882430108600222440031040509a81046b80494d0643d0400c4242b80c8620900503002828d418030e042407012030200141000508010600040c),
  (0x62a3321b864b0a8e301a0a1808080808080ff, 0x161480c41201512100540400980843001016002830aa8070b0a428029031048802a0084300080ab50109202c0800626a041104415000c41010317e004af023a8300a2a04076042407012030200141000508010600040c),
  (0x62a3321b864b0b0d301a0a1808080808080ff, 0x6161030b0410486004849000c4101036684840a224802a008430200889af00257811d418007a082407012030200141000508010600040c),
  (0x62a3321b86898d0d301a0a1808080808080ff, 0xdb801),
  (0x62a3321b86898e0b301a0a1808080808080ff, 0x1a820),
  (0x62a3321b868a8a8e301a0a1808080808080ff, 0x803a40370123069345408050a416e02600e905b8090ec02037010028301481425e048520500822c014148e882c95410829100a524050a4005060040544148892a82289a0185501444c00ec0203701390583000c4ce0a0f60304142455c141ae82030a808eb0228220a50013100868050354540800a0c700b254004c4148801015670507b0183c82c105091570504eb0221d820ae820042140210c008068010150050508013063a10ae82030aa01854052014480062042182405815c14171181b6a400352400a1282004c400312ba0806129032c09890c4a382c2758110d490028581c4607202c061501200a80210c08022280062080819b70025f801b6a00d76002ba800da820a2a02076042407012030200141000508010600040c),
  (0x62a3321b868a8b0d301a0a1808080808080ff, 0x5f801),
  (0x62a3321b868b098e301a0a1808080808080ff, 0xa2202),
  (0x62a3321b868b0b0b301a0a1808080808080ff, 0xc2c10206880849108182840c14802a0401117cc005af003e3401b3a00d3d007c640320304f0980f84a0404848da8212bc08d8d0141d8101c808af4005790029c8112038090181072100390401c81000141000508010600040c),
  (0x62a3321b868c870d301a0a1808080808080ff, 0xc4282090c009060c642080222ce090a724863c2821e8406dc00e70504b7023a430031a0407a082407012030200141000508010600040c),
  (0x62a3322b258a8d15301a0a1808080808080ff, 0xa1202),
  (0x62a3322b258a8e13301a0a1808080808080ff, 0x200688003c02406438802bd0113174050f2023882203c8108120610144416850404140181608a9402a140290c0080588e2a0e4070298820812060889120088b22240111608aa828411a040414018160d21403a050150a01486008234020163203814c410409030444890044591120088b0056410050501740606228202a4040414a00a8054280520900505008058dc0a0e70505d48121e40459881ecc0856704391060c8812644480c05201110688070200a800204d000c4c8980604c083d8001e81000141000508010600040c),
  (0x62a3322b458a8d13301a0a1808080808080ff, 0x15e400)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25740000 in
private theorem ok22 : ∀ p ∈ b22.map Prod.fst, Impossible p :=
  of_valid b22 (by decide +kernel)

private def b23 : List (Nat × Nat) := [
  (0x62a3322b464a8d0d301a0a1808080808080ff, 0x80d0401a3e01424135045c11ee02813504788026dc0a06e808735043043504dc10c20292086a01192808ca40204980d0a0003c008034010150c2420040540080d0401a100540802226bc00d5d004af0235e4000f600079010c2500612083090103a0801d0200e80400141000508010600040c),
  (0x62a3322b464a8e0b301a0a1808080808080ff, 0x1000c440d032028480a225053100f4080610908b42b8d30086d020610a28ac090530401414414d000304d000c4829823882210340c003c00803400a0a0405102020a0288302019005030080640080b620582101c00511240150200888050500281806c824354169a80be1301f0940e84c0c3d8001e82000141000508010600040c),
  (0x62a3322b464b0d0b301a0a1808080808080ff, 0xc490a010161400556521085a12c34d048f423883400c214061092cac00003c040111052120100c967401f8140c7d007c2603e1281101055d1024050490f405d0981d790003d8001e82000141000508010600040c),
  (0x62a3322b85498d15301a0a1808080808080ff, 0x1a810),
  (0x62a3322b85498e13301a0a1808080808080ff, 0xa0a00503003c06710442048184051003c060903400a0a00780c120680141400f018240d0202880141408082900540010268e882c35416b8283000c425e08d78101c45001ac1001e09042180210a10034480062000f00404140444402224474507026054c40400141000508010600040c),
  (0x62a3322b85898d13301a0a1808080808080ff, 0x200688003c0103033822210240d000c42004c400310050480281430148180849428458134069c10d781003c0a00382200a15000f00210a010860801a24003100078004444022244003110240ca002a30148200889005416e401af20008082b026054c40800141000508010600040c),
  (0x62a3322b858a8b13301a0a1808080808080ff, 0xa40a40031140150a002a3000d578100210c1000c4001e00201636260307605ca980454c10310300c418a62080090a2001888120650015180a400485080222401505b9004404156a409af400579003026041e81000141000508010600040c),
  (0x62a3322b86498d0d301a0a1808080808080ff, 0x1a820),
  (0x62a3322b86498e0b301a0a1808080808080ff, 0x117806c3c0251e0106b08007825000c40080b180a4140150400986dc00d9d004af0239d101f0980a00a8040511e1281084300111223a282028284dc10b4e044ce813a130300141000508010600040c),
  (0x62a3322b864a8a8e301a0a1808080808080ff, 0xa2202),
  (0x62a3322b864a8b0d301a0a1808080808080ff, 0x7406854260faa404d50122802a28898061604103036a828080131004c81034208181a001892e405dd010e6a0871040d44418a220a059122101c0a00a82004c004068140d00a444a222826a284801301a8288006203b01135142400980d414070112001881c804309080090a200188080640760251130288920a1822301480090a100444802a06bc0095e044c25006120830901072100390401c81000141000508010600040c),
  (0x62a3322b864b098e301a0a1808080808080ff, 0x145404204540070a02b0280d4281090b105220c04246029050054200a8002829080e03014818084940150802a0084300080990440c1086008428076013382838a14041103400313646031b405aac0866a0803b0118a30010105608c0a8a8101d81000141000508010600040c),
  (0x62a3322b864b0b0b301a0a1808080808080ff, 0x167401),
  (0x62a3322b86898d0b301a0a1808080808080ff, 0x2004c00405a00188108600222257810007025570112bc08f5c007a700367401f4140d3d007c2603e12810141236a085a70222020ab6204d1d017426075e40000141000508010600040c),
  (0x62a3322b868a898e301a0a1808080808080ff, 0x400d10100d00d42806614458c102902818828801a20201a1005401086040111608c12b82835d040a7a00cbd007742039e1018f880c78504404156940900a0a43d016bb0015d400d5180608c0a8a8081d81000141000508010600040c),
  (0x62a3322b868a8b0b301a0a1808080808080ff, 0x200a810044505304f0980f84a0404848da8212bc0888082ad481347405d0981d7a002bc8001e82000141000508010600040c),
  (0x62a3322b868c870b301a0a1808080808080ff, 0x632040080b400313086080c42831b00000f00210a0080685005418c8410054105a140c414654c003d0200c4280120a100263d05039d101f0980f84a07382822020ab5204e84c0cc68101e82000141000508010600040c),
  (0x62a33233158a8d15301a0a1808080808080ff, 0x90302),
  (0x62a33233158a8e13301a0a1808080808080ff, 0x90302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22545000 in
private theorem ok23 : ∀ p ∈ b23.map Prod.fst, Impossible p :=
  of_valid b23 (by decide +kernel)

private def b24 : List (Nat × Nat) := [
  (0x62a33233254a4e15301a0a1808080808080ff, 0xa0a00503018824861a0010b400078080222020a81381648643007058008b400509840c0d200c801c0908122002055cc30127c08b0e0438a602953036298106205320249901600208920581ad0881680c0509035a102298c2001426102440040ab202c04c61808a91045428070453a4040d60201c521870204e0592710ca54c0f202c04430a0c40a6404910241568408008b4430c40c08300845801612045580022d0115600422c100260022d004150020897a0a040284c20606b42405a030218604041500208904049a3c2833a40452d01ac608c0284c20606b42405a030218604953034258130e80007044c1a020e4a013186022a441150a0e4a000e08a748088120ac8013314c083580807148c809230e043202c018814020891381649c433684080140c00a0a218680c5302c809264058218681100e086181200a8008224802220141400a06031048100646bc00a5e086d0808c382000141000508010600040c),
  (0x62a33233258a4d15301a0a1808080808080ff, 0x42d0001e0020160082a00102a008154814185269396104001e007e1001b2800d848080322ce084d2c134e21119a12cc109076843e42811da109a58278c423e02914054807f003885234e41106c2402016022a14003c009430010448020548120af1140f882152a607b208580062081210409116e0115981280a090050284c2901da10d39046d0821c429140111200a836480a9f801a7408ced0052f0424f81135a04de9002748096840800141000508010600040c),
  (0x62a33233258a4e13301a0a1808080808080ff, 0x2d01804061601a0b18105040c0c02c1475204ba8225d051344a15674085a1012b908201816488d0200780c083011160001e0100260bd0227a4086101520481840910010268214a100260100b11c8153d2043080aad08099c14143981a0c4ac85121901c04090304458018290010268006253a0472b200111224011100a0a322240c7803088b03080aa908a01a4500d6083a90259d0211c815cac0205605018290080588e428e56400050519112008891200888082a0041124bc10e44c03026056840800141000508010600040c),
  (0x62a33233262a8e0d301a0a1808080808080ff, 0x88302),
  (0x62a33233262b0d0d301a0a1808080808080ff, 0x88302),
  (0x62a33233262b0e0b301a0a1808080808080ff, 0x88302),
  (0x62a33233454a4d15301a0a1808080808080ff, 0x17a400),
  (0x62a33233454a4e13301a0a1808080808080ff, 0xf8440da11000780d5c841f8044bc82244091010068ac07005842813249080942144808121080130801e02010d200a80200d00411200813400313622400411200813022192b88823b8210fe0018106076842f60090140c00a0a3026095c1413da00bc90273a203953018e8a0a5e084bd02339405bd2001e9023026056840400141000508010600040c),
  (0x62a33233458a4d13301a0a1808080808080ff, 0x17a400),
  (0x62a33233462a8d0d301a0a1808080808080ff, 0x88302),
  (0x62a33233462a8e0b301a0a1808080808080ff, 0x88302),
  (0x62a33233462b0d0b301a0a1808080808080ff, 0x88302),
  (0x62a33233464a4d0d301a0a1808080808080ff, 0xd7801),
  (0x62a33233464a4e0b301a0a1808080808080ff, 0x801301006804032010b420a4281012a4011100a0a0801300101610244471504085a042890001e006118030890a04260d61008181a70901380c00409320088b1024805106f0902c003119f002ba821f2900fc0a073a203c5301f0940810543382829e82163c08e34c02708090530200141000508010600040c),
  (0x62a3323385298d15301a0a1808080808080ff, 0x124404),
  (0x62a3323385298e13301a0a1808080808080ff, 0x124404),
  (0x62a332338548ce15301a0a1808080808080ff, 0x228a4820e0148343241c280a1206089560c454b0479c30016213d68301428440552200a13254c0c05848d1b00ad220294c0ad0880520c80c40a03005805828080542004c00a0601802c428902144429680ed0811200c800815780e06083802048880062491812b82832e405ad0a0b0e8000704480222020833068090044410860b420230e082086810430200141000508010600040c),
  (0x62a3323385494d15301a0a1808080808080ff, 0x1a810),
  (0x62a3323385494e13301a0a1808080808080ff, 0x3a118209906b406008181a3aa02f600984e82f50125ac09100384409030664104e817680c004c83042140132290038440903062050050500281897a00f94805cc8139d101ca980d7050408291000c410242790a063a2826e40996a02e94c03026056840400141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22095000 in
private theorem ok24 : ∀ p ∈ b24.map Prod.fst, Impossible p :=
  of_valid b24 (by decide +kernel)

private def b25 : List (Nat × Nat) := [
  (0x62a33233854a4b15301a0a1808080808080ff, 0x18184802054604181105206209006815000c4f0144a04829ab021616099038408d822d08112841411054088293885226b409518124a1052d0810dc8116ac0828c0a0801306061200815181060441481881401a05400310cac22a30286ac080045a080130857030a0b005204808224041502630c0882a2d8c014c61011b040601901828803026800620601920060d200c8409051ad0241ae079c140b422003041ad01802060642b81850582b8282d5a0060d40212c09834050c3402630c0882a1460442060a910325b180298c20236080c032030512001881806480183480321024146b40906b81e7050183500801e042f01da11001820d680c010303050582b8282d5a004258130680800780220a82004c088292d088148450861a0010b400078010850020a8042181005406061200815181060441480340a80062200a8040908204886bc00809091a70436840400141000508010600040c),
  (0x62a332338588cd15301a0a1808080808080ff, 0x658090310300282460d0104218002055a64056dc00d6a0425e8029782137a00b4e084b70226b40997202da1022086810430200141000508010600040c),
  (0x62a332338588ce13301a0a1808080808080ff, 0x1a810),
  (0x62a3323385894d13301a0a1808080808080ff, 0x1684040c03406206181510408a840903200a818141402c280848920078081150812060902a048192241c080a124015000409b02700003c00228340031080131000c40141200a05200689000c40081300e08800780802220842804218200709000c4001e008121040911e2281b7200f948072a603e4281d298001042b026056840800141000508010600040c),
  (0x62a33233858a4b13301a0a1808080808080ff, 0x81220409082060a0c40c0520480583193821d889097a0472a241a31203020c46838018034141600a409000f008013010860008130882a00680df20810a40900605840c0c141600843008182840c0c0c14800c0b020162441c0141600a4090421800204de22815185000d01a001891a0e00600d05058029024003c02004c0421800204c220a801a0308122040909a5301b420840031040c0c188280c40c081828441500102610242788a063c0a2a5303ad408569042b40a0a3022b4208042140082a00411210305052048210c0041128006200409a6604a18818c9c10a8c090c0830024240121408182840c0df2081f1140f4828726143920e101a030812212704a81206c907080d01a00189220e01030300d0180485002424c9c1097a04726242141600a409200a80210c00411240111654c03026056840800141000508010600040c),
  (0x62a3323386298d0d301a0a1808080808080ff, 0x124404),
  (0x62a3323386298e0b301a0a1808080808080ff, 0x124404),
  (0x62a33233862a8a8e301a0a1808080808080ff, 0x61408),
  (0x62a33233862a8b0d301a0a1808080808080ff, 0x88302),
  (0x62a33233862b098e301a0a1808080808080ff, 0x61408),
  (0x62a33233862b0b0b301a0a1808080808080ff, 0x88302),
  (0x62a332338648ce0d301a0a1808080808080ff, 0x481a0310280846821a2ca94c0d4a40ff02814a981eb1010348c12460402083104860108d124604060b0410c1031028120680403200406884150204882145000e04900540802220902c0620900503002828c618030e8018340410850c60a030e042086810430200141000508010600040c),
  (0x62a3323386494d0d301a0a1808080808080ff, 0x1a820),
  (0x62a3323386494e0b301a0a1808080808080ff, 0x19d101),
  (0x62a33233864a4a8e301a0a1808080808080ff, 0x61408),
  (0x62a33233864a4b0d301a0a1808080808080ff, 0x12a404),
  (0x62a33233864c470d301a0a1808080808080ff, 0x62408),
  (0x62a332338688cd0d301a0a1808080808080ff, 0xdb801),
  (0x62a332338688ce0b301a0a1808080808080ff, 0x1a820),
  (0x62a3323386894d0b301a0a1808080808080ff, 0x1e5201),
  (0x62a33233868a498e301a0a1808080808080ff, 0x61408),
  (0x62a33233868a4b0b301a0a1808080808080ff, 0x51584028244109224011105204bb8102d7801f1a00f94807c6403ea081829827a0a073a203c5301f0940842140082a19c1410121236a085ab02363405ca9804a9022548090530200141000508010600040c),
  (0x62a33233868c470b301a0a1808080808080ff, 0x62408),
  (0x62a3324b25498e15301a0a1808080808080ff, 0xe3800),
  (0x62a3324b25898d15301a0a1808080808080ff, 0x40150200888405206b81127a04d79002988814c40870d00384a01c24041e40400141000508010600040c),
  (0x62a3324b25898e13301a0a1808080808080ff, 0x1005408022240111080a404042591300c0981531021c50201e40800141000508010600040c),
  (0x62a3324b258a8b15301a0a1808080808080ff, 0x4015020088840424802a0401110808480485008058af200120322001880340601a0507a10298880e1a00709403848083d8001e40400141000508010600040c),
  (0x62a3324b45498d15301a0a1808080808080ff, 0x15e400),
  (0x62a3324b45498e13301a0a1808080808080ff, 0x40150200889004442029010109570506988805f4018ea80c745063a80b5e400c0981531011c50201e40800141000508010600040c),
  (0x62a3324b45898d13301a0a1808080808080ff, 0x15e400),
  (0x62a3324b458a8b13301a0a1808080808080ff, 0x15e400),
  (0x62a3324b464a8a8e301a0a1808080808080ff, 0x401502008890044420290101095750028a808e2a00711403888083b8001d40400141000508010600040c),
  (0x62a3324b464a8b0d301a0a1808080808080ff, 0x200a81004446121030901069080348101a40400141000508010600040c),
  (0x62a3324b464b098e301a0a1808080808080ff, 0x802a04011120088840520202128fa00c6d016ba8018a300c11815150203b8001d40800141000508010600040c),
  (0x62a3324b464b0b0b301a0a1808080808080ff, 0x802a04011120088840520202128fa00f84c07c25030f405af200559022426041ec000f410069080348101a40400141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25380000 in
private theorem ok25 : ∀ p ∈ b25.map Prod.fst, Impossible p :=
  of_valid b25 (by decide +kernel)

private def b26 : List (Nat × Nat) := [
  (0x62a3324b85498b15301a0a1808080808080ff, 0x1014808084900444108600121234e086bc8000340a8006200d01abc0814c440a6202386801c2500e120200141000508010600040c),
  (0x62a3324b85898b13301a0a1808080808080ff, 0x1005408022240111080a40210a020212af2006c4c03026054c40800141000508010600040c),
  (0x62a3324b86498a8e301a0a1808080808080ff, 0x802a040111080a40e702345408a2a0238a801c4500e220200141000508010600040c),
  (0x62a3324b86498b0d301a0a1808080808080ff, 0xe404),
  (0x62a3324b8689898e301a0a1808080808080ff, 0x200a81004448022210148042140404255c141ae82053d007742039e1018f880c785061e80b5d400d9180608c0a8a8114540400141000508010600040c),
  (0x62a3324b86898b0b301a0a1808080808080ff, 0xe408),
  (0x62a33253158a8b15301a0a1808080808080ff, 0x90302),
  (0x62a3325325494e15301a0a1808080808080ff, 0x85302),
  (0x62a332532588ce15301a0a1808080808080ff, 0x4042c0102a1010b00a0a0100b06281405894181050282c002828080320551802a848140260803205058100444802a09e220c7150500444100643020a3aa0466888acb409b424030e02200189b44051010b02016005030080581010b200a8002055484c08e2a0da110290891b4405f0142c10a1200189041c08006201041a7880b94300ca0a030e082086810430200141000508010600040c),
  (0x62a3325325894d15301a0a1808080808080ff, 0x85302),
  (0x62a3325325894e13301a0a1808080808080ff, 0x20070860488f0148a5d0852b2428712343815855480dc81331c05b54084c2052d082011122c88900444926320991104020851082a00204c21a06e2144ace20566903e1281c09c00e6416d0809484189018a4403802228810064c80e0000f02909101110659c40f103266290a39905b42026705072228148488802646407002220d000c459c80a5e0874a6034e40998a82cc6413222090034462905da0302909103894598422644410222881110680062010428082916840898c820104296700697103cb810a5e0854a6079112088070200a810044411124020855a1020c083002818014142ce087226018130200141000508010600040c),
  (0x62a33253258a4b15301a0a1808080808080ff, 0x340d0b604c030244080858182910038430242400312d0901100e0400f0000f000822460490020a801044b202c01350201a0300d028350c1100e08e2a0ce91014140c124480922206a182201c0003c0f1440f88a067c8026cc11044340401900680c0340a0d4300265812b2061b9208e2a08f3046382c295303880702007800078004112302486c9015370426c61030248200a82d0820100640402c010543382829b82136c0892d064c0828cd810a5a04cc209197012cb409d9012da1040c08300242401214790a06f48013a40400141000508010600040c),
  (0x62a33253262b0a8e301a0a1808080808080ff, 0x88302),
  (0x62a33253262b0b0d301a0a1808080808080ff, 0x88302),
  (0x62a332534548ce15301a0a1808080808080ff, 0x183500128602190c0401a0c0830028184094409505cc582168480400f030e040100a820216940604a00501802c802a00402a0401a10044410068008154a005022250028282004c780e060838081606b42204b050018224202169402828c81be110358941e8460a1c09eb1180c3a002190c20482822214038226190106a090c582001426ad22030e80007044c1a020943000a060200d04021a4015000a060200d080222ae0a0cb081200188604182004c00a06002055840646298198182ba03826048894022410701024141110a800620445220018804106b420230e082086810430200141000508010600040c),
  (0x62a3325345494d15301a0a1808080808080ff, 0x85302),
  (0x62a3325345494e13301a0a1808080808080ff, 0x2001880990694c8207d00ad090060488c84b090a2800682c1286000c0b026490200d0080549400a200a83a80920805404c8a4a03001022d280142004c7823041320d280c011b033581210240d000c4001e07501240821408054ea024ca005005050028188fa00d71106b82825f4016b204e744063aa031d1412f204e54c03026056840400141000508010600040c),
  (0x62a33253454a4b15301a0a1808080808080ff, 0x10448801301006801a0506a18238a83120e00888503051006815000c40922406a18000781e4601f14409b3044d8c20802a02010d0401a2500886061208891448381003c011160001e0200a800822460490f1140b5e007c8503684100121234e086f48016840400141000508010600040c),
  (0x62a332534588cd15301a0a1808080808080ff, 0x664208013002814b42404107000820c028240140a0621223c8831e141d31020445200820d000c4d3202b6e0063e802978212fa0096f005a70425b40997202de9002086810430200141000508010600040c),
  (0x62a332534588ce13301a0a1808080808080ff, 0x85302),
  (0x62a3325345894d13301a0a1808080808080ff, 0x1684042045420481831050400981010b28680b27042010260c42440031200688408a8800620401a1a7042d282995a02e04c12d0808188280140a00a090182a0100680140a18a0603581193121529819002604042c400980140a294c0c1822418828800620401a0282c1e228151c0128680b27042802a040111579004082155c409bd200654c0302604a382000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26460000 in
private theorem ok26 : ∀ p ∈ b26.map Prod.fst, Impossible p :=
  of_valid b26 (by decide +kernel)

private def b27 : List (Nat × Nat) := [
  (0x62a33253458a4b13301a0a1808080808080ff, 0x4607848013001026800620305201803418828c9c109b18432a2426e8113160806906326241813203020c01044ad082125605ca8909ba04646c0a62c100d20c64c4830264060418020895a1040c082802428012127948072a603e4281bd2005690234a6018130200141000508010600040c),
  (0x62a33253462a8a8e301a0a1808080808080ff, 0x88302),
  (0x62a33253462a8b0d301a0a1808080808080ff, 0x88302),
  (0x62a33253462b098e301a0a1808080808080ff, 0x88302),
  (0x62a33253462b0b0b301a0a1808080808080ff, 0x88302),
  (0x62a33253464a4a8e301a0a1808080808080ff, 0xd290069480082a0041128e8a0a7e004bf0039e1014f480a00a83c85039c1414f410985040c28106140400141000508010600040c),
  (0x62a3325384c8ce15301a0a1808080808080ff, 0x1089008444062035a1203e41031d1412e8a0cb9014b62837a400bd02030e8000704480222020833068081089008444062035a1203a41832e405bd20034c502f4080c3a0001c112008880820cc1a0208430042141e7002f2811b420230e082086810430200141000508010600040c),
  (0x62a3325384c94d15301a0a1808080808080ff, 0x85302),
  (0x62a3325384c94e13301a0a1808080808080ff, 0xa41a003c220848948034100444a1a02001e0781a050ae0493c21316080211200829062c1004224010520210c010850c8c9001042ad0810604180140c00a0a2b8282f38013d4086744072a6031d14159c10bca047026056840400141000508010600040c),
  (0x62a3325385298b15301a0a1808080808080ff, 0xc40904218000780802a004089181243e4103e22816dc00fe0807d05020242469c10be2046ec8016440400141000508010600040c),
  (0x62a3325385494b15301a0a1808080808080ff, 0x85302),
  (0x62a332538588cb15301a0a1808080808080ff, 0x210c0108508e0a487c422001880410687a04da1020b7013b6005d3202b6e004f700297821b7200b4e0865c80b7a800bd2001ea042086810430200141000508010600040c),
  (0x62a3325385894b13301a0a1808080808080ff, 0x2d082002428cb810a5e086dc80397101ca980ace084082154e409bd4005e9000f50218130200141000508010600040c),
  (0x62a3325386298a8e301a0a1808080808080ff, 0x88302),
  (0x62a3325386298b0d301a0a1808080808080ff, 0x88302),
  (0x62a3325386494a8e301a0a1808080808080ff, 0x86302),
  (0x62a3325386494b0d301a0a1808080808080ff, 0xf3801),
  (0x62a332538688ca8e301a0a1808080808080ff, 0x90b92084642004c4003114104c08068b0a200651801c8c00e50800e12278486b8282da900401110104198540480a12084300421423a282db801cf080e70505b50410434082181185040c28106140400141000508010600040c),
  (0x62a332538688cb0d301a0a1808080808080ff, 0xdb801),
  (0x62a332538689498e301a0a1808080808080ff, 0x19e101),
  (0x62a3325386894b0b301a0a1808080808080ff, 0xf3801),
  (0x62a52a1b458a4e15301a0a1808080808080ff, 0x1f800),
  (0x62a52a1b85894e15301a0a1808080808080ff, 0x1a810),
  (0x62a52a2b258a4e15301a0a1808080808080ff, 0x10034480062000f01841500e812604503020908042c01168060a428502b22251442142010b030520020540f82037208a6d02526852931290402c294c0e88521442142004a640303200c040216c88945108501829008058c80221b9044348500f8200740960038080129100e060450100858070451b40992981e40092d84206e8111da04d10850100b1900c0c8050080723201080c148001e05108532004821222401133020908042c10064008b46444a28842808058f01c088072018290003c02004a640c10200c9003440402c24e09720048c08246040a0524180924401168008150404980704500306a21485108508042c003c02004a640303200c0c08140a483640300140d00492201c110040ab200c100306008b464011181028100648e8a0810448082a06e0510542803a04981140c08242010b0045a018290201c8054280045a018290003c006c8103a04981140402160803224c4a45842404112c88945108508042c0c148020890040a92f0426e81107c101b9045368123b40949a14b0205005050028180141400a063a1008080582004a640212001882020a1014417e004bd0220f81000141000508010600040c),
  (0x62a52a2b262b0e0d301a0a1808080808080ff, 0x26a1840d0a047c1193a048bd026ac88018106ab06030281bac801d2404a018a010162801a00515001c090a6c081b205000c48018301e442526060302a604503022100282c038125505490085a88829a80a8028896a80a4070254031403c8803640a0060d0c1c9a006850015320048201c86041201452000780aa06903428559102ac181d2404a006800e04a0060c0510a0b2280591220099006850550158145408042c4009433a0891f0445e812051180202c0605100a230c08140080d0181a00d0c0c08a02010b302211810282121203430004068070249e82107c10014448102c00812260442080a23a1008c08240140c00a0a0ce8120f81000141000508010600040c),
  (0x62a52a2b458a4d15301a0a1808080808080ff, 0x8d2a08691207f003e0a818e2a08e54247381344304801a2400c19851002028880062400d1040414188489e880cf05043b2001d1400ec0430a08185020c280400141000508010600040c),
  (0x62a52a2b458a4e13301a0a1808080808080ff, 0xc1a041014440031278283e14059298186a080350201a80800141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25245000 in
private theorem ok27 : ∀ p ∈ b27.map Prod.fst, Impossible p :=
  of_valid b27 (by decide +kernel)

private def b28 : List (Nat × Nat) := [
  (0x62a52a2b85298e15301a0a1808080808080ff, 0xa807030281a00688a1602c007006204810224038228018309d02e48815040c8e0702a85808007802028853a01e0038008a0d040c801c11400c1840511d008409c900624403120524148e84024f050600188c2c04022246001920060c0450600a13080a2200189444148e8a0a4f085858402f4094e8a097a0452a2c3d00c06160830b010310240444808430020448210a0c08140141400a063cc802e740153a04f91014370401b81000141000508010600040c),
  (0x62a52a2b85494e15301a0a1808080808080ff, 0x24302),
  (0x62a52a2b8588ce15301a0a1808080808080ff, 0x1a810),
  (0x62a52a2b85894d15301a0a1808080808080ff, 0x24302),
  (0x62a52a2b85894e13301a0a1808080808080ff, 0x1a810),
  (0x62a52a2b858a4b15301a0a1808080808080ff, 0x801a2400310007802020a725088842a08042c14812060a4000f018112020288800623020500485008058f5200f89015468101d900084280105403a2801d81000141000508010600040c),
  (0x62a52a2b862b0a8e301a0a1808080808080ff, 0x2a302),
  (0x62a52a2b862b0b0d301a0a1808080808080ff, 0x9a8a1f124099d404aa622655106045059910585808c0a0654d01aa4c0fa0028a202a801832008984e81640216e800a2880aa0060c8022613a058101600203461602e80607c0a07a01091e0610ec100848480a224188222ad08d4205240a90c2c0410d11084849448141d8206040a014428030541882208428010160210c11e141001e0748817a48080101a80183400310a262baa028a018a748817a4809d030432a880760203a211003840c88574021278283000c410105080a200a2300242871a010090a18114021212001e02ac80e3c0c2a9303c00700760800a22410860040b00204885e8125f801f3200d9d004af02267409f12028764003a2801d81000141000508010600040c),
  (0x62a52a3385294e15301a0a1808080808080ff, 0x7144038301240191d080410244740210050300410a801a20bc80c5a6062740b021640114180078089b03a80705001511320fd00c0a40a236e005b5022a00a801c11081222001881e0507144038301240191d0804102447402100205417028020a400a0a03e010e24040fc0007c400210a0081500e8a006e080370201d10200141000508010600040c),
  (0x62a52a4b25894e15301a0a1808080808080ff, 0xa42442058281e015400540542804215102c500805840b1402016208c90042c8001e0640111278429182700954040498070440102a07814500150100b00c150480700040a82a20cc08a007814004aa1810496c300b01c00f4c04f50220f609179803ca017e080b68288f41408b0c0a90829e2281e920200e08a4a6070e4190402c004aa02a20cc08a0022830040a981048c24a0001e00305402a844155020081501448abc803e22818f220c785061e813da400e920200e08a0060d9004402164000f00150a00f00a80183082a80c002cc08a00cc830b0c081e050151068232464011000781900440402c2c6485436422f40949c82d21063c0512d3405e9202580c0985808232287015009641c08590003c00402c6401114320f2011670150302280c002d25303801834403802122c0805802164400c1a1c19291907ec20203c1200a244038220cc8303c0a02a20c0102a801a2020163001c1100e010550082889c140900306009546400900205410916801c2400c18182a008058001e0055408182244009402164400c1a5c0922f4091e8818544181e0901f4021618150045802054c08a06044204245a8022c0102a6045004245a9092040094a420a640182c0604c08a060442082a802122c804a800954042458020542f4093c48896a444b122a08058a42440040a82122d00306060a80201600078015502802640424594a4167a81147a0486b0410e852872295298183c0a0182a008058c8060400310200c80102a0803202016320048c08246040a040190100b00805800815080a404042410064a404c500152201c01510600954640c101724009960060a803c0a01e0140301a054280421518102820212080320040ab20089000c402085010523a100904740802643020500078020212020a4040190200c80805849e10f4201290831900246041200a060050501f40800141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23310000 in
private theorem ok28 : ∀ p ∈ b28.map Prod.fst, Impossible p :=
  of_valid b28 (by decide +kernel)

private def b29 : List (Nat × Nat) := [
  (0x62a52a4b45494e15301a0a1808080808080ff, 0x641303209104740b0943040031208c14c2c04705405200520060cc088430103180058cc0360301a4005200e088007806720375440b8e20100148042c8001e0246c84240b0e3a00c806438280acc03203822b200d38e8029002980324c8064382811c1404042c8f2140b82a00250c01006875c0095d024ca606eb801b01600b441c3e810ea88149c50f31015c15014801460442010b200078067019080345b81066c09260206f1140db80462e8131e0498b224f69003948086520bb0160000f00250c0120583300dd90a21c1404e0806c0070200290200d0038228018352011220951c8505c80545a0c02c070168110b408204e480dd023800e00402a0401a0100a81006800815520051810480102a0902c04a1424a60617018a400a010b2000780080544011330221181048128500081500e08840520202128230530b011c15014801480183302210c040c600163300d80c0690014803822001e019c80dd5102e388040052010b200078091b210902c38e80320190e0a02b300c80e08ac8034e3a00a400a600c9320190e0a0470501010b23c8502e0a80094303ae004ae812653034dc1087d021d5102938a1e6202b82a0290028800a402164000f03c4112800a440113668180332498032430103007058250c19a4200b80c5b80462e8131e0498b224f69003948086520bb0160000f00250c0120583300dd90a21c1404e0806c00702002900704500306a4022784a04ce032e520332981da0a00100a9800e03000b5203001022ce120a6050320089b001c060016a406002045b00649003060402a000f0290028800a410109080a40dd02213920604120544802a051c88040402a0401a0348900811601c11080848100a8100680081525d0279100990428a400a0540a00505002818754088545002a2101510200141000508010600040c),
  (0x62a52a4b4588ce15301a0a1808080808080ff, 0xc040c60016b202208c828150a0c082408894020160404241006801c11068120222901110a6160206c4200820c23a0270540711816c8408c2c040d884068120222900410680062590c02c8501043408218106a080350201a80800141000508010600040c),
  (0x62a52a4b45894d15301a0a1808080808080ff, 0x400d11c1500c288080062660706901318006440113062180182a00c01a10109062060282c00c1120600d29482c584146281261103600380c040c188600c428080848020550034480183382a0185101000c40c42407602185040c2810614020545002a2101510200141000508010600040c),
  (0x62a52a4b45894e13301a0a1808080808080ff, 0x93c21c8b10521112800a8812220f0050500a8285511c1458c4a2872500350800410a08034380a8181028e02a0604123848098102881206c0070004098200d093825cab00455c022a6802c24870901580b0008590c0814001e0645811858081a048020a4400313a280b3530100813302051024442029010109494c0dc3400e128070c0206a080350201a80800141000508010600040c),
  (0x62a52a4b458a4b15301a0a1808080808080ff, 0x24302),
  (0x62a52a4b462b0a8e301a0a1808080808080ff, 0xa2a40514242ca220e0a8040052580e024a2241484802a24010160200d00202a8ba80d150202ea1015c08604125944418284965811a2a083070102b810e3802719016413028a90060016a226020988bc85022e30200a0a6208900282865891a2a4005d421c1500800a4b01c0307011810481a1080f40419e046889800242617181591a03209414548041312209a8002828800a410109080a428a8081e9000f410068500342401a10200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20790000 in
private theorem ok29 : ∀ p ∈ b29.map Prod.fst, Impossible p :=
  of_valid b29 (by decide +kernel)

private def b30 : List (Nat × Nat) := [
  (0x62a52a4b462b0b0d301a0a1808080808080ff, 0x94c43105400a506c9050511142c0700e0a80604506413013704388144c9014480550382a0e080620b051805503a20414850705403022810044cc0890100e8080a40020353c141960a288482b240500101ac4013790a063c2839a82133c08b0905334441201548e1a08f4c004a62025302960a288482a006881006801c1305212024890040580803440031029051000c400a0b641301370423d3000ec10084a202489010068109051800580a22420212c4150511142c0700e0a80604506413031054144450b01c0382a0181141904c02004a471507248809b821b00e018055082c14e0a8060450511222582a22120a800620401a310445400d020b05382a01811201982223a88a088a981140820a860448080740200d03930210905100250405202021241054200292c07016031060412076083350432d1110ba8451105324810c08140a414074408ae8126d8110e88801446104150800a4b01c0580c41810481d820cd410cb4444ae813ca8050ba8451105324810c2c040e8883020500a23016c0841054200292c07016031060412076083350432d1112ba04f2a0142ea1144414c920430b0103a2201d1086040a0144603b01005118012140520a0200d002428080340040693d0421d8200a4300144484042408160040916490103b2001d14000141000508010600040c),
  (0x62a52a4b84c94e15301a0a1808080808080ff, 0x3d408a6e085b58010c340001e01ea04537042dac00e460203041810a0c0c40a861a0703817e05009b0a140b0305c02b001c00c40a01c090808480704500306f8140421213e5003c8c040fa0474201210190664198e0b0f83017108483f009e460207d02321049080c83b00c8424880a244038220620504e48181048028180141440031185808e0a8061602400c1a109088bc219e0a0a4f0864a60704702ed0200d4c0907c41d00c07054008084902c45602c06161000e088210a0108600843000a0600505002818084300040aa183800c1440620540031010888084480843000a0600505002818084300040aa183800c14406205400310108880410a020a43ce00567042f281100141000508010600040c),
  (0x62a52a4b85894b15301a0a1808080808080ff, 0x82900410a412442092123c282b382158c9086648163242c08902004a080a4033221484140cc900090a004849e06818236007640208e80003c040b0352111058605484c0705014013230498082488412420b0c08300d0051220422a03054040424024280c40c74201208e05000c48018340132006815e06818236052130290888e0806c122238281043415046c08234420922006815d2404e84027402103e811f808170501521302c070021a0a06c0507602208b80003c00ec8024e0a58102818828101090090a031031d0804e8042400c1a0099004148020857c0a0208d801d9004124420921000780e0a026dc00c791063c2827b80169c10de2044f3023484c00e881382a0200688003c07054040031185809e0681a42607490106a6041981270540400d1181140c0890801a230205173023f028058c09b8204ba01811c541a426006604ba0180c2c046040a18005808291000c43cc08800f004042410860084284f4406782821d14000141000508010600040c),
  (0x62a52a4b86894a8e301a0a1808080808080ff, 0x37811a0068621282c0700826a00f404411701c150104740801a2382a0200188c1c04c53104d4444382a0371110d490621091c1408c0824705405003420068900306800622098900283001414c0191070542801a0202901010947c4066a222202120e0a80dc4441c0500e120823a00050602c224109220309147450782583c90c019c098d8c0ba0181602c0001e0080848210c010850f8c00bce005770029b82178c088385001c2100e10200141000508010600040c),
  (0x62a52a4b86894b0d301a0a1808080808080ff, 0x25302),
  (0x62a5321b258a4e15301a0a1808080808080ff, 0x100b080894060a4400310070440102a0589403c40984128149060a40b036483001c1100e000954280a8320048420a849e10b0b04290910480c8060a40040a81f2000d9022144810026101129000c4008b41002623a28204112020a80d601c150a008058058a40dc40d011280f9000788130b01184908c209407c801203201b20440098214480040a8100b004150020890d4c0f20109202c0060a440031360208800a42004c040190100b0041500208924f08690831900240140c00a0a200188202062fc0083e042407012030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26325000 in
private theorem ok30 : ∀ p ∈ b30.map Prod.fst, Impossible p :=
  of_valid b30 (by decide +kernel)

private def b31 : List (Nat × Nat) := [
  (0x62a5321b262b0e0d301a0a1808080808080ff, 0x7c8003c4201e20439903034281840581f2000f0482090900e04882414440c806c81104a208013042890d41800e0c0b20109000c4101426a0a02702800f808dc00203e042407012030200141000508010600040c),
  (0x62a5321b454a4e15301a0a1808080808080ff, 0x1002600e214428900208905c02822250400981010320029008224038222ba0485e021af003f84016da00b4e084bd022d3409f4202f69001b58012c300960a005e082407012030200141000508010600040c),
  (0x62a5321b458a4d15301a0a1808080808080ff, 0x5f801),
  (0x62a5321b458a4e13301a0a1808080808080ff, 0x4805100204c271070f08410a2403928120144054280401a0801301012a2004c0105400204c04112c0070004098200d1202c00d024400313001c001026c003212034098424e8291261484b4c06d860004112b610828409142441a1300901c0480c0942500a12045090106a080350201a80800141000508010600040c),
  (0x62a5321b462a8e0d301a0a1808080808080ff, 0x412180202a480b00102442d107800620401a1405402d30320944791207c0d03ac405d410217e007e8802d74010141427a084af02257409f2202f59001ad801a8300d414006e082407012030200141000508010600040c),
  (0x62a5321b462b0d0d301a0a1808080808080ff, 0x15883c0031029090412180140a15d406405811e14115981904a23c4903e0681d5202ea0810bf003f2401aba0095f004af02257409f1202f5900350601a82800ec80074502407012030200141000508010600040c),
  (0x62a5321b462b0e0b301a0a1808080808080ff, 0x2004c0ac41c0d0a01a822900a2004550881a01610a21448026450300544009804091004058080b08b8150202c00405888190181480e4a02ae0174680aab0079016005812200189a9405d41027a4807c2c03e1281f0a02ea0c0350501203809018105a0802d0201680800141000508010600040c),
  (0x62a5321b85298e15301a0a1808080808080ff, 0x44480c4a01002603122002c24022240625003122002c240141400a060b74002d303f2240f81a0648a08202062906806204805848028282004c2002900284c10850040a813c126405802020602224400310be0124f4096dc0097e007ca802e74016ba00b4e0858e813e44050dc1006e042407012030200141000508010600040c),
  (0x62a5321b85494e15301a0a1808080808080ff, 0x859008054cc060091c083102804506f4240fa0a041022c800a48c0700204590014810860ec0440424481022c0102a2ba0495c8202e050188140141410026240608108600140c0040a8ca417201441010340031008214041486dc0097a047d8802d3821f4202b6a042407012030200141000508010600040c),
  (0x62a5321b8588ce15301a0a1808080808080ff, 0x1a810),
  (0x62a5321b85894d15301a0a1808080808080ff, 0x1c340580064414500560a0240a8042c802283401320182a004148008153ce005b70035a810d1a02b8f001c74004009820d444805104040d000c40141234e084210a05b811f1202874502407012030200141000508010600040c),
  (0x62a5321b85894e13301a0a1808080808080ff, 0x1a810),
  (0x62a5321b858a4b15301a0a1808080808080ff, 0x10074801a05285a00901a00845471e0038e201c350120144012141002604040d000c451a02076400210a0041500e8a0076042407012030200141000508010600040c),
  (0x62a5321b86298e0d301a0a1808080808080ff, 0x7912045a20fac40492282104a2005050400981010330328008a0c028284005200f0180702410860040b006c5005e2061b9000d8810b640c31280189200c48110a2405a607e4481f034082048900148da8212f8048b4c0e089084f409d6202480b004040c044488006279101750601a82800dc1006e042407012030200141000508010600040c),
  (0x62a5321b862b0a8e301a0a1808080808080ff, 0x181502004c08081900148081600202c1002601d015800e00c0a802058004054d78012bc0491f026ab02145410f1a00842140af023e1405d41806a0a028a8101e9000f0a007a082407012030200141000508010600040c),
  (0x62a5321b862b0b0d301a0a1808080808080ff, 0x2b10715c03c003123e203202c00842847850482520024282090c0acc0fc4903e0681d52026a0810bf00257811f1202ea0c03505001d9000e8a0076042407012030200141000508010600040c),
  (0x62a5321b86494e0d301a0a1808080808080ff, 0x14162144808741f1008920144021640481a0310281091204234014448801300141604032010b20070241086008428790a045aa078808402164480b020018924504123813092208013013910870648204980a22403812400520040688013002818014146a0410210a0028280141400a060210a00101a33a04f80a275020861608c402248051082415000c40208501052008214412888006208081a407012030200141000508010600040c),
  (0x62a5321b8688ce0d301a0a1808080808080ff, 0x1a820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24975000 in
private theorem ok31 : ∀ p ∈ b31.map Prod.fst, Impossible p :=
  of_valid b31 (by decide +kernel)

private def b32 : List (Nat × Nat) := [
  (0x62a5321b86894d0d301a0a1808080808080ff, 0x8c45d05140051127054464805324048616080c414100260e7023201442094408081a0018805112020a40060a880130828a011893874480332415c14139c08f681014004d201442094408081a00188108500843036e007d48025b81101412789017b5001da4006d410074502407012030200141000508010600040c),
  (0x62a5321b86894e0b301a0a1808080808080ff, 0x1a820),
  (0x62a5321b868a4a8e301a0a1808080808080ff, 0x5f801),
  (0x62a5321b868a4b0d301a0a1808080808080ff, 0x800620050584040c614120a40901044ac89201d12030a486213001025440098084280105400282c4128810103200291b70025f801f5200809093c480bda800ed20036a083148081d9000e8a0076042407012030200141000508010600040c),
  (0x62a5321b868c470d301a0a1808080808080ff, 0x4805120018808068a5a0485208b001c0db80131a087a9004b7023e2405ed40076900348601a428031a04076400210c0041600e8a0076082407012030200141000508010600040c),
  (0x62a5322b258a4d15301a0a1808080808080ff, 0x2006880c1480b083600382201c190024204540842a102c0c21222880700045a081150210a808a94521220901904e813321816403002c20c0c1480081553a0463e2031e1410fc80400c18c05204009848c54d210601b20500306a420a0b0c0a38382a140a50903640303201408022648c54b8d00942814a1206c80606402802c02ce940972940d3904440c0c9382363409e403032014192014100e4690c144a60f00306f2102a852229d023e128130c4430c818250c061a0230c0564a0814240c16016c00704403832004904216c9a028842a0c0424408a8008b45a50249d0261f802161810364094084c210a85090318680987804a16021091104a1808c42f90044a424413a04cc0424480c8a7408da50260842c0102a2004c53a047250411e007cd20207e0083e204618880f8030b0c0890190643022740987e00858604480c8a310a894c1c1b2800d8480943007e008901900102a204541808484215010064a7408c74504c3111003062004c02016018290003c0c82442850a1ca40664302c806004049a9c42208868094300045a0200c8003c0a7408da50260842d9002410911180a40182900102a2004c20a2809d0261f802161811203228c42a2530730c4420a28200708003c0801c2100263201808022608093640090022d14e8118e8a0c00c181b2800d8480943007c01a201c1900248210b64d0145860408868094300045a20099040616240640b0c083f04004922a7208b1085c901902c3020d604000f00350901a828c310a64805142850212220fc0104a180022d01012606c81120320c04254e811b4a04c108583e00d90084204541203229c02b1e0158210b46d017348081f4040443404a180022d19002400815030520100b1000c408ab03090501b090480c84110b000f0080130011680081544038081150828a00803231a04c9d02664302c80606402107a2826021224064410a5200708480c8a310a836122001894e21108c74900260022d00102a401136403032010990024080936403010044c10126c80120221a29c02a64302400520045a200708480c806c24400d1022ac0c241406c241203210442c003c02004c0045a002055100e02045420a280200c8c68133218164030320108168120fc014003120060c115606120a64011081150828a0800620401901b280115606120a64011081150828a080062040190250c14e8118e8a0810448082a0800a40f8030045a01821500384001e020a2803f0041f102161810221a0250c0800a4020890040ab20109000c410105080a20100b01006402089040190100b00102a4bc10d3a0443f0414e411c9a02d210612684b900240141200a050bf0024f81100141000508010600040c),
  (0x62a5322b258a4e13301a0a1808080808080ff, 0x272070d22464481142c08201c8060a4000f002220d900c0c80222048184051020288101056003802224402828c00700040981829011106c806020481a001892530300141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23175000 in
private theorem ok32 : ∀ p ∈ b32.map Prod.fst, Impossible p :=
  of_valid b32 (by decide +kernel)

private def b33 : List (Nat × Nat) := [
  (0x62a5322b262b0d0d301a0a1808080808080ff, 0x100344001e0110321310d2820940fc0407e04278282650480d4110121a0250c0440d02206800406b20108440c880062400d1200188003c08e0a8c00c18250a0089500c0830605100aa0cc2c08c41c01022a200708003c00f88120a2801a05418106884680604181a054a9223c806067a0063928347811a342864a0820060c0d80a028850101604a604440d0028a80144488819005112001e010026002034040588f0a091e064c2030051183090800406881150828a00080d0121a0250c1000c44f410814448102c00812280062100260200c8081220202c040190080b00101a23c0ce40090c2030028240140a184a00c24106120200141000508010600040c),
  (0x62a5322b262b0e0b301a0a1808080808080ff, 0x80b64021088190804a830109180a40ce822e3402220640bc40c566061f90040d0a100260105c0164284025459540084150003c0800620040595640662a200b224000f002ea2081a140b20c19d0448f822420a8b2a800411a15405681a14301480101620018801016e8a02f848178340b982040fc0859d005ce803e9201f0b00cf4407526032d30110144784a04102c11d1410141426e084ce8132930300141000508010600040c),
  (0x62a5322b454a4d15301a0a1808080808080ff, 0x1da400),
  (0x62a5322b454a4e13301a0a1808080808080ff, 0xc430a894c8f02609484149a8908dc4846e046041123b204a7e006b8282db40159c10acd0867a203353018e8a0a6e084bd022f2409cca02c94c0fb4800dac0000141000508010600040c),
  (0x62a5322b458a4d13301a0a1808080808080ff, 0x78444e1c1136290018848c0960162220586046c00a40903062122001895e801af200f4d006bc0831e141d9a00df04067a203353019e0a080a050bd0222020abc204e4d0164a607da40000141000508010600040c),
  (0x62a5322b462a8d0d301a0a1808080808080ff, 0x1d6400),
  (0x62a5322b462a8e0b301a0a1808080808080ff, 0x202c40098c4142206818405102020a5d410b9d007e0903f02816ba00a3e0171a80b8d804f4900f8580752603e12814f41080a0618f022f2409e2a02ca4c0fac800d6c0000141000508010600040c),
  (0x62a5322b462b0d0b301a0a1808080808080ff, 0x80130709888098a05b020c0520148280140a10026010244010168f0a09d90271680b000c4d4902e2c813d2403e1601f8240fc0a067a203a930196980f84a06782822020aba204f0d01652607d640000141000508010600040c),
  (0x62a5322b85298d15301a0a1808080808080ff, 0x18622040c0c18812001e00204480aa50081506160810026040511000c40222225458585820181600c409080a22001880444408430020448210a06d4096dc00a5e086bc0235a811e3a00b9d00405048d38212dc08b95027ac801c640400141000508010600040c),
  (0x62a5322b85298e13301a0a1808080808080ff, 0x801a2400313c0582003c0f034086058142c4016814100e4400e1000780420a8409501b80a405051800e0008134744170260804506409421a0323c0d03e02c137024db0123a80882f1033320589d02fa81806e409ee02088082a0018881206101054914234aa00003c050b01750303c8902a7403801a2400310007802020a022220111234e8035c14173a00e550167a2032d3018e8a0b9902652607a540400141000508010600040c),
  (0x62a5322b8548ce15301a0a1808080808080ff, 0x294c08182a0108500402a660300403900c016820e006205080130202880208334e204c6111da080f1240f88a06c6813da800ed20041070208508c1a06008b42002904041440098729018305414a60461a02c007000e08bb4080802260c412030540310281205801c11042140210c0041068006236e005a7042028186d40838d022086810430200141000508010600040c),
  (0x62a5322b85494d15301a0a1808080808080ff, 0x1a810),
  (0x62a5322b85494e13301a0a1808080808080ff, 0x24302),
  (0x62a5322b854a4b15301a0a1808080808080ff, 0x40a8801306029010911781a06b828264302100e4000f03a4180802263010903005805828003c0401130040a8c04240c0160160a100261468082060639844b8f00031048938a15194028c28046911da0808107428d00b001c0141600843020089942c040340a00815100260210a014812801830040a88013010850020a8010449001480102a4005208082840510db801f5200f8d00404848d3821ed40076900394808a340800141000508010600040c),
  (0x62a5322b8588cd15301a0a1808080808080ff, 0xcc810264289019061a020cc84080722083802028880062010510c31106029030109080722083802028880062010510210c010850af008a5c096b5021920240c40c00a09005028db80169c1096e046086810430200141000508010600040c),
  (0x62a5322b8588ce13301a0a1808080808080ff, 0x1a810),
  (0x62a5322b85894d13301a0a1808080808080ff, 0x24302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24840000 in
private theorem ok33 : ∀ p ∈ b33.map Prod.fst, Impossible p :=
  of_valid b33 (by decide +kernel)

private def b34 : List (Nat × Nat) := [
  (0x62a5322b858a4b13301a0a1808080808080ff, 0x42d00a0b0095c0f42e0060290c098203042985051446148006200409adc803a5601f8140d5284722c0a25703b2308600380300d01416008430000f03c0d028360426609b0b0432a2806430236005748300b98236c410c0070050580210c1a344061602748302b88236c410c0070050580210c182444f1240f88a0546140820a816c09842180108a9644c08e8a0db1202dc8020302af1240894c8d46440812a0f034080d01b46880c2c04e906000d01b2680a158140ac034f0504282c0108608006220489142d00812a02004c004099025091d141ae408d21242b88226430236005570146d88201412208491640340210a00415002089204890048502c3028006220481bd4803e3401101055a90264a606a340400141000508010600040c),
  (0x62a5322b86298d0d301a0a1808080808080ff, 0x3781020450670740620c1040c0d003448018330b0818584008160040910f440c08a0dbc081d4540ae2a070cc0a57049868a283c513ac0813c14132e049d44247a212f0889c4182400c1853604e1e007074008181800781000c42004c4003100504802814eb02030b0400782410860040b004214200689000c4001e0011110088919e005c7202f78007cc803d6400e3202184a00c24106120200141000508010600040c),
  (0x62a5322b86298e0b301a0a1808080808080ff, 0xe7401),
  (0x62a5322b862a8a8e301a0a1808080808080ff, 0x2a302),
  (0x62a5322b862a8b0d301a0a1808080808080ff, 0x1560c0512030641a200709000c402a8a400c190044d940c084113400c1b201a0940d0512030605400aa2461210d51027c0a06e01920182a0202a00505880130ba0a1c4142781a07e05031d141c41037c030774042ba82110303015448310452050a2004c2002920060c05512ca0605111400aaa0181500c411042140210c005512040b002048a88831882243080c009090048509f801cf002e39014bf003e64014f41095e047ad001d6400e3202184a00c24106120200141000508010600040c),
  (0x62a5322b862b098e301a0a1808080808080ff, 0x1b01a02b028440c80121506208b001c01086040052400e12b8283934059e0a0f80b0504509000c4f4140c003100404c0c82a0c411556043254080c82a0a0340620880404d8a06022064042183105800c82ac0070000f000a89001c28c9c02e4c814280d010860c007000809b2680b3c141800626288828a809800e004091200290c05208222400a0c0050520018882206f2a00f8d0074680b8a300c510208082a146054540800141000508010600040c),
  (0x62a5322b862b0b0b301a0a1808080808080ff, 0x167401),
  (0x62a5322b8648ce0d301a0a1808080808080ff, 0x2809a00f40601c091483202629021a22090340481601e80c428908026430b010382a0c2814098a4048160aa0abe02a1cc410600e823a28221a22c402203048955046038122105414685710089ac404cc40210026031028120680c41218e800c7020201c8820e007700ba41818c14046603837018240d018814060b02002900282c120680c40a0211a0182c0800a400a0b070540c702020606b1064804068b702242890f1240f88a06809a00f4060788520225018244800a401c1110a24054256520d0cc4026402503900c1206806091062092782826b409100e40b442f58809900d0401132002901804c120680c40a10e840c05204009801c09100260310291c14980264782a04b70220454812d03eb101248c0863a0031c080807220838104284800622aa08c07024420a828d0aeb102310089ac4040c40a0620923829324508f0540c0132140c444161409034048160a342a420a8aa02a9082a1550460c1222004c00e04b3880b988040c4122ea0851c80f180d0c405003d1100780c73409c7202aca08c07024520c8098a40868890044c120680902c0601531008825a0731d0018e04040391041c0c404220029080130520c801c09200290801300101a4f410c7052710048610180c41200a06005050c2c1031a24984521a7023e20c121d08084848070241086008428630812086810430482181184a00c24106120200141000508010600040c),
  (0x62a5322b86494d0d301a0a1808080808080ff, 0x1a820),
  (0x62a5322b86494e0b301a0a1808080808080ff, 0x24302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23130000 in
private theorem ok34 : ∀ p ∈ b34.map Prod.fst, Impossible p :=
  of_valid b34 (by decide +kernel)

private def b35 : List (Nat × Nat) := [
  (0x62a5322b864a4a8e301a0a1808080808080ff, 0xaa148905221c680464302513016203031010855a11aa828d50945568060a56045e01b8d00944c048aa25052852203814440c03c06052b008072031048003c04005241085a0060d04216040327c0a06aa42320702c007005058014a440202a2004c62021014a441481205292005060028280a56004032005050282c01481202089010543300a080a160529405058029024021680208920285804055a94053b804b0605002829550192bc04e650110014900384010b400f018282c01481204234005051001480411201015620212001882020a101444149604444565018c4012005063c2502003c02151115e025a50462028801015474504c8605550518e828842140082a01086033a04a7e004bf00355811f1a00a6e084af022e340800141000508010600040c),
  (0x62a5322b864a4b0d301a0a1808080808080ff, 0x25302),
  (0x62a5322b864c470d301a0a1808080808080ff, 0x63408),
  (0x62a5322b8688cd0d301a0a1808080808080ff, 0x902a042143240299e0214f410d781063c2826b40925e04f681032c408199080140a16e0471c80bda800ed20036a082086810430482181184a00c24106120200141000508010600040c),
  (0x62a5322b8688ce0b301a0a1808080808080ff, 0x1a820),
  (0x62a5322b86894d0b301a0a1808080808080ff, 0x24302),
  (0x62a5322b868a498e301a0a1808080808080ff, 0x1ab401),
  (0x62a5322b868a4b0b301a0a1808080808080ff, 0x1e3401),
  (0x62a5322b868c470b301a0a1808080808080ff, 0x1e3401),
  (0x62a532338528ce15301a0a1808080808080ff, 0x1c41206041802a9110a241408480382270d4038b00240888481c892302120e201802ce1a02c00700045a0020541312851412281091c502080a1624185600380022d00102a9006400a0a080130800a47160038a2024089002818890f0c003114240d800e00081556a046b40a3e340110303788a063c283f20800d8a004e480162141b10871202036c0d01128028282004c01152248c0904284800624107008013002818e904834f007c45035a811ad028b8b00085120038220c4090040a900149e028506985c9181008a15042848006208121040910400980140c748241a7803e2281ad408d68145c5800e24802144800e088102a0081128006201041bc68035a0517124000e088210a0081500843036e005a7042e24080dc1006e042086810430200141000508010600040c),
  (0x62a5323385294d15301a0a1808080808080ff, 0xb11a15005408181883510181605095020a2814084860418001e010026162342a00a810303106a20302c0a12a041450281090c0830003c02004c01052008214db801ad408f8d00440911000c40141234e084210a0081502dc08b890103a2801d10200141000508010600040c),
  (0x62a5323385294e13301a0a1808080808080ff, 0xcc8204649031204189400c49006244031220028280140c604c114280d200c840903081220082900410a8e980c745061a606e240800141000508010600040c),
  (0x62a532338628ce0d301a0a1808080808080ff, 0x406b201a18c22046111281090310441085020948389040c083060414502120154488251001416c844848032240888a281405885062088058480381271048389043201a005550214480620880aa2404548616082810900a8a8a042490222185820825104120ac4112620a83184411d1410c8a4062088210a01086069c0880a0a080130800a402a2a28109240888616082094410482b10448191480141410026310540800a4c611047450431044108500409102058010244800a46d410f80a17184080454892302410a1200189041c08006201041aa03a218822008ac04214002034412900409100a0a100148da821f0142834c2f184092460402285410a100820d000c41024208122318600e24080dc1006e042086810430200141000508010600040c),
  (0x62a5323386294d0d301a0a1808080808080ff, 0x780e05c111124144921c02810900078153111c003234e0441b0440d80a0c0a80060a88013005112f2140a0a282a83820d902022835705048a604e08907044449051008a0d2438050212000f0080130408a88006210026200188028240140a220c194015060418209440144480282c400980cc140060aa00188400988006200a090050289b8210c0a8042140210c029a0b71408382222408886160820944104828007800450606c05060540210a002814704483822224088861608502121022a1051404128820905000f0008a0c0d80a0601506054003054028142004c04214002035000c4020850105211060ca00a83020c104a200a224014162004c0660a0030548830650054181060825100511200a0b10026033050041480208540031080131000c40141200a051370421815008428020488102c10038480062000f00409080410a102443890103a2801d10200141000508010600040c),
  (0x62a5323386294e0b301a0a1808080808080ff, 0x405900148e08a05145000f04a40190604182004c081223c250366409ccc80664c00312201890208430020580082911d1414dc1080a061a702267409f0a02c34c0ecac00e240800141000508010600040c),
  (0x62a53233862a4a8e301a0a1808080808080ff, 0x1c140)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 27000000 in
private theorem ok35 : ∀ p ∈ b35.map Prod.fst, Impossible p :=
  of_valid b35 (by decide +kernel)

private def b36 : List (Nat × Nat) := [
  (0x62a53233862a4b0d301a0a1808080808080ff, 0x1c140),
  (0x62a5324b258a4b15301a0a1808080808080ff, 0x24302),
  (0x62a5324b262b0a8e301a0a1808080808080ff, 0x25202e414880d230020b80208d00a06802a24000f0104c48022a8001e02002924022c826280202c480458200c8800a40c0830411a0140d005448001e03062408291005448d080bc8045904c500405801015460d00080b13c1118e2a08fa4040a8913c1415d410ec5014ae8121740a41314056120090d004058082340411a0080b0826280101515d0247c2062e302cc0a064030320088aa303010154a8c0f4202e05448413112098a0102440405801015020580cf01247c09b2c08c80458c051100306c4150020b806822e602880823405d0180385005116a282810a8a28a0280e828b2c08e4d01504c5004058050344003103020c082e005085000f0200188602889008b2098a20060d100e00202c48045a546078830241314180a220060c0202a9008b180a2030289000c4040910101600405408160c8012209890028300141441350515043c4502202121014839e004cf0234540800141000508010600040c),
  (0x62a5324b262b0b0d301a0a1808080808080ff, 0x192404),
  (0x62a5324b454a4b15301a0a1808080808080ff, 0x24302),
  (0x62a5324b4588cd15301a0a1808080808080ff, 0xcc844003100820cb3821b5408da9044050295a4108fa00a5e0852e8425f4012de00b4e084d70225b409cb202f69002086810430200141000508010600040c),
  (0x62a5324b4588ce13301a0a1808080808080ff, 0x20750103a8241853090a1009501006850c1202a1414300d80064409500211504042401026f8140c715074a80b95600caa02614c020838060288800620105130a409043408218106a080350201a80800141000508010600040c),
  (0x62a5324b45894d13301a0a1808080808080ff, 0x409b460882c30251c021b00290244525341321815a8145051400281400813400310200d1e22810c41400e08ad50239342149e10c003100204d834253e2049f202005049a3405af200f4d004082155c409c9a02c94c0fb4800a382000141000508010600040c),
  (0x62a5324b458a4b13301a0a1808080808080ff, 0x24302),
  (0x62a5324b462a8a8e301a0a1808080808080ff, 0x1d5400),
  (0x62a5324b462b098e301a0a1808080808080ff, 0x3d0503450140c0150284180404c10068010134003102b81014828b2c08d15040102442029010109628883a680393405eaa00628c02146054540800141000508010600040c),
  (0x62a5324b462b0b0b301a0a1808080808080ff, 0x2004c1002604052001016f8140e2c814c0511000c49e0a0c003100202c20212a2a881954425a20bf0281d4902005068080b0148288f410c84d023c0c2ab803c9050020b8000780a1a0250c090521800aa25800e01010902058010244010162004c2002931604a024240121455d0071680be920196980f84a078680bd6400ab2046a4c03248092130200141000508010600040c),
  (0x62a5324b84c8ce15301a0a1808080808080ff, 0xf3801),
  (0x62a5324b84c94d15301a0a1808080808080ff, 0xf3801),
  (0x62a5324b84c94e13301a0a1808080808080ff, 0x430d03001c010922084897603002320dd80480608302141a101900c40a3b40877010440424a1a020422476810007824003c010109021120210c0108503010c2048902324802818014140464180505060288ae02483041810a0d080c804224010520082155c14179c00a6e0867a203353018e8a0ace085e50232530300141000508010600040c),
  (0x62a5324b85298b15301a0a1808080808080ff, 0x28302),
  (0x62a5324b85494b15301a0a1808080808080ff, 0x2004c020153000c9000c4084305781063c282f38016dc00df0044f9023ce401be080cf050404848d38217c408f6a003b4801ca40400141000508010600040c),
  (0x62a5324b8588cb15301a0a1808080808080ff, 0x21a0a0402c009093c082a8322824064180a20022d0024280402c010418020555e04149d10a1e886b02a31c151ad028082888c3404108501e881e40341064455a05024068186808414442029008428080849b70031e1413dc00de20467a2033c14169c109e6042086810430200141000508010600040c),
  (0x62a5324b85894b13301a0a1808080808080ff, 0x25703823a0204a83622086020ac0982209220007811c1c1bc04899580c382c16c410c0070286808007802570340950781a06d8c00a1a20f0248882888007801c1220e015030540100b06c00a40950521243201a081222101480808480204d8244450c11042140210c1838250c40c64c0970224802424012145781063c2837e001af200df04067a203353019e0a081042a9c8132530300141000508010600040c),
  (0x62a5324b86298a8e301a0a1808080808080ff, 0xf3801),
  (0x62a5324b86298b0d301a0a1808080808080ff, 0x186404),
  (0x62a5324b86494a8e301a0a1808080808080ff, 0xf3801),
  (0x62a5324b86494b0d301a0a1808080808080ff, 0x25302),
  (0x62a5324b8688ca8e301a0a1808080808080ff, 0xdb801),
  (0x62a5324b8688cb0d301a0a1808080808080ff, 0x30540a4480b83244c1543e280400980b82a768102b40a18e60030a0a4107020018804144d2302960340102544009800a0b40031008289a460512b817c0a046a607a6405012140060a900149000c42004c00406a808b104304052240201a004850610183090436e0073c0429e821e7200f6a003b480020a226d410629010210a10434082181184a00c24206120200141000508010600040c),
  (0x62a5324b8689498e301a0a1808080808080ff, 0x60d815044481881800a0c0620a36600ba34059f080c7c4066c6031e1414dc10bc6044082154d409c5a02c98c0fb3001d940000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26505000 in
private theorem ok36 : ∀ p ∈ b36.map Prod.fst, Impossible p :=
  of_valid b36 (by decide +kernel)

private def b37 : List (Nat × Nat) := [
  (0x62a5324b86894b0b301a0a1808080808080ff, 0x80b20029080130474190160c08084aea02275811e2b00d1d806cac0135301f0940bc6044082154e4090121270d017b5001da4006d410594c03148092130200141000508010600040c),
  (0x62a5325384a8ce15301a0a1808080808080ff, 0x102900810a80062010419e7002d38217160038a042086810430200141000508010600040c),
  (0x62a5325385294b15301a0a1808080808080ff, 0x2503812814494181480150210a0a24143020c000f0080130400980408920d80b60180f188150450781a07e05020242469c10fca0020018803406020a400d02be4801f2080716003890103a2801d10200141000508010600040c),
  (0x62a5325386294a8e301a0a1808080808080ff, 0xe102),
  (0x62a5325386294b0d301a0a1808080808080ff, 0x1214009090c2c21e260138c48a82243c0d03f028139c08fca003e4801f2080716003890103a2801d10200141000508010600040c),
  (0x62a54663262b070d301a0a1808080808080ff, 0x48302),
  (0x62a54663454a4a8e301a0a1808080808080ff, 0x1b9400),
  (0x62a546634588cd0d301a0a1808080808080ff, 0x664220018804106f94009ee007ac802d38218fa0090088bac042d68211fa00bca08473812028141dc088ed0272c80bba400e2180710a02086810430200141000508010600040c),
  (0x62a546634588ce0b301a0a1808080808080ff, 0x1004c4a4c402025410068201110802600202c0410615e0880b0914580985605e210201041a00189e320171d0038e800340901a840f8140bce007ca403e128179410f10c0388501043408218106a080350201a80800141000508010600040c),
  (0x62a5466345894d0b301a0a1808080808080ff, 0x6180a0802600702574881ba1408f30278680ac30063a444034418711113b40197a00f94807c6403653014145020029080541e1281014123ca084082153c409d1a02d14c0f74800c382000141000508010600040c),
  (0x62a54663458a498e301a0a1808080808080ff, 0x50c4808522024a500d0160c4140080982025593421c3902ca40500404c1012ac9a10b460a54285186214969080494a031050a181809291010540082243d8090ce044f60067a803b340161102558c04028283d811c9a02ee5003846014230294a04308a0184440c220200141000508010600040c),
  (0x62a54663458a4b0b301a0a1808080808080ff, 0x1000c40080b062060092440c01a020894a58405ac20800a40080b08026042c30188180c4140858488054004112201110fa02435811e3801f1a00fc82060a609f02819da00f94807c640365301f0940809091e5043a3405dd2004e9023248090530200141000508010600040c),
  (0x62a54663462b070b301a0a1808080808080ff, 0x48302),
  (0x62a5466384c8ce0d301a0a1808080808080ff, 0x8006203101a1019194a04e210243181018291043040903402112005051000c4062032203a3001c00302add02004c5404252005e13e21024318114582002c1422f01916c0c18291000c402083671014240d00844801414084860474204022230d011007801a224228905d40817440caa607aa480b9060ee90037408023a10201110848480702410860084283ce005e5043c4300e214018e042086810430200141000508010600040c),
  (0x62a5466384c94d0d301a0a1808080808080ff, 0x21868045c0b0080d2832218504403c2201e0920a2802b0240182a8d80aa8b0214191192014c90121d6020c3110200983bc00f90a04182893c1412011118680a00188084447944084819007825000c404222042180210a03b811fd000fca005e700202824794109ce04774801aa40400141000508010600040c),
  (0x62a5466384c94e0b301a0a1808080808080ff, 0xf3801),
  (0x62a5466385298a8e301a0a1808080808080ff, 0x6125010284842910181600c40904218000780402a0040890050500ca500811203294020448088900202ac22120050504013001414bc028d705067a0833c14102224400310770122f4095dc009ee0047f0033d0119cc08e9d005e50423b81153a04ed50024a8112540400141000508010600040c),
  (0x62a5466385298b0d301a0a1808080808080ff, 0x186404),
  (0x62a5466385494a8e301a0a1808080808080ff, 0x46302),
  (0x62a5466385494b0d301a0a1808080808080ff, 0x42180210a11c14582382020458082900410a30d040620504243027609109446602100a2240811600a0b420c53300480182a8018318682008a0c188141090c10088842415f028102085154c09770027700933a049ee0047f003ae40197a00809091e50423b81117a04eea00374801aa40400141000508010600040c),
  (0x62a546638588ca8e301a0a1808080808080ff, 0x17a04f10090844144022200a0c0080a8c54042f409e20124a5101848484220a201110050600405462a0220509042180210a0f38015dc00bca08477023c4300e21404a5022086810430200141000508010600040c),
  (0x62a546638588cb0d301a0a1808080808080ff, 0x53c221a82406a840245200820c02424516024a1120350481a0641cd086198125082809148821820090a0c34118e405eb002e5901453c221a8240c60a34a096382932841806a840245200820c02424516024a11207701261a8030d08186808210c040222eb010b5a087ec003f280179c009ee005e50423b811e2180710a02086810430200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25650000 in
private theorem ok37 : ∀ p ∈ b37.map Prod.fst, Impossible p :=
  of_valid b37 (by decide +kernel)

private def b38 : List (Nat × Nat) := [
  (0x62a546638589498e301a0a1808080808080ff, 0xe22401a814a188810454287022730202009840254005053001c0020269e820a870100780c09448c1b0284218380581000c41c44800f08a521200242ac0070042182006882009840254400312b8282d3821d1302ca5011428518360561102005051840493d401ab180f08c00082154230294a04308a0184440c220200141000508010600040c),
  (0x62a5466385894b0b301a0a1808080808080ff, 0x12f401),
  (0x62a546638629870d301a0a1808080808080ff, 0x48302),
  (0x62a546638649470d301a0a1808080808080ff, 0x5784063c283f02818e2a0c39504e70225d103823a01868409aa064d303ba140c11d00c34204d50326981c783066c123b20909b044e69013c85031e1410228300d01b10108212901004c0892233c08205112d90287290178060848306c40606201820060cc02846010310682a44190c0206c00704203800a225220d001a03084a4040131220d04050b28a2400680c2129002283080260449111e14133a04f00e0310089c0304c41822012a20060d220d001a03084a4040130804a8e0182120c1b001c0880e080183300a118040d000c404032186840c3404003c0801c208026100148200980080d62009042430024180120a6003818040c02414c401252041a3c0c2030161094801444840131e04a133a04e6208081425003448006230081b001c1080e080183009050100c8f882110909100a8080444a288801a032012a18004c21288028a8009050424310034400c15000f0080444a288801a0508026100950c020620150009050100c8a2c0830c05620112001880410a020a4411d00814240182a201112890a0c312012468062b001141945811c81040448b062050108d0051120080d52041a44981224480180b01d1200829002414f8140c11d0042521224c0001e010284be050304740109484893000078040a122015010088a3c88202414040324f81063c2827381130c09042180210a15c14100141000508010600040c),
  (0x62a546638688c70d301a0a1808080808080ff, 0x7c5003e0c1ba040e7200b35084f32005d12130d40186840c34041086020111770085b9043ae401ae880d70505f1042024141dc08e3901775001ba400e2180710a02086810430200141000508010600040c),
  (0x62a546638689470b301a0a1808080808080ff, 0x23c28257103823a0411b0000780c1a0208428621303c0d03aa480fc040fa0a06ba2036530193b00554c07c25035c1417c410ace044082152e409d1a02d14c0f75001ba40000141000508010600040c),
  (0x62a9321b458a4d13301a0a1808080808080ff, 0x1da400),
  (0x62a9321b85298d15301a0a1808080808080ff, 0xe7401),
  (0x62a9321b85298e13301a0a1808080808080ff, 0x2024a4b441752603e4481f0340e95400809292d1055498180b0534aa01202c050b01011120210a00815004089570507ca8033d10196980c745074a809203809018130a08185020c280800141000508010600040c),
  (0x62a9321b8548ce15301a0a1808080808080ff, 0x24302),
  (0x62a9321b85494d15301a0a1808080808080ff, 0x1a810),
  (0x62a9321b85494e13301a0a1808080808080ff, 0x3a8413299040fc80026418210a0199100cc82480b01841100414880062080a13c85031d14196a02e958034a601203809018130a08185020c280800141000508010600040c),
  (0x62a9321b854a4b15301a0a1808080808080ff, 0x790a0658208a340440944080819a8490a34042a92411096031028d380969a04bce005c7800d424851a02154922d8820e3c000c40a050580290241086002089042142582095c14110103400313d4803e34010121234e086d480b2c300960a028d022407012030200141000508010600040c),
  (0x62a9321b8588cd15301a0a1808080808080ff, 0x24302),
  (0x62a9321b8588ce13301a0a1808080808080ff, 0x1a810),
  (0x62a9321b85894d13301a0a1808080808080ff, 0x1086008428400311811100410ae6204b620224060802814d1a02f6a003b4801a5600d2980362042407012030200141000508010600040c),
  (0x62a9321b858a4b13301a0a1808080808080ff, 0x3c4902939210a4a005248029220149029204a0104490045421222c10706093002b028034060ac033020a0210c002428c107000d0182902401816084300104480204de4281901600305220018820284604447a9007c6802d88086160476a003b4801ca4086c40828d012407012030200141000508010600040c),
  (0x62a9321b862a8a8e301a0a1808080808080ff, 0x144488411051052200822c4009800a0c2002a084e9252348411a4206292caa00c08a0050a40ba40c5c60627807a81a4c01d21031488220a0508574422288891d1880b2a8030228288980d380969a04bce0068a880e3c00a20642088284b02f1c34071e00515100290281086000a0a04214240581000c4a22600104580484c040542004c00506100150800a8201ac30a82184c922982771a10228d001904c014184512428e0880704d4544071e00480b0200188181500c4110421401024408160615040320983104555810a280c02048a50148014180640b100869a00d014824121894a0290105c010860040b00080ab90583202c04110502842a00188822888006208081bca803e340171a04515012407012030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26640000 in
private theorem ok38 : ∀ p ∈ b38.map Prod.fst, Impossible p :=
  of_valid b38 (by decide +kernel)

private def b39 : List (Nat × Nat) := [
  (0x62a9321b862a8b0d301a0a1808080808080ff, 0x551404091004068801300242440054104a204040c412884105207c50183025824480a40a015541811404120a0a40a2002a00203405512040b002048a88890d380969a048fe004048482f80571e00104a2104149820e00f8a00090905f00b564408e1a038f0002902810860040b00421424058020206800624b9014bf0039a821b3a00b9d0053704257811b3202b8d022407012030200141000508010600040c),
  (0x62a9321b862b098e301a0a1808080808080ff, 0x2a302),
  (0x62a9321b862b0b0b301a0a1808080808080ff, 0x51544010244040580080b20829004848c08a06a440480b02001882028460444789207c45031f1018e8a0a7a084af023634056a40430b023ad001d6400e3204352042407012030200141000508010600040c),
  (0x62a9322b85298d13301a0a1808080808080ff, 0xc08888006201111005028c08183000d5b01414054197021c9c10862048070455e041ae0a0f1d0074e8033d1018f880cb4c04210a0081508e8a088082bc88138740594981f59000370401b81000141000508010600040c),
  (0x62a9322b8548cd15301a0a1808080808080ff, 0x1a810),
  (0x62a9322b8548ce13301a0a1808080808080ff, 0x7868069098120780802640115201f808e2a000ec800760101b00ce0a80100e4410701402d1c0a85100e409cc0c4e40f2414803d03b8a800240d0800a83000d280a8085424a02a03000d0481a00204c25a07705400807220838104284d28121800690015105224060a800409831029000c42004c0060580302d000c42dc08842180210a0a0168e054289cc0c4e40e07a07920a40481a03102810860e85408481a085424a02a0215090481a031028018163000d64e08648290e200a08430004099c1501042846144040031184110a0168e054289cc0c4e40e07a07920a40481a03102810860e85408481a085424a02a0215090481a031028018163000d64e08648290e200a08430004099c150104284614404003104041420288800620104183a281043408218130a08185020c280800141000508010600040c),
  (0x62a9322b85494d13301a0a1808080808080ff, 0x1a810),
  (0x62a9322b854a4b13301a0a1808080808080ff, 0x1484c001a03400311a0190a32020922c474c00c0035a1320861a0021162b41800340640054521302186810c304604140620501802c141600422c0201500485002424d2980d70504bd023a3500d0b8030b02181031938210a409570147c68022020af1204c94c0d468101d900084280105403a2801d81000141000508010600040c),
  (0x62a9322b8588cd13301a0a1808080808080ff, 0xc088880062048190100b0028240140a048150210a0028140402c0421826a6031e14175204b0b0222e408d88088218208082bd0813da800ed200362042086810430200141000508010600040c),
  (0x62a9322b862a898e301a0a1808080808080ff, 0xc08a0040b0005051811400816001013400e1200189e8281ae0a0b423001d00c1e10251301781a0706c0b8a6049d180bc50243d0095c141d1a02e1d01614609e340110105785027546010a302a2a0207a4003c2801e82000141000508010600040c),
  (0x62a9322b862a8b0b301a0a1808080808080ff, 0x4d41490026104910003c06044475030144815560c0d514047070181111444c006c0334212200188c2c088fc00c7c0161e80a5f801f1a00d9d006ae8031f1012bc0888082bc481347405949818764003a2801d81000141000508010600040c),
  (0x62a932338528cd15301a0a1808080808080ff, 0x30222200188189400c49006244031204189100141200a05200188041066dc00d6a047c6802d38212dc08b89022086810430200141000508010600040c),
  (0x62a932338528ce13301a0a1808080808080ff, 0xe2408),
  (0x62a9323385294d13301a0a1808080808080ff, 0x6044440031005028c0818084280205423a2821b900020857910274680b0d303d2b00389020370401b81000141000508010600040c),
  (0x62a93233862a498e301a0a1808080808080ff, 0x1c140),
  (0x62a9324b84c8cd15301a0a1808080808080ff, 0xf3801),
  (0x62a9324b84c8ce13301a0a1808080808080ff, 0x6281201e11687805c5401080c861044382a001089020212084283ce005370433d1018e8a0ace0866a601043408218130a08185020c280800141000508010600040c),
  (0x62a9324b84c94d13301a0a1808080808080ff, 0x843004214010891000c47054026e0867a203a5301c6b004d4c07c85031d14159c1080a051e50220410ae6204e2d0164a607da40000141000508010600040c),
  (0x62a9324b85298b13301a0a1808080808080ff, 0x28302),
  (0x62a9324b8548cb15301a0a1808080808080ff, 0x210c01085070d00384a02086810430200141000508010600040c),
  (0x62a9324b85494b13301a0a1808080808080ff, 0x13d101),
  (0x62a9324b8588cb13301a0a1808080808080ff, 0x5605006054800a8022a44d44104b605041c0c126030282a908a0e0a80604140090a0100b0e0a08084284003100204c8022a10148042140404251e1417d400cf440678282d88086160476a003b4801ca4089a980362042086810430200141000508010600040c),
  (0x62a9324b8629898e301a0a1808080808080ff, 0xc1c08084280111200485418822b8c0882048b3c0429e8219f080ea8c063c282ba82100a0a3c60470e80bd54009d180428c0a8a8114540400141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25605000 in
private theorem ok39 : ∀ p ∈ b39.map Prod.fst, Impossible p :=
  of_valid b39 (by decide +kernel)

private def b40 : List (Nat × Nat) := [
  (0x62a9324b86298b0b301a0a1808080808080ff, 0x801304009810148042140102440101630144709a0600709f00c1f0160811122001890f40586982c84c123a20b5f001cf020e705078e8033d1018f880c745068e80bd64009c9806190230c8092130200141000508010600040c),
  (0x62a9324b8648ca8e301a0a1808080808080ff, 0xf3801),
  (0x62a9324b8648cb0d301a0a1808080808080ff, 0x386800210a10434082181184a00c24206120200141000508010600040c),
  (0x62a9324b8649498e301a0a1808080808080ff, 0x18f401),
  (0x62a9324b86494b0b301a0a1808080808080ff, 0x31186404849180d00080b435c06e410b1b08562305d6821082c140e40a3010510581bc05830474041244000f028ec03656008fa00f948067a2031f1019a980e7810738283000c4f2140c7450408215c640987a02d94c03148092130200141000508010600040c),
  (0x62a9324b8688c98e301a0a1808080808080ff, 0x74c04cdc0161e80ad880860e04766003b2801c94089b180362082086810430200141000508010600040c),
  (0x62a9324b8688cb0b301a0a1808080808080ff, 0x25302),
  (0x62a9325384a8cd15301a0a1808080808080ff, 0x40a402042a001880410679c00b4e087e5001f24007160038a042086810430200141000508010600040c),
  (0x62a9325384a8ce13301a0a1808080808080ff, 0x2052010215000c4020833ce0063a6031d14159c10b8b001c4811043408218130a08185020c280800141000508010600040c),
  (0x62a932538528cb15301a0a1808080808080ff, 0x5840c191488214240031183500c08888026400d0180820c0340af9040010418401284009801212100260020551d141900680205403102481288800620808580680c0410601a057c8200302c01881208430020448210a0f380169c10fca003e48012c30071600389022086810430200141000508010600040c),
  (0x62a9325385294b13301a0a1808080808080ff, 0x400e1200188003c040054781a063a282c0828012142ce0870ec0139300020857190274680b0d303f94007c9001c5800e240800141000508010600040c),
  (0x62a932538628ca8e301a0a1808080808080ff, 0xdc140878c0d354413c300012132002a080130a8a858006210026040129e16015c540f81a07705021e3034d5104f0c03c0d020eb0361540781a044042d604c01004a6a0a1608509000c4820e07a0a040484c800a82004c40031186893e16018f0a08115237018268a9161540781a07e050218112044890605425a80bf02810f181b6a80135440e04a09e180781a04c2900610906154000909900150200942004c40132014214c3449b0a2059580135440c2a200728103908904444181500c411042140210c0c3449b0a2059580135440c2a200728103908904444181500c411042140102440816080062010419e7003f1800f8a00387001c30210434082181185040c28106140400141000508010600040c),
  (0x62a932538628cb0d301a0a1808080808080ff, 0xf3801),
  (0x62a932538629498e301a0a1808080808080ff, 0x8ce07f00c0b238008a84a08e80c08280c089022448210c0081600c0a86398023c6031e141020857150274680bf1800f8a00638c0214604e1c0070c08185040c28106140400141000508010600040c),
  (0x62a9325386294b0b301a0a1808080808080ff, 0x48500242430b083198266620b656008e980c74504e70232130402085719026c680b0d303f94007c9001c5800e240800141000508010600040c),
  (0x62b1161b85498e15301a0a1808080808080ff, 0x100a2080415000c410103591200c0d0164500b2180591012407012030200141000508010600040c),
  (0x62b1161b85898d15301a0a1808080808080ff, 0x40288201054003104040c9b8214dc08d91200c0d0164500b2180591012407012030200141000508010600040c),
  (0x62b1161b85898e13301a0a1808080808080ff, 0x1a810),
  (0x62b1161b858a8b15301a0a1808080808080ff, 0x100a2080415000c41010327e005370439e80031a0407a042407012030200141000508010600040c),
  (0x62b1161b864b0a8e301a0a1808080808080ff, 0x9f801),
  (0x62b1161b864b0b0d301a0a1808080808080ff, 0x805104020a800620808193f00297811cf40007a082407012030200141000508010600040c),
  (0x62b1161b868b098e301a0a1808080808080ff, 0x80a104040c4020aa6a04d8d0173b0012038090181072100390401c81000141000508010600040c),
  (0x62b11a1b85298e15301a0a1808080808080ff, 0x144404),
  (0x62b11a1b85494e15301a0a1808080808080ff, 0x808a0404484a3417310419881009c9000a0604ba06808a0084300040aac0a0824702a0064480b00c051060406020a44003108090820284b2140591012407012030200141000508010600040c),
  (0x62b11a1b8588ce15301a0a1808080808080ff, 0x1a810),
  (0x62b11a1b85894d15301a0a1808080808080ff, 0x108500140a0040a8100b09b811b1a02d8141048e05400c890160180a20c080c04148800621012104050964280b2202074502407012030200141000508010600040c),
  (0x62b11a1b85894e13301a0a1808080808080ff, 0x1a810),
  (0x62b11a1b858a4b15301a0a1808080808080ff, 0xec80202240210a0041500e8a0076042407012030200141000508010600040c),
  (0x62b11a1b862b0a8e301a0a1808080808080ff, 0x202281011201e9000f0a007a082407012030200141000508010600040c),
  (0x62b11a1b862b0b0d301a0a1808080808080ff, 0x9f801),
  (0x62b11a2b85298d15301a0a1808080808080ff, 0x144404),
  (0x62b11a2b85298e13301a0a1808080808080ff, 0x144404),
  (0x62b11a2b8548ce15301a0a1808080808080ff, 0x19680d47010a1a0232d01a8e0204342480a1208430042142c88106040aa0222080720c88906040a100e449150200188644483020501142a001884048420244410c10c88906040a0228501041a001884048410105080a22c8c0164300b2140591012086810430200141000508010600040c),
  (0x62b11a2b85494d15301a0a1808080808080ff, 0x1a810),
  (0x62b11a2b85494e13301a0a1808080808080ff, 0x24302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25650000 in
private theorem ok40 : ∀ p ∈ b40.map Prod.fst, Impossible p :=
  of_valid b40 (by decide +kernel)

private def b41 : List (Nat × Nat) := [
  (0x62b11a2b854a4b15301a0a1808080808080ff, 0x63408),
  (0x62b11a2b8588cd15301a0a1808080808080ff, 0x808a040448400310210c0a9908c900a020163250214f40137a00866420050489b8214dc08c10c10809102028836a04d39016c8c0164300b2140591012086810430200141000508010600040c),
  (0x62b11a2b8588ce13301a0a1808080808080ff, 0x1a810),
  (0x62b11a2b85894d13301a0a1808080808080ff, 0x24302),
  (0x62b11a2b858a4b13301a0a1808080808080ff, 0x8006200d01bd4103e8281b5a00f94807c6403a530130205101223c25022020ab5204c94c0cc68106340400141000508010600040c),
  (0x62b11a2b862a8a8e301a0a1808080808080ff, 0x145404),
  (0x62b11a2b862a8b0d301a0a1808080808080ff, 0x9f801),
  (0x62b11a2b862b098e301a0a1808080808080ff, 0x780c808900842800f0190112010850040b00101600404c0141800a0a400313c8183e40c102a24580b02808886040af2060815122c05806040a8006210121080911e3401f2840f90a06ce803ea201f1900ea8c07c45036340510105428c0a8a8114540400141000508010600040c),
  (0x62b11a2b862b0b0b301a0a1808080808080ff, 0x167401),
  (0x62b1261b85898b15301a0a1808080808080ff, 0x84300421432458210922c9130a4c9873c0801990248070400313149101f9000760403b012081900340a59910aaf007c0d02d8c1170e0118740c058281086030e03004aa20890861d0307602031050058281086001214009090c3814108600121208c8a05e8139e04093a0249141046510c08120160a08182806815000c402222011120c360661b03900a230280a001881085002222480b023a282900d06040976024421244c02a0f0940d60544210a0900e0601503020482122440212201484003104040cd9900f0940d60545a02a01085048070300a8181024109124045010084901120db8014dc10b66042407012030200141000508010600040c),
  (0x62b1261b86898a8e301a0a1808080808080ff, 0x31c81c80b018054063303084304745043f200d09100d490474504352401085048070300a8181024109124045010084901120db8014dc10b4e046407012030200141000508010600040c),
  (0x62b1261b86898b0d301a0a1808080808080ff, 0xe408),
  (0x62b1262b85498b15301a0a1808080808080ff, 0x8264e0102a82244400c18c01300450682242084889201c0109120c483411210212241092232a81994c0c18828060680f024142c0b30180d9811c9c10f62403300c19881030d014103218144002c18801a2400310100a80102a0303403105004850024248f0a0e7810248581242840620c520c0b1c1099c14153a04d84c0c0680d9e04092281481c080ea110448480062400c1a081900340a01214009091201c0c02a00848920228101120483063000d0181a0020540c0580620a491a0208191003061030300d01a0890841f03cc03008d8080c0d00c4140160a0201500485002424cc028490700c3404c0a8060510000f00a1836900e082242084888c0034c02a000c0d00b06101140024242860d809092905081e0480d60224038208908c02a000c0d202280020551e141cf02000d02a001882020a101441854640484851d03822424003120060c024283004c080a20020545991168488300a8021245241c070c08584c0f300a0900d01091120224080520402124045020224040511000c4076020090a00484810860801a2400310007802020a02222011121c2500e120200141000508010600040c),
  (0x62b1262b85898b13301a0a1808080808080ff, 0x10034480062011112486800c418801a240031008889243400620c0090a004848c0812001e004218200689000c4001e0011110100b10034480062000f0101120044440402c100a40210a040212f4140cbd007c2603e1281101054b9026c26072740400141000508010600040c),
  (0x62b1262b86498a8e301a0a1808080808080ff, 0x1e0308888840c0c188140c4120dd024338090448401e030394802122422222060340310900a0b1241c006e0208181a00188900d008428400d1200188003c0084280111100889001418062120141600484c0202a01e0524034040c0c1085002224400310028302020a1014436e00537042808902014834e045c4500e220200141000508010600040c),
  (0x62b1262b86498b0d301a0a1808080808080ff, 0xe404),
  (0x62b1262b8689898e301a0a1808080808080ff, 0x12f401),
  (0x62b1262b86898b0b301a0a1808080808080ff, 0xe408),
  (0x62b1263385298b15301a0a1808080808080ff, 0x124404)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21645000 in
private theorem ok41 : ∀ p ∈ b41.map Prod.fst, Impossible p :=
  of_valid b41 (by decide +kernel)

private def b42 : List (Nat × Nat) := [
  (0x62b1263385494b15301a0a1808080808080ff, 0x216400b06005829162c195602154c0a4858080a2260409240382b8a03e428122e81915c0ed8a01003840d60215700da1220555032a981660183300a01ac1048070302808007811e141b720094740d201c0c081211054000f02903081091248070302048310280811601a030141a005828080548f0a0da901404850024240d602240381810240181a0160c00909035808900e0604090040abc85031e14101a0540031008214041484bc10b7204408291000c4f2140a9d0275480810860012140090918054018814801c201052046c111e441d1150e60183300a0003c008489478507c4502553020d608240380210c0c02a0604091008488052018814801c201052046c111e441d1150e60183300a0003c008489478507c4502553020d608240380210c0c02a0604092022808042480890801c2400310007802048402085081222b82832e40500141000508010600040c),
  (0x62b126338588cb15301a0a1808080808080ff, 0x83414080588e0a8e6814181500c0a206050830280880424108508f0a0b6e007b10235d101ae0a0809091370422f40997202b66042086810430200141000508010600040c),
  (0x62b1263385894b13301a0a1808080808080ff, 0x65603001e015540e3c8831e14197060ccd0163c18203406102446a8210085900340610244000f03c240b000c4d1a02f94807d05035d101b2980d54c07c25035c141020854b90268a6072740400141000508010600040c),
  (0x62b1263386298a8e301a0a1808080808080ff, 0x124404),
  (0x62b1263386494a8e301a0a1808080808080ff, 0xcc06030204b301201ad2007290029492101c00202a92380411c08082140e502084910080a807815200c8801c2400c1840c0c04148800620670103f80198050480683028818140410850001e02022408052100306020a400f02980541e1091b280c089891011204029000a0c00505200709000c4001e0081210082142048833a04b6e007a30232f4014dc10b4e0445e8132d40500141000508010600040c),
  (0x62b1263386494b0d301a0a1808080808080ff, 0x45302),
  (0x62b126338688ca8e301a0a1808080808080ff, 0x3f800900d0820e008122200188041449230249181002830014146054030288181420c0a0220109042142ca808db801e8c08cbd00537042d381117a04cb5016086810430200141000508010600040c),
  (0x62b126338688cb0d301a0a1808080808080ff, 0xa44801212400312541802bc090f8a06681800781465a039506000f02a08380204880208308121181500c0a20605083028088042410850cd4104bd005370422f409952044a9012086810430200141000508010600040c),
  (0x62b126338689498e301a0a1808080808080ff, 0x12f401),
  (0x62b1263386894b0b301a0a1808080808080ff, 0x47910440c141ac08001e004641a3c1826e0899506000f01a001895c1410842800405a00188c1814e880a100a40210a040212e9802f44413d0503b3005a09820090a004848808a0801c24003100078020484102444bd0074680be5201aa980f84a064e80b65300020854a9022548094130200141000508010600040c),
  (0x62b12a1b85894b15301a0a1808080808080ff, 0x22c1c2051220121228e0a14701481a0ae8060042448182a11f10159c108bd02640288188180402c01042a1e813170a1a002a480513a0180c081408489030542801a0108508f880806068068140410a02164480b00c052027302a00680421423c282939210cc880808180859020206020a44003103b201202c008428478507e40435c0c141c91a8e089014246029013981768203a0181d00900ec800424880a244808904045036e00537043da8006d408074502407012030200141000508010600040c),
  (0x62b12a1b86894a8e301a0a1808080808080ff, 0x147014900e0900a20620a021225000c4084300080a8100d11d1410f4800380a035240a380a48070081a2240288c08140c4140050520018810860010150201a23a2821e9000701406a48021224808a04044826e0864070120304901810385001c2100e10200141000508010600040c),
  (0x62b12a1b86894b0d301a0a1808080808080ff, 0x29b0305032014448182c002424040340105205e812199108f0a0b46845c1420e3a00900a218482a800a8c08140c4140090a0c2415400d00080d3ce0045e81324288900a2010428085901d900f0940d8d017a10219a0a00ec8006644240288900e06040a042448182c005112404502022404040c1d90040450010b22405800c16010103009090100d0041488006236e004210c09b82169c08874502407012030200141000508010600040c),
  (0x62b12a2b85494b15301a0a1808080808080ff, 0x24302),
  (0x62b12a2b8588cb15301a0a1808080808080ff, 0x16e401),
  (0x62b12a2b85894b13301a0a1808080808080ff, 0x24302),
  (0x62b12a2b86494a8e301a0a1808080808080ff, 0x24302)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24525000 in
private theorem ok42 : ∀ p ∈ b42.map Prod.fst, Impossible p :=
  of_valid b42 (by decide +kernel)

private def b43 : List (Nat × Nat) := [
  (0x62b12a2b8688ca8e301a0a1808080808080ff, 0x100e441070101141a90c10d490039480028300a128050914745050144422222084280bf00440391041c017e0088072208380808a04044806a481562139c141ce820f1481556812273038e8a08ad4241ca402a18880062039092109c067403cc82819c80ccc60653813e007034604fa1041d00a03080d202281014451d14113981c705850114022222150c403908840391041c0800620090995681280a221111102842840391041c0404506a4304352400e520050914745050144422222084280421800283008068050a4410c12085082020a101445b50065e8029b82117a04d95012086810430200141000508010600040c),
  (0x62b12a2b8688cb0d301a0a1808080808080ff, 0xf1140880722489802f4031698199c80c4e606e3a000842866828013224109124045010025040391660c1ab202cb8502ac08bba021109095198145e8062d30312381185808148910430482142080828405119a82097a009bd00537042d381117a04d99016086810430200141000508010600040c),
  (0x62b12a2b8689498e301a0a1808080808080ff, 0x24302),
  (0x62b12a2b86894b0b301a0a1808080808080ff, 0x24302),
  (0x62b1321b8588cb15301a0a1808080808080ff, 0x24302),
  (0x62b1321b85894b13301a0a1808080808080ff, 0xd8810),
  (0x62b1321b8688ca8e301a0a1808080808080ff, 0x24302),
  (0x62b1321b8689498e301a0a1808080808080ff, 0x23ca03d908097280091c081ca04414888f880c785053704320304020855350264e80bd98006c410362042407012030200141000508010600040c),
  (0x62b1321b86894b0b301a0a1808080808080ff, 0x167401)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok43 : ∀ p ∈ b43.map Prod.fst, Impossible p :=
  of_valid b43 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst, b5.map Prod.fst, b6.map Prod.fst, b7.map Prod.fst, b8.map Prod.fst, b9.map Prod.fst, b10.map Prod.fst, b11.map Prod.fst, b12.map Prod.fst, b13.map Prod.fst, b14.map Prod.fst, b15.map Prod.fst, b16.map Prod.fst, b17.map Prod.fst, b18.map Prod.fst, b19.map Prod.fst, b20.map Prod.fst, b21.map Prod.fst, b22.map Prod.fst, b23.map Prod.fst, b24.map Prod.fst, b25.map Prod.fst, b26.map Prod.fst, b27.map Prod.fst, b28.map Prod.fst, b29.map Prod.fst, b30.map Prod.fst, b31.map Prod.fst, b32.map Prod.fst, b33.map Prod.fst, b34.map Prod.fst, b35.map Prod.fst, b36.map Prod.fst, b37.map Prod.fst, b38.map Prod.fst, b39.map Prod.fst, b40.map Prod.fst, b41.map Prod.fst, b42.map Prod.fst, b43.map Prod.fst]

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
  rcases List.mem_cons.mp hl with rfl | hl; exact ok22 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok23 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok24 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok25 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok26 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok27 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok28 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok29 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok30 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok31 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok32 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok33 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok34 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok35 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok36 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok37 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok38 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok39 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok40 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok41 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok42 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok43 p hpl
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
    if !(pA.elem 98) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !(decide (pD.countP isIsoEdgeMask = 1) && decide (countBit pD 0 ≠ 2)) then true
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
    if !(pA.elem 98) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !(decide (pD.countP isIsoEdgeMask = 1) && decide (countBit pD 0 ≠ 2)) then true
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
private theorem checkK_1_0 : checkKMod 1 4 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_1_1 : checkKMod 1 4 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_1_2 : checkKMod 1 4 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checkK_1_3 : checkKMod 1 4 3 = true := by decide +kernel

private theorem checkK_1 : checkK 1 = true := by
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
    · refine all_of_mod _ _ 4 (by omega) fun r hr => ?_
      have hk : checkKMod 1 4 r = true := by
        interval_cases r
        · exact checkK_1_0
        · exact checkK_1_1
        · exact checkK_1_2
        · exact checkK_1_3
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (pA.elem 98) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (hfD : (decide (pD.countP isIsoEdgeMask = 1) && decide (countBit pD 0 ≠ 2)) = true)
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
    (hfilt : ((filterPool poolA A).elem 98) = true)
    (hfiltD : (decide ((filterPool poolD D).countP isIsoEdgeMask = 1) && decide (countBit (filterPool poolD D) 0 ≠ 2)) = true) : False := by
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

private def wlogPerm : Fin 4 → Equiv.Perm (Fin 7)
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2
  | 2 => (Equiv.swap 1 3).trans (Equiv.swap 2 4)
  | 3 => (Equiv.swap 1 4).trans (Equiv.swap 2 3)

private theorem solve_98 (A D Y Z : Finset (Finset (Fin 7)))
    (hA : A ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7)))
    (hD : D ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3)
    (hY : Y ⊆ (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 5 p)
    (hZ : Z ⊆ (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 6 p)
    (hDA : D.card = A.card + 1)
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
    (hA1 : A.card = 1)
    (hD1 : (D.filter (fun t => ({1,2} : Finset (Fin 7)) ⊆ t ∨ ({3,4} : Finset (Fin 7)) ⊆ t)).card = 1)
    (hD0 : (D.filter (fun t => (0 : Fin 7) ∈ t)).card ≠ 2)
    (h1in : ({1, 5, 6} : Finset (Fin 7)) ∈ A) : False := by
  have h98 : ofMask 98 = ({1, 5, 6} : Finset (Fin 7)) := by decide +kernel
  have hfilt : (filterPool poolA A).elem 98 = true := (elem_filterPool_A 98 (by decide)).mpr (h98.symm ▸ h1in)
  have hD_pool : D ⊆ (poolD.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3).filter (fun t => (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) = (poolD.map ofMask).toFinset := by decide +kernel
    rw [← hEq]; intro t ht; exact mem_filter.mpr ⟨hD ht, hsubP t (by simp [ht])⟩
  have hc0 := filterPool_countBit (by decide +kernel) (by decide +kernel) hD_pool 0
  have hfiltD : (decide ((filterPool poolD D).countP isIsoEdgeMask = 1) && decide (countBit (filterPool poolD D) 0 ≠ 2)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [countP_isoEdge D hD_pool]; exact hD1, ?_⟩
    change countBit (filterPool poolD D) (0 : Fin 7).val ≠ 2; rw [hc0]; exact hD0
  exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [hA1]; exact checkK_1) hfilt hfiltD

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex hA1 hD1 hbr
  have hchoice : ∃ j : Fin 4, ({1, 5, 6} : Finset (Fin 7)) ∈ A.image (fun t => t.map (wlogPerm j).toEmbedding) := by
    obtain ⟨t, htA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hA htA)
    have ha0 : a ≠ 0 := fun h => hbr.1 (h ▸ htA)
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
      have : a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := ha
      fin_cases a <;> simp_all
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨0, mem_image.mpr ⟨_, htA, by decide +kernel⟩⟩
    · exact ⟨1, mem_image.mpr ⟨_, htA, by decide +kernel⟩⟩
    · exact ⟨2, mem_image.mpr ⟨_, htA, by decide +kernel⟩⟩
    · exact ⟨3, mem_image.mpr ⟨_, htA, by decide +kernel⟩⟩
  obtain ⟨j, h1in⟩ := hchoice
  let σ := wlogPerm j
  let act : Finset (Fin 7) → Finset (Fin 7) := fun t => t.map σ.toEmbedding
  have hact_inj : Function.Injective act := fun s t h => by
    ext x
    have := Finset.ext_iff.mp h (σ x)
    simpa [act] using this
  have hσ0 : σ 0 = 0 := by fin_cases j <;> decide
  have hσ5 : σ 5 = 5 := by fin_cases j <;> decide
  have hσ6 : σ 6 = 6 := by fin_cases j <;> decide
  have hσU : ({0, 1, 2, 3, 4} : Finset (Fin 7)).map σ.toEmbedding = {0, 1, 2, 3, 4} := by fin_cases j <;> decide +kernel
  have hσP : ({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).image act = {{0, 5}, {0, 6}, {1, 2}, {3, 4}} := by fin_cases j <;> decide +kernel
  have hσIso : ∀ t : Finset (Fin 7),
      (({1,2} : Finset (Fin 7)) ⊆ act t ∨ ({3,4} : Finset (Fin 7)) ⊆ act t) ↔
      (({1,2} : Finset (Fin 7)) ⊆ t ∨ ({3,4} : Finset (Fin 7)) ⊆ t) := by
    have h12 : ∀ i : Fin 4, ({1,2} : Finset (Fin 7)).map (wlogPerm i).symm.toEmbedding = {1,2} ∨
        ({1,2} : Finset (Fin 7)).map (wlogPerm i).symm.toEmbedding = {3,4} := by decide +kernel
    have h34 : ∀ i : Fin 4, ({3,4} : Finset (Fin 7)).map (wlogPerm i).symm.toEmbedding = {1,2} ∨
        ({3,4} : Finset (Fin 7)).map (wlogPerm i).symm.toEmbedding = {3,4} := by decide +kernel
    have h12' : ∀ i : Fin 4, ({1,2} : Finset (Fin 7)).map (wlogPerm i).toEmbedding = {1,2} ∨
        ({1,2} : Finset (Fin 7)).map (wlogPerm i).toEmbedding = {3,4} := by decide +kernel
    have h34' : ∀ i : Fin 4, ({3,4} : Finset (Fin 7)).map (wlogPerm i).toEmbedding = {1,2} ∨
        ({3,4} : Finset (Fin 7)).map (wlogPerm i).toEmbedding = {3,4} := by decide +kernel
    intro t; constructor
    · rintro (h | h)
      · rcases h12 j with he | he
        · left; intro x hx; have hx' : σ x ∈ ({1,2} : Finset (Fin 7)) := by
            have : x ∈ ({1,2} : Finset (Fin 7)).map σ.symm.toEmbedding := he.symm ▸ hx
            obtain ⟨y, hy, hyx⟩ := mem_map.mp this; rwa [← hyx, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
          have := h hx'; simpa [act] using this
        · right; intro x hx; have hx' : σ x ∈ ({1,2} : Finset (Fin 7)) := by
            have : x ∈ ({1,2} : Finset (Fin 7)).map σ.symm.toEmbedding := he.symm ▸ hx
            obtain ⟨y, hy, hyx⟩ := mem_map.mp this; rwa [← hyx, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
          have := h hx'; simpa [act] using this
      · rcases h34 j with he | he
        · left; intro x hx; have hx' : σ x ∈ ({3,4} : Finset (Fin 7)) := by
            have : x ∈ ({3,4} : Finset (Fin 7)).map σ.symm.toEmbedding := he.symm ▸ hx
            obtain ⟨y, hy, hyx⟩ := mem_map.mp this; rwa [← hyx, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
          have := h hx'; simpa [act] using this
        · right; intro x hx; have hx' : σ x ∈ ({3,4} : Finset (Fin 7)) := by
            have : x ∈ ({3,4} : Finset (Fin 7)).map σ.symm.toEmbedding := he.symm ▸ hx
            obtain ⟨y, hy, hyx⟩ := mem_map.mp this; rwa [← hyx, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
          have := h hx'; simpa [act] using this
    · rintro (h | h)
      · rcases h12' j with he | he
        · left; rw [← he]; exact Finset.map_subset_map.mpr h
        · right; rw [← he]; exact Finset.map_subset_map.mpr h
      · rcases h34' j with he | he
        · left; rw [← he]; exact Finset.map_subset_map.mpr h
        · right; rw [← he]; exact Finset.map_subset_map.mpr h
  let A' := A.image act; let D' := D.image act; let Y' := Y.image act; let Z' := Z.image act
  have hT_eq : A' ∪ D' ∪ Y' ∪ Z' = (A ∪ D ∪ Y ∪ Z).image act := by
    simp only [A', D', Y', Z', image_union]
  have hA' : A' ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7)) := by
    intro s hs; obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hA ht)
    refine mem_image.mpr ⟨σ a, ?_, ?_⟩
    · rw [← hσU]; exact mem_map.mpr ⟨a, ha, rfl⟩
    · ext x; simp only [act, mem_map, mem_insert, mem_singleton, Equiv.toEmbedding_apply]; constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨5, Or.inr (Or.inl rfl), hσ5⟩
        · exact ⟨6, Or.inr (Or.inr rfl), hσ6⟩
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hσ5)
        · exact Or.inr (Or.inr hσ6)
  have hD' : D' ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3 := by
    intro s hs; obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    obtain ⟨htsub, ht3⟩ := mem_powersetCard.mp (hD ht)
    refine mem_powersetCard.mpr ⟨?_, by simp [act, ht3]⟩
    rw [← hσU]; exact Finset.map_subset_map.mpr htsub
  have hY' : Y' ⊆ (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 5 p := by
    intro s hs; obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (hY ht)
    obtain ⟨hpsub, hp2⟩ := mem_powersetCard.mp hp
    refine mem_image.mpr ⟨p.map σ.toEmbedding, mem_powersetCard.mpr ⟨by rw [← hσU]; exact Finset.map_subset_map.mpr hpsub, by simp [hp2]⟩, ?_⟩
    dsimp only [act]; rw [Finset.map_insert, Equiv.toEmbedding_apply, hσ5]
  have hZ' : Z' ⊆ (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 6 p := by
    intro s hs; obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (hZ ht)
    obtain ⟨hpsub, hp2⟩ := mem_powersetCard.mp hp
    refine mem_image.mpr ⟨p.map σ.toEmbedding, mem_powersetCard.mpr ⟨by rw [← hσU]; exact Finset.map_subset_map.mpr hpsub, by simp [hp2]⟩, ?_⟩
    dsimp only [act]; rw [Finset.map_insert, Equiv.toEmbedding_apply, hσ6]
  have hA'c : A'.card = A.card := card_image_of_injective _ hact_inj
  have hD'c : D'.card = D.card := card_image_of_injective _ hact_inj
  have hY'c : Y'.card = Y.card := card_image_of_injective _ hact_inj
  have hZ'c : Z'.card = Z.card := card_image_of_injective _ hact_inj
  have hT'c : (A' ∪ D' ∪ Y' ∪ Z').card = 9 := by rw [hT_eq, card_image_of_injective _ hact_inj, hTcard]
  have hdeg' : ∀ a : Fin 7, (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => a ∈ p)).card +
      ((A' ∪ D' ∪ Y' ∪ Z').filter (fun t => a ∈ t)).card = 5 := by
    intro a
    have hP1 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => a ∈ p)).card =
        (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => σ.symm a ∈ p)).card := by
      conv_lhs => rw [← hσP]
      rw [filter_image, card_image_of_injective _ hact_inj]
      congr 1; ext p; simp [act]
    have hT1 : ((A' ∪ D' ∪ Y' ∪ Z').filter (fun t => a ∈ t)).card =
        ((A ∪ D ∪ Y ∪ Z).filter (fun t => σ.symm a ∈ t)).card := by
      rw [hT_eq, filter_image, card_image_of_injective _ hact_inj]
      congr 1; ext t; simp [act]
    rw [hP1, hT1]; exact hdeg (σ.symm a)
  have hsubP' : ∀ t ∈ A' ∪ D' ∪ Y' ∪ Z', (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1 := by
    intro s hs; rw [hT_eq] at hs; obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    have h1 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ act t)).card =
        (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card := by
      conv_lhs => rw [← hσP]
      rw [filter_image, card_image_of_injective _ hact_inj]
      congr 1; ext p; simp [act]
    rw [h1]; exact hsubP t ht
  have hex' : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 5}, {0, 6}, {1, 2}, {3, 4}} ∪ (A' ∪ D' ∪ Y' ∪ Z')), ∃ i, L i = r) := by
    obtain ⟨G, L, hcf, hdisj, hhall, hcov⟩ := hex
    refine ⟨G, fun i => act (L i), hcf, ?_, ?_, ?_⟩
    · intro i j hij; exact Finset.disjoint_left.mpr fun x h1 h2 => by obtain ⟨a, ha, rfl⟩ := mem_map.mp h1; obtain ⟨b, hb, hab⟩ := mem_map.mp h2; exact Finset.disjoint_left.mp (hdisj i j hij) ha (σ.injective hab ▸ hb)
    · intro I hI
      have hbi : I.biUnion (fun i => act (L i)) = (I.biUnion L).map σ.toEmbedding := by
        ext x; simp [act]
      rw [hbi, card_map]; exact hhall I hI
    · intro r hr
      rcases mem_insert.mp hr with rfl | hr1
      · obtain ⟨i, hi⟩ := hcov univ (mem_insert_self _ _)
        exact ⟨i, by dsimp only; rw [hi]; ext x; simp [act]⟩
      · rcases mem_union.mp hr1 with hr2 | hrT
        · rcases mem_union.mp hr2 with hrS | hrP
          · obtain ⟨a, _, rfl⟩ := mem_image.mp hrS
            obtain ⟨i, hi⟩ := hcov {σ.symm a} (mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨σ.symm a, mem_univ _, rfl⟩))))
            exact ⟨i, by dsimp only; rw [hi]; ext x; simp [act]⟩
          · rw [← hσP] at hrP; obtain ⟨p, hp, rfl⟩ := mem_image.mp hrP
            obtain ⟨i, hi⟩ := hcov p (mem_insert_of_mem (mem_union_left _ (mem_union_right _ hp)))
            exact ⟨i, by dsimp only; rw [hi]⟩
        · rw [hT_eq] at hrT; obtain ⟨t, ht, rfl⟩ := mem_image.mp hrT
          obtain ⟨i, hi⟩ := hcov t (mem_insert_of_mem (mem_union_right _ ht))
          exact ⟨i, by dsimp only; rw [hi]⟩
  have hD1' : (D'.filter (fun t => ({1,2} : Finset (Fin 7)) ⊆ t ∨ ({3,4} : Finset (Fin 7)) ⊆ t)).card = 1 := by
    simp only [D', filter_image, card_image_of_injective _ hact_inj]
    have : D.filter (fun t => ({1,2} : Finset (Fin 7)) ⊆ act t ∨ ({3,4} : Finset (Fin 7)) ⊆ act t) =
        D.filter (fun t => ({1,2} : Finset (Fin 7)) ⊆ t ∨ ({3,4} : Finset (Fin 7)) ⊆ t) := by
      ext t; simp [hσIso t]
    rw [this]; exact hD1
  have hD0' : (D'.filter (fun t => (0 : Fin 7) ∈ t)).card ≠ 2 := by
    simp only [D', filter_image, card_image_of_injective _ hact_inj]
    have : D.filter (fun t => (0 : Fin 7) ∈ act t) = D.filter (fun t => (0 : Fin 7) ∈ t) := by
      ext t; simp only [act, mem_filter, mem_map, Equiv.toEmbedding_apply]; constructor
      · rintro ⟨ht, y, hy, hy0⟩; exact ⟨ht, σ.injective (hy0.trans hσ0.symm) ▸ hy⟩
      · rintro ⟨ht, h0⟩; exact ⟨ht, 0, h0, hσ0⟩
    rw [this]; exact hbr.2
  exact solve_98 A' D' Y' Z' hA' hD' hY' hZ' (by omega) (by omega) (by omega) hT'c hdeg' hsubP' hex' (by omega) hD1' hD0' h1in

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 :=
  R38Unit21Proof.solve_all
