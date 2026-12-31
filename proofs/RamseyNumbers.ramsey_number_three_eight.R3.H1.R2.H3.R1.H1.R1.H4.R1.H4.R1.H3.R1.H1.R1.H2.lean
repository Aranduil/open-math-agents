import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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

-- Problem-specific pools and symmetries for P = {{0,1},{0,2},{0,3},{4,5}}
private def pMasks : List Nat := [3, 5, 9, 48]
private def base12 : List Nat := [127, 1, 2, 4, 8, 16, 32, 64] ++ pMasks
private def pool6 : List Nat := [67, 69, 73, 81, 97, 70, 74, 82, 98, 76, 84, 100, 88, 104, 112]
private def poolN : List Nat := [19, 35, 21, 37, 25, 41, 49, 14, 22, 38, 26, 42, 50, 28, 44, 52, 56]

private def symFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 5, 4, 6]
  | 2 => ![0, 1, 3, 2, 4, 5, 6]
  | 3 => ![0, 1, 3, 2, 5, 4, 6]
  | 4 => ![0, 2, 1, 3, 4, 5, 6]
  | 5 => ![0, 2, 1, 3, 5, 4, 6]
  | 6 => ![0, 2, 3, 1, 4, 5, 6]
  | 7 => ![0, 2, 3, 1, 5, 4, 6]
  | 8 => ![0, 3, 1, 2, 4, 5, 6]
  | 9 => ![0, 3, 1, 2, 5, 4, 6]
  | 10 => ![0, 3, 2, 1, 4, 5, 6]
  | 11 => ![0, 3, 2, 1, 5, 4, 6]
  | _ => id

private def symInvFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 5, 4, 6]
  | 2 => ![0, 1, 3, 2, 4, 5, 6]
  | 3 => ![0, 1, 3, 2, 5, 4, 6]
  | 4 => ![0, 2, 1, 3, 4, 5, 6]
  | 5 => ![0, 2, 1, 3, 5, 4, 6]
  | 6 => ![0, 3, 1, 2, 4, 5, 6]
  | 7 => ![0, 3, 1, 2, 5, 4, 6]
  | 8 => ![0, 2, 3, 1, 4, 5, 6]
  | 9 => ![0, 2, 3, 1, 5, 4, 6]
  | 10 => ![0, 3, 2, 1, 4, 5, 6]
  | 11 => ![0, 3, 2, 1, 5, 4, 6]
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

private lemma permMaskFast_eq (k : Nat) (hk : k < 12) (m : Nat) :
    permMaskFast (symFun k) m = permMask (symPerm k) m := by
  have hfn : ∀ a : Fin 7, symFun k a = symPerm k a := by
    have h : ∀ j : Fin 12, ∀ a : Fin 7, symFun j.val a = symPerm j.val a := by decide +kernel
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
  | 2, m => ((m &&& 8) >>> 1) ||| (m &&& 115) ||| ((m &&& 4) <<< 1)
  | 3, m => ((m &&& 40) >>> 1) ||| (m &&& 67) ||| ((m &&& 20) <<< 1)
  | 4, m => ((m &&& 4) >>> 1) ||| (m &&& 121) ||| ((m &&& 2) <<< 1)
  | 5, m => ((m &&& 36) >>> 1) ||| (m &&& 73) ||| ((m &&& 18) <<< 1)
  | 6, m => ((m &&& 8) >>> 2) ||| (m &&& 113) ||| ((m &&& 6) <<< 1)
  | 7, m => ((m &&& 8) >>> 2) ||| ((m &&& 32) >>> 1) ||| (m &&& 65) ||| ((m &&& 22) <<< 1)
  | 8, m => ((m &&& 12) >>> 1) ||| (m &&& 113) ||| ((m &&& 2) <<< 2)
  | 9, m => ((m &&& 44) >>> 1) ||| (m &&& 65) ||| ((m &&& 16) <<< 1) ||| ((m &&& 2) <<< 2)
  | 10, m => ((m &&& 8) >>> 2) ||| (m &&& 117) ||| ((m &&& 2) <<< 2)
  | 11, m => ((m &&& 8) >>> 2) ||| ((m &&& 32) >>> 1) ||| (m &&& 69) ||| ((m &&& 16) <<< 1) ||| ((m &&& 2) <<< 2)
  | _, m => m

private lemma permMaskBit_eq (k : Nat) (hk : k < 12) (m : Nat) (hm : m < 128) :
    permMaskBit k m = permMaskFast (symFun k) m := by
  have h : ∀ j : Fin 12, ∀ x : Fin 128, permMaskBit j.val x.val = permMaskFast (symFun j.val) x.val := by
    decide +kernel
  exact h ⟨k, hk⟩ ⟨m, hm⟩

private def permMasks (k : Nat) (ts : List Nat) : List Nat :=
  sortNat (ts.map (permMaskBit k))

private def base12Val : Nat := 0x6024283808080808080ff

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
  let r := canonLoop ts 11 11 (pack21 (permMasks 11 ts))
  (r.1, base12Val ||| (r.2 <<< 84))

private lemma canonPack_spec (ts : List Nat) :
    ∃ k < 12, (canonPack ts).1 = k ∧ (canonPack ts).2 = pack21 (base12 ++ permMasks k ts) := by
  have hloop : ∀ (n bk bv : Nat), n ≤ 12 → bk < 12 → bv = pack21 (permMasks bk ts) →
      ∃ k < 12, (canonLoop ts n bk bv).1 = k ∧ (canonLoop ts n bk bv).2 = pack21 (permMasks k ts) := by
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
  obtain ⟨k, hk, h1, h2⟩ := hloop 11 11 (pack21 (permMasks 11 ts)) (by omega) (by omega) rfl
  refine ⟨k, hk, h1, ?_⟩
  simp only [canonPack, h2, pack21_base12_append]

-- Certified Unit21 proofs
private def b0 : List (Nat × Nat) := [
  (0x54a52634370d162a6024283808080808080ff, 0xe840),
  (0x54a52a2c370d162a6024283808080808080ff, 0xe840),
  (0x54a52a4c370d16266024283808080808080ff, 0xe840),
  (0x54a52a4c568c962a6024283808080808080ff, 0x30602),
  (0x54a52a4c570c96266024283808080808080ff, 0x30602),
  (0x54a52a4c570d15266024283808080808080ff, 0x30602),
  (0x54a5464c670b15266024283808080808080ff, 0xf840),
  (0x54a54654570b15266024283808080808080ff, 0xf840),
  (0x54a54654968b15266024283808080808080ff, 0xf840),
  (0x58a94a34368b15296024283808080808080ff, 0x300e01580806a2003502004300010480041400106),
  (0x58a94a34370b14a66024283808080808080ff, 0xd910290c000a2802c2217822a49c0de060031144da140d20153c0121080d08b160d000d140650e00a0016110014514a612731052782287c11524e06d03022809114c50d5b011528427001443e1041b0898c8408702ac5b807e1103c8c210f822a4388c042a98ec0001611001450276060d84409d21e220a0a6286e0088280920c0a2002684800a8100460c0430401181018256904ab4030150842f045f00183c0c01e03018c840c441404e90f1d800ad00c06c2203a900602180a43005421001450026840883004428019060048852c01cc64202b40301d480501241808602a1080c830088500202c004d0800a28024420082663208006e0430304181810140700cc2006602004300010480041400106),
  (0x58a94a34370b15256024283808080808080ff, 0x3685034a840781401404904c128025428005809825081188e0084100466d0a056a4138c680130620c0431c0110e00287000614048be41024a8c0844501023120016150502300160dc11222e07721050da2194049011884025420461143f0045a09a6e04497208cb80501bc000c84804611037100034440a844a5420049308a0248025422005260188ae410a91703700420c043040118f02800028a080230203040521804418008150040a801242c641052a08006e0430304181810180700ac1005602004300010480041400106),
  (0x58a94a4c662b15266024283808080808080ff, 0x6a142a140a4b900c586862a3439021801407004a840301c009a11a850a800692e403161a18a8d0e408600483800c1600a0d00a038025420180e004d09d20869002c2801605c30240860c90c268050346101230185180c081c14002c00907002834350a15000d25c8062c343151a1c810c009070028340280e0095080603801342038280060b0080b0020540b84400a0d003058046424005401c1200c0380301c3528134022020118006180b8420120e0050680182c012a11002900e0880601c0280e2b1809a01080061808046001450201182048203a214810c0d6206ac602352816000e2800692e403163818a9c0c090700283400c16022108110452e411004300010480041400106),
  (0x58a94a4c664b14a66024283808080808080ff, 0x16a5029d2092d882874434c6606f108371841800c30c63065900c6c840019060409044b8430521a34022011048800a811061019060048845900c04c241e4417091812641550c61b06300441840882401221004133e2102d90800028a08120820118b52096cc004810c193040d900401b810140700cc2006602004300010480041400106),
  (0x58a94a4c664b15256024283808080808080ff, 0x8120a6c1223314207ca00300f01128542890110e158140a80069204300290c0095080248402054001860095080248404058f9040969414c6a074a880680440220910015000514102410402316a4134a82001b810180700ac1005602004300010480041400106),
  (0x58a94a4c670a93256024283808080808080ff, 0x6c0c2a44126000e280a494c0c0264605302401f280241c290218340220064180204c022a12002a000a281008c0441800186395040131c0088e1100689a409120628302920c1c124084401a229021809070b00c5004542120e14810c200160c032203a285d024403444b130350d81a85c0d87600160d049d80340e01a06084272503a2805834084e4a074500b068023088803454c014a64406220a05aa0635182200524b50443e0a201a22c001c09070a408600454228192532103e81037418182c61cb1050ad20bca82049d8024e821a5101058c3a44120c1c104b1874c8801b8600280f03e0a29b2092f0829780501184401a221a8614b105240844350d0a644000ac900e8a0160d000d114810c36211388828a642058060a101a1488240668209070805649204306804400a0b011845740912b482887c0d031849002cfa0408d43401407802b243029110068ad8821058c3a001a005161664122598300d11140c9289180059c3c441403340b110500282c00d14532203e8103741813a8c08d4609001501008c16861c810c0118840282c046115322004b1872c414a6440522093e81032d41132a81db1041a0110800a808046001860056480282c07e2015861542e06d0084081c200516008a84400a40030c04023000a286c0c2a44126000e280a494c0c0264605302401f280241c29021834022008a84800a80028a04023011060006180442800c830080a81008c10241008130024854c82002b810180700661003302004300010480041400106),
  (0x58a94a8c658a94a66024283808080808080ff, 0x600e0298080ca2006502004300010480041400106),
  (0x61a94a34370b151c6024283808080808080ff, 0x80061010160040a90468202321200a89c0018501242805140030880148040580081c7e02046021810182012a2400308080b001038280926d0a0400a29046827814004060840119721050300e449408606083030206c200360801b0200d018004300010480041400106),
  (0x61a94a4c664b151c6024283808080808080ff, 0x9230101807244a040f840004300010480041400106),
  (0x61a94a4c670a931c6024283808080808080ff, 0x680e72a00d9f0005700c0441800813002070cb8208918101807248a040f840004300010480041400106),
  (0x61a94a4c670b15166024283808080808080ff, 0x9230101807244a040f84068840344081220185100c004300010480041400106),
  (0x61a94a4c670c960e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a94a54368b151c6024283808080808080ff, 0x132500),
  (0x61a94a54370b131c6024283808080808080ff, 0x58a00207004058c7420801860118442f41143d04e328094e4137210567c002be00197040a70180300e448c0860a083050206c200360801b0200d018004300010480041400106),
  (0x61a94a54370d160e6024283808080808080ff, 0xe840),
  (0x61a94a54564b151c6024283808080808080ff, 0x46500030c2408a2204840030c02c0c02248a44a21488223780203c05011048040580102a40030a20484900a240858022112001840030c08141080251970400f8200202c0040e16a4136a1049128101807228c040f840004300010480041400106),
  (0x61a94a54568b151a6024283808080808080ff, 0xa542182212002068040585080e66080a95086088480081a01016142039982020780a09d05730411225020300e4518081f08061014004300010480041400106),
  (0x61a94a54570a931c6024283808080808080ff, 0x284071204440163000b111814922048409828011a4001862a0e060c9420028a011508ce20a08c220780a0081329d0822f41179804acc826cc20acf80037c0032e080de0212450207c08018072246040f840004300010480041400106),
  (0x61a94a54570b131a6024283808080808080ff, 0x1146020300e448c081f08061014004300010480041400106),
  (0x61a94a54570b15166024283808080808080ff, 0x14a8423188a89c4541188400514012a10bd045970400f0300780a0220c0080b14a8423188a89c4541184400514012a10bd0441e028088300102a0040b25c822b52099128101807228c040f840004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x61a94a54570c960e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a94a54570d150e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a94a54964b131c6024283808080808080ff, 0x2c600061800186008d081104804058010260040e1950400601c8a30103e10060a2030502004300010480041400106),
  (0x61a94a54968a931c6024283808080808080ff, 0x134500),
  (0x61a94a54968b131a6024283808080808080ff, 0x6c814c4110a950840f00c0441400813002068ca8200300e451808e2a007110407c2018405060a2030502004300010480041400106),
  (0x61a94a54968b15166024283808080808080ff, 0x132500),
  (0x61a94a54968c960e6024283808080808080ff, 0xcc820),
  (0x61a94a54970b13166024283808080808080ff, 0xe5401b3e0015f000af008538060220c1870400601c8a30103e10060a2030502004300010480041400106),
  (0x61a94a54970d130e6024283808080808080ff, 0x1ce801),
  (0x61a94a8c670b150e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a94a8ca58a931c6024283808080808080ff, 0x41916a8088800618023422b882838140100b0040542880e180488046900234200b18005889364121d4158f0a00550d400a28045422b882c514081c09008058010260040e2ac20a0f840004300010480041400106),
  (0x61a94a8ca68b150e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a94a8ca70b130e6024283808080808080ff, 0x80e0010480041400106),
  (0x61b15294654a531c6024283808080808080ff, 0x58a000c30044420081c08029200185000c208046031050088840204c9d082c48c09e2100f10200338102807018a200c502004300010480041400106),
  (0x61b15294658a919c6024283808080808080ff, 0x405480061201288e01087000ce46011648643a4320061846e08e2b00e15c0780c228f420a750466c20a9d01864c10448c09e2100f1020053810300700ca0806502004300010480041400106),
  (0x61b15294658a93196024283808080808080ff, 0x4d8505400680030c022a200a0b01c0900c01c0091c001860046840601c022a1448d00080a8a003490aa1000c30080a962842314912800d1824451230260914021908180380601c92a813220a0c50500282c0030c568c0682e07723006001c02016282c840030c0402c58a10949048c003850891448c0942248a0034022a1038110180380a01ca4b0118a09000c300282c0028a6750063d0839c4418f220505908a50180a708033210220e0090680282c92c21000c3010c91255020702203007010c84011340028a008d0a00184400a880061040230100b112302a0b2114a03014e10066420441c0120d00505925842001860219224aa0512302070220300700226800514011a102807010c840e050904a129214182450a00340089a0101500247121542644143000e34a881215420091c010150006194b20390b81c25c0e92c05a5500891810219081c0900c01c0300e49540800c303002ce6c00eb60071b80201430f0c10e35046b441336105004300010480041400106),
  (0x61b15294658a94966024283808080808080ff, 0x600e0298080ca2006502004300010480041400106),
  (0x61b15294662b150e6024283808080808080ff, 0x80e0010480041400106),
  (0x61b15294664b148e6024283808080808080ff, 0x80e0010480041400106),
  (0x61b15294670a530e6024283808080808080ff, 0x80e0010480041400106),
  (0x61b15294670a928e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a52634370d161c6024283808080808080ff, 0xd820),
  (0x62a52634570c961c6024283808080808080ff, 0x50602),
  (0x62a52634570d151c6024283808080808080ff, 0xd820),
  (0x62a5322c370c961c6024283808080808080ff, 0x30302),
  (0x62a5322c370d151c6024283808080808080ff, 0xd820),
  (0x62a5324c568c951c6024283808080808080ff, 0x30602),
  (0x62a5324c570d131a6024283808080808080ff, 0x30602),
  (0x62a5324c570d190e6024283808080808080ff, 0x30602),
  (0x62a54634570b151c6024283808080808080ff, 0x28407180244400a20202c00815142038c012220051010160020718a84028b013c0c00604182008c081443c0600606103030206c200360801b0200d018004300010480041400106),
  (0x62a5464c668b151c6024283808080808080ff, 0x33420a00514cc0427e0207311000d6080030c08120800619f8081cd082801450409041008cf9080fc06076420a6160206c200360801b0100d018004300010480041400106),
  (0x62a5464c670b131c6024283808080808080ff, 0x2c500103864c50fc04156421a6160834441019c232510017a0949886dc0c0ef01079280418381244073d01040061810241000c3120058400a20202c1023080409801038f8082ec8416e060770883e948064a20325008307024880e70240800a2820482080467c0604c2c051200c06c200360801b0200d018004300010480041400106),
  (0x62a5464c670d160e6024283808080808080ff, 0xe840),
  (0x62a54664368b151c6024283808080808080ff, 0x25d081808249302818580860e04a101c0202c008152381931211412064440308a0244400a20028a10028840130040580081c340601a0208d010206c200360801b0100d018004300010480041400106),
  (0x62a54664370d160e6024283808080808080ff, 0xe840),
  (0x62a54664564b151c6024283808080808080ff, 0x71600),
  (0x62a54664568b151a6024283808080808080ff, 0x8848044140802601f020088481004c400310040a8010349300a00f4080c0387c6000028a7e400781300c0184c5c80fe020793043c3900d1882e3e0025f001ab004c1c0203e10060c1030602004300010480041400106),
  (0x62a54664570a931c6024283808080808080ff, 0x71600),
  (0x62a54664570b131a6024283808080808080ff, 0xa101c6009100145011884088500202c2840718024408850890a2448430a04440030c07c04001450118840204c0081a70e4070720bc9900d1882e3e0025f001ab004c4c1003e10060c1030602004300010480041400106),
  (0x62a54664570b15166024283808080808080ff, 0x142039c0902d1882e3e0025f0012f010d580262a101a26000f8102898103e10060c1030602004300010480041400106),
  (0x62a54664570c960e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a54664570d150e6024283808080808080ff, 0x1af000),
  (0x62a92634370c961c6024283808080808080ff, 0x50502),
  (0x62a92634370d151c6024283808080808080ff, 0xd820),
  (0x62a92634370d161a6024283808080808080ff, 0xe840)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x62a92a2c370c961c6024283808080808080ff, 0x30302),
  (0x62a92a2c370d151c6024283808080808080ff, 0xd820),
  (0x62a92a2c370d161a6024283808080808080ff, 0xe840),
  (0x62a92a4c368c961c6024283808080808080ff, 0x30502),
  (0x62a92a4c370d131c6024283808080808080ff, 0xd820),
  (0x62a92a4c370d16166024283808080808080ff, 0xe840),
  (0x62a92a4c568c951c6024283808080808080ff, 0x30602),
  (0x62a92a4c568c961a6024283808080808080ff, 0x30602),
  (0x62a92a4c570c931c6024283808080808080ff, 0x30602),
  (0x62a92a4c570c96166024283808080808080ff, 0x30602),
  (0x62a92a4c570d131a6024283808080808080ff, 0x30602),
  (0x62a92a4c570d15166024283808080808080ff, 0x30602),
  (0x62a92a4c570d190e6024283808080808080ff, 0x30602),
  (0x62a94634370b151c6024283808080808080ff, 0x5080e300888a0244400a20202c0081508014401038fc040bc0c00602182008c080c23c0a00606083030206c200360801b0200d018004300010480041400106),
  (0x62a94634570b151a6024283808080808080ff, 0x24e20a0c03800a9101192000c3003d020642402d40b1f000010340202c284071e0600d028068104340808606103030205c2002e080170200b014004300010480041400106),
  (0x62a9464c664b151c6024283808080808080ff, 0x2c50400a20030c08120808ca00061860114102308c0844400a20028a08120820118088240202c00815008c90006183021101016002070f52015a904b85800c2c040f840004300010480041400106),
  (0x62a9464c668b151a6024283808080808080ff, 0x2a48800a80028a0402300061808a4207c08040e08070289101c6014108120be210208828e4c10a748266620b8f8008fc00674020c2a040f840004300010480041400106),
  (0x62a9464c670a931c6024283808080808080ff, 0x68d10a44071c2440c02220442801015080145001c2a049100ac88110a00883036a08b2e086481840601c07c102cc825c2410604222005100145020119c9821010260040e12e018c0282081c4000c32d0a049700cf4041da14081a039607039228201807248a040051408046001860201182048270b001858081f0811200c004300010480041400106),
  (0x62a9464c670b131a6024283808080808080ff, 0x18f800),
  (0x62a9464c670b15166024283808080808080ff, 0x195209601110220c0080b12214430211000c3180444025440441800815002059cd801e4c10e3e00000a28e0602689803448201f0809100c004300010480041400106),
  (0x62a9464c670c960e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a9464c670d150e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94654368b151c6024283808080808080ff, 0x132104),
  (0x62a94654370b131c6024283808080808080ff, 0xa212d011a148015305048a70180462100588942038c02286011102310800c30040585080e010160040980103847d00a1e8254e4138f80057c0063a10060a083050206c200360801b0200d018004300010480041400106),
  (0x62a94654370d160e6024283808080808080ff, 0xe840),
  (0x62a94654564b151c6024283808080808080ff, 0x2005108025000619221420680e02c070150a14882204412010160040a8400a21004a2448612b4100581874c10c8811011088a10340202c0040e2e0a06307025080e345800a2c040f8409100a340a01a0410d0202004300010480041400106),
  (0x62a94654568b151a6024283808080808080ff, 0x8006210028800c30400a21004a73600644088020540081a7260871f0000f8409100a340a01a0410d0202004300010480041400106),
  (0x62a94654570a931c6024283808080808080ff, 0x80145780838918203c0500c039123024890c140888801440030c1004a726084110a0040540824c181489021305022220051000c30401289121849d04ba6084110a0a1034010260040e2e0a06307025080e345800a2c040f8409200a340a01a0410d0202004300010480041400106),
  (0x62a94654570b131a6024283808080808080ff, 0x18f800),
  (0x62a94654570b15166024283808080808080ff, 0x17408342d068014502093170183e0d02606031224180030c1004a2548652b4132f800912812bc04060e04a101c6898003e040a26040f8409100a340a01a0410d0202004300010480041400106),
  (0x62a94654570c960e6024283808080808080ff, 0x1af000),
  (0x62a94654570d150e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94654964b131c6024283808080808080ff, 0xc02220081c0081314e0192600c06c0a43a10c1f020a700c01026344822b0a052600c06c0a43a10c1f02005e100030c23e8054e4120030c02c0c52240a910858f80057c002bc02315080d160028b0103e10060a2030502004300010480041400106),
  (0x62a94654968a931c6024283808080808080ff, 0xcaa420454293006344820a084408848508160d1140a2c200061860111284070080a8ab00c644110d114180444a101c04424008130020718a8409a2804d0411a2c005160207c2049005060a2030502004300010480041400106),
  (0x62a94654968b131a6024283808080808080ff, 0x71500),
  (0x62a94654968b15166024283808080808080ff, 0x31a412c02220300e448508a0844088480202c14108802059cd801c7c0062608264a013210407c2048805060a2030502004300010480041400106),
  (0x62a94654968c960e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94654970b13166024283808080808080ff, 0x18f800),
  (0x62a94654970d130e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94664364b151c6024283808080808080ff, 0x1814840030c012a8022090080b0020546014110028820304400a21004c63a10180444040580081c560411c2c00e12080028a340c081f080a1018004300010480041400106),
  (0x62a94664368b151a6024283808080808080ff, 0x5600c02290800c311250218381081a0807028a101c88061300a0820305f1081044147260855a4138f80097c006b4020a2a040f840004300010480041400106),
  (0x62a94664370a931c6024283808080808080ff, 0x12e840a0491450450c2c20307100030c300888a0244045500442801015180504400a2080c110028840130c0222010260040e1c2c00e12080028a340c081f080a1018004300010480041400106),
  (0x62a94664370b131a6024283808080808080ff, 0x18f800),
  (0x62a94664370b15166024283808080808080ff, 0x3e2402d12208806104060be2103c982117a08e3e0025f0012f0106898003e040a26040f840004300010480041400106),
  (0x62a94664370c960e6024283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x62a94664370d150e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94664564b151a6024283808080808080ff, 0x14b104930222800e01d090a109480062000c339b003c982105c8102d40b1f000010340202c284071e0c00d02806810434080860c103060205c2002e080170080b014004300010480041400106),
  (0x62a94664570a931a6024283808080808080ff, 0x92a0af2608408a84015220028a41e4164e20b2f80006e0103540b4e0080103401026284071e0c00d02806810434080860c103060206c200360801b0200d014004300010480041400106),
  (0x62a94664570c950e6024283808080808080ff, 0xe840),
  (0x62a94664964a931c6024283808080808080ff, 0x71600),
  (0x62a94664964b131a6024283808080808080ff, 0x18f800),
  (0x62a94664964b15166024283808080808080ff, 0x400a2800621002881108802054008167360071f00189820783000c106040130104907814003e10060c2030602004300010480041400106),
  (0x62a94664968a931a6024283808080808080ff, 0x3e2102ab20983c82c9c4171f0012f800d58044bc01315080f06001820c08026020920f028028a8103e10060c2030602004300010480041400106),
  (0x62a94664968c950e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94664970a93166024283808080808080ff, 0x55904fe0207930430790593882e3e0025f0012f004783000c106040130104907814003e10060c2030602004300010480041400106),
  (0x62a94664970c930e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a34370b149c6024283808080808080ff, 0xf410),
  (0x62a94a34570a949c6024283808080808080ff, 0xe28612004c0601a0185106041902b438938114548a20685409223600e53201298028016220680e02d0601d2800a430054210220c004884010380081c0058880748512943a600a02c8606041803a4204c240300d014860016220081c02416000c310f841b608284dc0e990080d01c0542102416000c30016220680e02a108110a0088300320a009108080a94c840181840c0c080ca2006502004300010480041400106),
  (0x62a94a34570b149a6024283808080808080ff, 0x8b0a22408a00c6880c8480601c01892002a440d01c0752002d050148600a84204418009108020680d01c054210340701508408850044180190600488404058c7c00c3e1079b00149820181840c0c080cc2006602004300010480041400106),
  (0x62a94a34570b15196024283808080808080ff, 0x517027810403584120450012380030c01192000c3003d020642402d4400226800514012a101807008c840883000a183c082008c840601c012a1005089c0050e000c0202c52a1006061030302004300010480041400106),
  (0x62a94a4c662b151c6024283808080808080ff, 0x1606011044040580102a01606011044040580081c0bd8046e8237a10117a08ad4826e420aad600004300010480041400106),
  (0x62a94a4c664b149c6024283808080808080ff, 0x2c5004058012281810d220098714309128148850a280383070203a1800145005844062480122101016002070b5209ec400760203b000948840a44105220100cc2006602004300010480041400106),
  (0x62a94a4c668a949c6024283808080808080ff, 0xae082c0070a280383070268044340090409041008c680504401300c289261400442400910802070220c22005200186040904220c2080467600201109001038930284985000c828024420202a5d0417b1001d8080e44104994000ca2006502004300010480041400106),
  (0x62a94a4c668b149a6024283808080808080ff, 0x70c118040d0080b00d01c13f0083a9004f822005148f802c3e016b220bd8004de800e3e007e2203f108187c20dc44179b001d8800ec0407220800cc2006602004300010480041400106),
  (0x62a94a4c668b15196024283808080808080ff, 0x11e44168050001860409051e44168050001450409041008c912280081500284401430b9082f62003b0101c8820004300010480041400106),
  (0x62a94a4c670a531c6024283808080808080ff, 0xc4300081c200a880ce080641cc7420ba6085d28422f411e5c007403000ce04204822005200145008885120446805032e083a5001d2080e900200186248a051200c004300010480041400106),
  (0x62a94a4c670a929c6024283808080808080ff, 0x58c000c30022420081c5b404402c458a8430028a2a91098344a204826804434003000c3008c4202c0e0b910e990094082497420cb91045e8820030c01121010150da8237610117a08acc826e820b4c840004300010480041400106),
  (0x62a94a4c670b119c6024283808080808080ff, 0x4d114281140d00a0046210058a000618021420202c01192200188400a40028a008508080b001038fc040801860409052e84174c108f50446ac22367001838108bc0d5b4000030cb54807422028520800514102410402316a4137210506c200360801b0200d018004300010480041400106),
  (0x62a94a4c670b129a6024283808080808080ff, 0x281304088300081a45007224311515051b38024407060e05d0880076200199015a82261502680440014502011820482db040e3e0076c403f1101f8840e3a1056c41371105e6c005260800cc1006602004300010480041400106),
  (0x62a94a4c670b13196024283808080808080ff, 0x50c0028442048280062340281a0051120440102663a103a5001d20800028a28580ba40091200c004300010480041400106),
  (0x62a94a4c670b14966024283808080808080ff, 0x36840051480062636100409200d01c075200290c015084088300122150230200188204900680e02a10a8108806418012210040b0080b1cd800e8c00706081a2100d1020488061440300cc2006602004300010480041400106),
  (0x62a94a4c670b15156024283808080808080ff, 0x5143488064488509a01108128840054040230028700122834a188350c00348462d0206424037080118450a8c006b01204a2000619f808131a81985c09a01101008c0030c1b90441528402542121612002a02011801438009141a50c4e2e000d430023210d58444ae0630702e8440037008006180d60206c210180725d082e9821b548052a01142c04d008400d21001860201180051408046081208110608c8c002321018072151814a804183817422028110805e089742080145142c04d120800d210220c000c3020482680443400a1a0018012280202c2d4826e420b4a840004300010480041400106),
  (0x62a94a4c670c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a4c670d148e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a54368b149c6024283808080808080ff, 0x16280081c010160048a18e84152b048c04514a83292703e441072201264a013210403e0803e8001ec000f208182820c14081b0800d82006c040340600cc2006602004300010480041400106),
  (0x62a94a54370b129c6024283808080808080ff, 0x4811644050800619408443080e32e086246040b8220112101016002c6004058011240040e31f0038e84103d0403f0001ec000f410182820c14081b0800d82006c080340600cc1006602004300010480041400106),
  (0x62a94a54562b151c6024283808080808080ff, 0x1606011044040580102a01606011044040580081c2758013a41122014004300010480041400106),
  (0x62a94a54564b149c6024283808080808080ff, 0xb14010160048a0e98209200e00588a206909160803d20000c300b0319424970818000c30c0068016220680e0225080e860005140161101892004884040580081c0dd8046e82348840a44105220100cc2006602004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62a94a54568a949c6024283808080808080ff, 0x1001c20112c000c308014802c2200b1800186020504016308d181869c0c080a808a42045117222013241a016221838200b088608395890291061090340c0a49408c00202a43a506d820b40982e400672220391008325235080e2042c1201449824848b0402e90017440006180161126c820130600405401221000c302050420094044240040e39104126500930824900500ca2006502004300010480041400106),
  (0x62a94a54568b149a6024283808080808080ff, 0x103962088485a3048d9c0060e0561880e442003a90111140210b0a04605021100488401034810e810068900150610249b0282408a1c205120054a046040070880344800a80081a01906011050024420202c000c3040128200940814163e0061f083cd800e44101840500cc2006602004300010480041400106),
  (0x62a94a54568b15196024283808080808080ff, 0x19c20988b81a748080c03803d0206d1001780a440886003400e210081501148408a220018632e084e6a03bc00948114670826c6a0051702644121854098005801134912a001016003885220445001e1854098005891602876208220a000c309d208912820050c39104122014004300010480041400106),
  (0x62a94a54570a531c6024283808080808080ff, 0x16280030c01110802070090589b0a0384281229042d41592282019c131d083c284000186040a08801480051402221008132d420bea0047d800fc8406ec203f2081b9082f2e001d7000cb820004300010480041400106),
  (0x62a94a54570a929c6024283808080808080ff, 0x18a8437081202d840168a002a221838118407002e4801622e0414491410118846d41169904d02488118840051487421f26082990414082404428000c300448404054c5421b8409008a840b4503029202d84005444307023080e50248a48a08017240028a50209011844088500018601015002c6001622011240040e2d90014c840b60020018622460524014004300010480041400106),
  (0x62a94a54570b119c6024283808080808080ff, 0x2d42080030cb40427e0206d11000d6100030c040a0bf01036a10400186040a08401297210506c200360801b0200d018004300010480041400106),
  (0x62a94a54570b129a6024283808080808080ff, 0x14a843d680852610281088062180441800890802068120c20310c040a0ad2100120c200186040a08401280ec4048114008908080b18f801c7420f36002d300149820b48021840500cc1006602004300010480041400106),
  (0x62a94a54570b13196024283808080808080ff, 0x16c413205440a2610300e0110600143000a117c420597043c282048114008d1000618102828006263a023580318e018b400a40070920450023440018640031020504800a8b508280145122c040204cf50026f8007e4203f2081b9082f3a0035d0018e840004300010480041400106),
  (0x62a94a54570b14966024283808080808080ff, 0xa430031240220c00488404058688110340701d4800a430033200220c00061890222008165a44175a009bd001f8880fc4206e220bcd800d6c007060800cc2006602004300010480041400106),
  (0x62a94a54570b15156024283808080808080ff, 0x91208),
  (0x62a94a54570c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a54570d148e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a54962b131c6024283808080808080ff, 0x40e011044a780847d00e3a10597042a720947904a7580060a2030502004300010480041400106),
  (0x62a94a54964b129c6024283808080808080ff, 0x3000b2400a8e102803914000c3005444064500202c0058c0080b001038c7c008199031d082976004b9045221029104148804182880c14080cc1006602004300010480041400106),
  (0x62a94a54968a531c6024283808080808080ff, 0x1ca800),
  (0x62a94a54968a929c6024283808080808080ff, 0x340d01a03802a2204c18024160150840030c0202a0058c002c4408848011240040e391041345009a08249005060a2030502004300010480041400106),
  (0x62a94a54968b119c6024283808080808080ff, 0x6102ca0422480150048a8046429200e028c88114440162800b111840b281089200540451100588808c852401c0030c000c300428404058010a101016002071c8820992804c841060a203050206c200360801b0100d018004300010480041400106),
  (0x62a94a54968b129a6024283808080808080ff, 0x200188800a8010a600a888006180c818a04a11444881a0380a842a042201886200188800a80680e03b100180700a228054210220a0080b18f8010081a6d40440cc80b5411f8880fc42071d083cd800e44101c5400e220861014182880c14080cc1006602004300010480041400106),
  (0x62a94a54968b13196024283808080808080ff, 0x1ca800),
  (0x62a94a54968b14966024283808080808080ff, 0xc9820),
  (0x62a94a54968b15156024283808080808080ff, 0x1729000018658a0134851394289409440270c01a4300924804c11010161001518d20906f000370801ac11000c40141a05f0466430005c300102a40070805a4802834851618300e04c86a0dc200300e6d0a071a4120d2180030c740a0d22c04c8824045211800d244181628041004a204a2264281220445680ce30926d420a0d21804924026088080b0800a8e44400802502090532140910222b4067184936a1050690c02492013044088480202c0220a264281220445680ce30926d420a0d218049240260881109004058009110048a391041325009908248805060a2030502004300010480041400106),
  (0x62a94a54968c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a549709929c6024283808080808080ff, 0x21d28209828489140221400448401038f600202310860829c48040310600890808098f90216cc10bf40059f003f8081c7420f36001db000cd820182880c14080c61006302004300010480041400106),
  (0x62a94a54970b12966024283808080808080ff, 0x18f801),
  (0x62a94a54970b13156024283808080808080ff, 0x300e011908046840122820052400708040983d411de008af1047e03021048248b010119081d0894084400914008133850083041408241080251b3043be001c7c00fe020597043ce800d740063a10060a2030502004300010480041400106),
  (0x62a94a54970d128e6024283808080808080ff, 0x1f9001),
  (0x62a94a64362b151c6024283808080808080ff, 0xb030088220202c0081500b030088220202c0040e2b0208a1018004300010480041400106),
  (0x62a94a64364b149c6024283808080808080ff, 0x158104),
  (0x62a94a64368a949c6024283808080808080ff, 0x11605028092010150048a06541928258720120a01451614001221088b0a48039120d082068440d21a0505100c22805153043681180802a220052009108080a8888a0001860802604013010182044240040e391041165008b0822840600ca2006502004300010480041400106),
  (0x62a94a64368b149a6024283808080808080ff, 0xa9844051220184500a2080c140031004884010347080600e45060e114084488061000c3040d10206828006200145020304e102828a90081a08a2a08515021838450230281109100c200186040608401300ea4056904c4940b5a0100641804414009108080b1f9001c7c00fc42061f083cd800d6c007220800cc2006602004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x62a94a64368b15196024283808080808080ff, 0x2249800a03ca04601404901807001134400540018600bc0403d100300e00f40a9520a2f4115600c0802600bc040601c01e815023029520b2e8409b2205a8416b420b124c0103410c590c022692605018381490072248840601c0232140031224a802068840054080261e21416a105ad082c4950040d04400a428092000c3040d100061801e880802639110020098080c1011920080b00061804414449412248a050124012a800950800618046429300a49814224a080061800e210220a0080b00205400a110050c15a411c8820004300010480041400106),
  (0x62a94a64370a531c6024283808080808080ff, 0x2c5000618022210040e040d200061840151140490190840885059124940490120b00c84204428008d2002071ca901e94807c8406ac20b14504c7420f0a103a42080030c1004c040608801480051402221008133f4003f2081e5c003ae00197040a1018004300010480041400106),
  (0x62a94a64370a929c6024283808080808080ff, 0x58c000c30022420081c20a288110a0828a2044280058c002c440061859144940490020706d411f9040a8422000a28200981004c04060800618022420202a0bd04699080a1018004300010480041400106),
  (0x62a94a64370b119c6024283808080808080ff, 0x112104),
  (0x62a94a64370b129a6024283808080808080ff, 0x192862515043080e0406099304712302d68082b0061c2028e10300310c0220c00448401034800620040d100150c0328880a23408a15c411408440018652601000a2810182a0460502111a0505f1005b8882899a0040d05000c400186040608401300ec4001121010163f2003f2081c7c00fc42071d083cd800d6c005260800cc1006602004300010480041400106),
  (0x62a94a64370b13196024283808080808080ff, 0x9300c440308a0248046420300e0044d002860800a80028a08026244039100c204c11081a0a0018910144280920119080c0380051448191001450a0249100c2d70042b4821580300d418d700444843281049100c22809202608840130c0328880a23c4822d408804642930227a80115a410ac01806a0c02608860e05ae0088908614540a2018450124011a10802600c03804642509147c42054e41220682800620044d000a28023421004c01807008c84a1218280920c1c081288408c4204c112b0061400700945017228f0a082588a2a12282809114028a20184200980300e01190be2102a7209d70042b4821580300d41804a280260880284401430001860802602030420682800620044d000a280234200186040608401300601c02321284860a02483070204a2102310813044ac0185001c0220c00286008850f9002f0a01004099fa001f9040f3a0035d0018e840004300010480041400106),
  (0x62a94a64370b14966024283808080808080ff, 0xc6c202b0060a26040030c080c10802601a0380ea400521802a1081106002442a046040031000618101821004c034070150854084460814019060048840102c0202c7e4007e2103cd800d6c007060800cc2006602004300010480041400106),
  (0x62a94a64370b15156024283808080808080ff, 0x10015102ac30300e01780840d040a03400d21000c33e41025a114a540242a300a622ad10a0f40440294c00c0380d43068850140289001500030c28092448452c422a30702a848202308a5c823a5209f44405b8042151814a0149300c448452201846113412064204a2040d100030c06b0103610a94029101440232149007244039121148806114049040d05408a005291032121001500061800186081a0a81109408240462152805060e052401c8908a440308a0248025420300e01190a001880a522064242002a000c300030c103415022128104808c42a500a49814060e052401c8908a440308a0248025420300e011908040a8005148806114049040d05000c4008961282c215486a5a0804f0100690b8101808c420028a009508d49222e4910030c44940a94120812828104a440309a20505110c0028a3000b0080b0b5209489845e8207d4100ad600a54402b48200c0380d6029200e01780840d0400514880a244030940070c002c4094114049200188020540089600950802258040580102a0b40778510750882681415b8012b4209124829300a0378000bc04206820028a244c0902504ac018a5440032908d482b2e84034a188350c008c8480ac2600160044b0040a8014380030c011908080b1125040028a0178080c038400a40102a00690a950080030c1004c7a022014a600601c06a1834428281141000c428092140488e20686111c06a1828582122604d10242888634428281140500a210341100290a02480030c8908a58845460e05e8880854605424128110808c2297208e94826dc0214a030a500a49806224229100c20028a035808150880051410348081a0800c31408a0a0412498120d28620d43000d211b904408c840601c254501282c00c0380d6020501a10029000618200980202c0048880245020098080c1011940080b0020540030c004888110614a840004300010480041400106),
  (0x62a94a64370c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a64370d148e6024283808080808080ff, 0x1ed000),
  (0x62a94a64562b151a6024283808080808080ff, 0x10340441150e01060c1030602004300010480041400106),
  (0x62a94a64564a949c6024283808080808080ff, 0xb1208),
  (0x62a94a64564b149a6024283808080808080ff, 0x36600),
  (0x62a94a64564b15196024283808080808080ff, 0x244039001c20814105130a04b80102821004c3d48044ec2215703481140c086008c840601c012a118d4464c0892601401e810044d004a840601c02321145c098005801c420028a0050c0168840601c02328011908040a80030c04aa13220a000a2801c420202c2c58016241148840a441052201060c1030602004300010480041400106),
  (0x62a94a64568a949a6024283808080808080ff, 0x88480441401f402ca20bcd800b6c005b40128b009c8820183040c18080ca2006502004300010480041400106),
  (0x62a94a64570a531a6024283808080808080ff, 0x1cb800),
  (0x62a94a64570a919c6024283808080808080ff, 0xb1208),
  (0x62a94a64570a929a6024283808080808080ff, 0x14d800),
  (0x62a94a64570a93196024283808080808080ff, 0xd03023001e51541305091d21041810c74a40000a2946905b3082f3a001400700204c04a21023108110600143004c115ba002dc0094c84058b002c482060c1030602004300010480041400106),
  (0x62a94a64570a94966024283808080808080ff, 0x80a80a842b6c005b401299081c1820183040c18080ca2006502004300010480041400106),
  (0x62a94a64570b119a6024283808080808080ff, 0xa9800145004284010349480e02308a81088e10281a228019c0860430902220122a01190a480380152287228eb4040110a0800a8800620802602050553105481140040d000618021420202c63e0061f083cd800d6c0052608060c1030602004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x62a94a64570b15136024283808080808080ff, 0x119140067108546002d44000a280143480062000c3016a040b8420642402308a940292401c05a1800950a44039001c2ecc00fc2207a3100302181a3200d092200384a00384811410461200188c90b180062100293f01020030ca5c802b00628320801942c8c24000c32041292201c4805164610803285d1880485212802c068490684b148461242909400703424848114440d10a26080b14405a8801807016a040c848a500a144c10a2605001c2481140d0920d68220b43000ca1000c32001886e4111a12440070940070c84b102321100292001880030c4ab01ab0061c003994843e8c010d092008c84d12086881462520e5d080ac0187000e2800e329087d18029100e01807004a85d9801484612800e24c1812401c05a1840031004a852201c800e101807008c84025422005240031000619d9801f8440f4620060430304900028a08026002869000c47004a02d0c0178040030c05a8102e10958030513027000e00950922605000c4289827660061f082f4209a540202f10016a8030218012a800145003284c122848981144c0920450046420300e009508080b0304901004c0c0863a300541902289811800f3190860a03400916000c3008c840601c012a8009508040a800514489812800e002248011221004c040a0804aa0020540028a00448811061cb801e4c10d2a10060c1030602004300010480041400106),
  (0x62a94a64570c550e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a64570c948e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a64962a931c6024283808080808080ff, 0x10380441159a0129d2034e84165c10d984169c20ab16005890428406060c2030602004300010480041400106),
  (0x62a94a64962b131a6024283808080808080ff, 0x18f801),
  (0x62a94a64962b15166024283808080808080ff, 0x205808822b1c0252e4061f08363105a5882f0608060c2030602004300010480041400106),
  (0x62a94a64964a531c6024283808080808080ff, 0x1ca800),
  (0x62a94a64964a929c6024283808080808080ff, 0x22a8001450146440c85001511000c30044840405464912832141a144612723282914d9101a2448045500028a300c88c2038f3201589102448880061804054011240040e06ec023741158b002c48229108148820a440228406060c2030602004300010480041400106),
  (0x62a94a64964b119c6024283808080808080ff, 0x14a104),
  (0x62a94a64964b129a6024283808080808080ff, 0x36600),
  (0x62a94a64964b13196024283808080808080ff, 0x1ca800),
  (0x62a94a64964b14966024283808080808080ff, 0x36410),
  (0x62a94a64964b15156024283808080808080ff, 0x2b442a5105720852708a855c0c6ca21125020028a44860b205860464220052400310150a00a8300018625680a24309121820ab81818072940292401c890c15222000c03800514a40427c8207e0503b42811ba08ac4a011a49209342a500a000c30034840f4288104a204a0980058400a40028a40031329182c88280202c4d90424c029a424918a18528051625018c249c442401016002870089429200e4483080c03895a020028a3000b0034840030cf8440b220a008c918c8430232102a140150600030c4ad014486100c039121821ba08d28053e0503b428158940065c0f19086046420542802a0c00061895a02890c2018072243043741116a0cd28053e0503b4281589400b5827184920a03400d2100950800a28400a40202c0050e224a040030c890c14980500c03815703608940095080c038046420232463a1001f81102094589400170600061805e08a404252220040131b5201a04c10120e00061801a420232408026062861902c3c7420010160c0079f028166c10ed0a050250480ac202324000c3040131d0183c81a1e3a101826046003c609811800f18005804058a444000145080149b52015001c0048a00244420098082412c58016241148840a441052201060c2030602004300010480041400106),
  (0x62a94a64964c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a64968a531a6024283808080808080ff, 0x1ca800),
  (0x62a94a64968a919c6024283808080808080ff, 0x58a248038e10240018600a48811090e100c0322800588804284040540d321b22090130600483489521800c32ad20002142920260c50c248038088480081c53a10791041165008b0822c580162410a1018183080c18080ca0806502004300010480041400106),
  (0x62a94a64968a929a6024283808080808080ff, 0xaec00db4012ab20155104a2c0272208060c2030602004300010480041400106),
  (0x62a94a64968a93196024283808080808080ff, 0x1ca800),
  (0x62a94a64968a94966024283808080808080ff, 0xc9820),
  (0x62a94a64968b119a6024283808080808080ff, 0x15803090e42800620c1a002fc0294e020be0885d4456a82200514f8880d8c416a72014b805a5882fa40137a0038f801f8840c3e1079b001ad800a988272208060c2030602004300010480041400106),
  (0x62a94a64968b15136024283808080808080ff, 0x202b0819c8002054f00c2d886146ca21f088148f0190461000a280ce4000a1a104610605100c830200520044920018880ac204521032142d600a0030ca9c8052e0169620a3e4115600c00f0c08014801124800620321415811017c11208c252e0169620b5b801f80c0dc8606c620a36c110018654e40060511c88800824103380800a282e4190300e5c86069700b4b105adc00d8c417e1103d188156304000c32a7201c88801820c0412084013091a23a140a1450c3900900051448311720030b704213623f600454e400a7045364109200e0c106007844025429100e6b082411090040580018600448811051cb801a988272208060c2030602004300010480041400106),
  (0x62a94a64968c550e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a64968c948e6024283808080808080ff, 0xcc820),
  (0x62a94a649709919c6024283808080808080ff, 0x6101ca148100a4881a03808c42e240250a4080c490021420202638403000a2912502489110221435801808c22c24060294c224a04005140441849007284248029220312400850808098010387c810b66085fa003ce801fc040d3a1079b000ed80066c102c580162410a1018183080c18080c60806302004300010480041400106),
  (0x62a94a649709929a6024283808080808080ff, 0x1cd800),
  (0x62a94a64970a53166024283808080808080ff, 0x1c3800),
  (0x62a94a64970a92966024283808080808080ff, 0x4c90020580030c0202a0089080760408830be0089f10468f2030f901fc040c3e1047c82345905b2882f36002db0016d004a642070608060c2030602004300010480041400106),
  (0x62a94a64970a93156024283808080808080ff, 0x3d411409410802600c03803b0204418004889f204314504082c2001453e010b141846cc10bec007970034e901fc040b2e0868d20b66105e74005ba002dc0094c84058b002c482060c2030602004300010480041400106),
  (0x62a94a64970b11966024283808080808080ff, 0x502210118440c8481814401192008c84400a40081640031020905000c400816000c301909030418082410802601106000514010a1004ca00061802142008160101623d083bd001c7c00fe02061f083cd800d6c0070608060c2030602004300010480041400106),
  (0x62a94a64970b13136024283808080808080ff, 0x1cb801),
  (0x62a94a64970c530e6024283808080808080ff, 0x1eb000),
  (0x62a94a64970c928e6024283808080808080ff, 0x1bb001),
  (0x62a94a64970d118e6024283808080808080ff, 0x1ed000),
  (0x62a94a8c658a949c6024283808080808080ff, 0x600e0298080ca2006502004300010480041400106),
  (0x62a94a8c670b148e6024283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x62a94a8ca58a531c6024283808080808080ff, 0x16280402c01114004684080580028a01110804098010380338102807018c200c602004300010480041400106),
  (0x62a94a8ca58a929c6024283808080808080ff, 0x8a840805800186008908080a8016300402c00892002070067028a00a03007014c100a602004300010480041400106),
  (0x62a94a8ca68b148e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a8ca70b128e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a8cc54a531c6024283808080808080ff, 0x38e08462c2004258011a1001861404446012430091031050100a8044505014108028840144100982ea08b4c824b2832db008e1420180490c02440234250111031050088840204c0081c2c580162410067024880c02807018a200c502004300010480041400106),
  (0x62a94a8cc58a531a6024283808080808080ff, 0x601821005140031000a28601220620c020160088a0200a28006201110804098010341ea08f8e0071f003f108187c20f86087970019b8000338102807018c200c602004300010480041400106),
  (0x62a94a8cc58a919c6024283808080808080ff, 0x10c840030c0402c008508080a98a8438e0240c58406286140844302982a890cba03008642501111804880c228021420402c0040e03a83362900b10822c5801624100a7024880c0300700ca0806502004300010480041400106),
  (0x62a94a8cc58a929a6024283808080808080ff, 0x200188200a20804c244071404440a21801121010150020691c014f8c00fc4207c3043458040338103007014c100a602004300010480041400106),
  (0x62a94a8cc58a93196024283808080808080ff, 0xa1800508810c84b12208f02047801162c0031602004300010480041400106),
  (0x62a94a8cc58a94966024283808080808080ff, 0x600e0298080ca2006502004300010480041400106),
  (0x62a94a8cc62b150e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a8cc64b148e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a8cc68a948e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a8cc70a530e6024283808080808080ff, 0x1db000),
  (0x62a94a8cc70a928e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a8cc70b118e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15234362b151c6024283808080808080ff, 0x20700882253c0823f0071d082a741147a08b160806060830302004300010480041400106),
  (0x62b15234364b149c6024283808080808080ff, 0xb14010160048a040ac2044120802301108800514080c12002c14e822c10300161101892004884040580081c7f00059f003f8081c7420f36001db000c5820181820c0c080cc2006602004300010480041400106),
  (0x62b15234368a949c6024283808080808080ff, 0xc9820),
  (0x62b15234368b149a6024283808080808080ff, 0x1cd800),
  (0x62b15234368b15196024283808080808080ff, 0xd9082a45408022680051474910c8013003884012380441400186008c840601c012a16c841404a840601c02321008151d24432004c3001600710802470006180102a011908110500143000a1163e0079d001ae800c74203320806060830302004300010480041400106),
  (0x62b15234370a531c6024283808080808080ff, 0x132104),
  (0x62b15234370a929c6024283808080808080ff, 0xc9820),
  (0x62b15234370b119c6024283808080808080ff, 0x112104),
  (0x62b15234370b129a6024283808080808080ff, 0x1cd800),
  (0x62b15234370b13196024283808080808080ff, 0x132104),
  (0x62b15234370b14966024283808080808080ff, 0x1cd800),
  (0x62b15234370b15156024283808080808080ff, 0x23d0464c18071280009113c40c220285e4090660482002c36410b000c4100460c44936c103260c0389400b407411844014380300e017808034840a8448546023d044e2501000c4930600c44900225926084389402404d004a852004c5001e3000e1259040d4180642442a30080150137038928144030a4c0280601c023212002c16286126044880a100950b6420b8282485521e9a0119b4011250204f010069081ac21260140300e035808140680d60205422327080c0058046420091400488800a282008c080c10220c3c803000514012a14880722028910142d9082b948240245004058e6c00f3a001990418a840389801c48206060830302004300010480041400106),
  (0x62b15234370c560e6024283808080808080ff, 0x1ce801),
  (0x62b15234370d148e6024283808080808080ff, 0xcc820),
  (0x62b15234562b151a6024283808080808080ff, 0x18f801),
  (0x62b15234564a949c6024283808080808080ff, 0x811900882410046040a2248039001c26085014028802c6000618081412002c11f02287c11074a03040c004884010385220e82948805844878190dc2184cd0d93046a5818f600214c908a2c040d8481810600e908030b0016225080e3448201d280c10286080c6b04140c82808824012210101531f0038c840181840c0c080ca2006502004300010480041400106),
  (0x62b15234564b149a6024283808080808080ff, 0x1cd800),
  (0x62b15234564b15196024283808080808080ff, 0x7a104a05208a04503020c0091c01190a00188088240300e0095085843b000c40089a40070b5c0200a0348446021f04403884088240028a1002a000c3010282400580050c002860014220028a011909e8413aa1050ab818c0610205042008cd7002022090040a9fc001c7c00fd02059b043ce800d740062a1006061030302004300010480041400106),
  (0x62b15234568a949a6024283808080808080ff, 0x18f801),
  (0x62b15234570a531a6024283808080808080ff, 0x11494304c12032108040980152400a911a50a4c00592204402611026090190840204c0028a53e0061f083cb8000030c635040110a0044500081a1408a31304132300990824880306061030302004300010480041400106),
  (0x62b15234570a919c6024283808080808080ff, 0xc9820),
  (0x62b15234570a929a6024283808080808080ff, 0x18d800),
  (0x62b15234570a93196024283808080808080ff, 0x11214228114008d080c03804542a54219800b0118840113404c11632040128858c014890a14980532aa020c03404c110220c122c218d41058b803458018245091602281140c8922642811a4430141636600b0aa083224848b012800f0118840982206a0a025140110a14a84306a0a025140110a1121420300e01150a9d0800051428b011800b000c300204c48b081408a064491321405680aeb80131b8018c024c4412001863180280d41404a28026088110a00405400a110050c31908132300990824880306061030302004300010480041400106),
  (0x62b15234570a94966024283808080808080ff, 0x71208),
  (0x62b15234570b119a6024283808080808080ff, 0x1cd800),
  (0x62b15234570b15136024283808080808080ff, 0x31f003f40811810608023020511f1081e4c10f3a001990418a840389801c48206061030302004300010480041400106),
  (0x62b15234570c550e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15234570c948e6024283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x62b1524c662a931c6024283808080808080ff, 0x785001c0e3040a00c0380282c04411010150020714a24229406448c0b090a14a2422940649060a24605040948904204023000a298e04374c104d8413580840234201c0e2b500c00618ac50203c1200e070030b004834608140b1c0e48a0407850014161002a0030b00162203c240120d0030b00103887c208a5c0c0b039848509208a52890807038ad4039b0822a110800618ac5020519100e071821400c52200c2c0120d1820502c7039228101150a00384400a800b110040e0030b00030c04b210160729d082d98215ac08ad5044a741316905a942014a03060e041008c1024100a0b0020700784802c0e01807248a0400618044210081315a8231200c004300010480041400106),
  (0x62b1524c662b131a6024283808080808080ff, 0x14f801),
  (0x62b1524c662b15166024283808080808080ff, 0x18f801),
  (0x62b1524c664a531c6024283808080808080ff, 0x1628022210040e0040994a840ad00200186248a051200c004300010480041400106),
  (0x62b1524c664a929c6024283808080808080ff, 0x33820ac10287091000a888190a0a161004412000c30044840405470910008920020705b2099f0809cc8263c20b8c840004300010480041400106),
  (0x62b1524c664b119c6024283808080808080ff, 0x5a228940ca399080a5450500510058a000c302048220054000c300428404058500512002c000a28021420202c0040e0ba412dd0087e800bd480582141f40813a904f36001bb000c5820004300010480041400106),
  (0x62b1524c664b129a6024283808080808080ff, 0x1cd800),
  (0x62b1524c664b13196024283808080808080ff, 0xa1410),
  (0x62b1524c664b14966024283808080808080ff, 0x1cd800),
  (0x62b1524c664b15156024283808080808080ff, 0x8870880150012285021801807004a8800514800620221133420aa00a200a1c00145008c85000c40030c0402333c00801a42c5402000c3040904800b00202c374024ba412fd001e6c00bd4807e8102cd8213a904f3a0033d0018a840004300010480041400106),
  (0x62b1524c664c560e6024283808080808080ff, 0x1db000),
  (0x62b1524c668a531a6024283808080808080ff, 0x1454a248284f1420703013c5040b4050d10281838100549002068005148902216c82408884015240028a011108020680204cfc800d3e007e21030f841e5c000220a3930415a800a542000186248a051200c004300010480041400106),
  (0x62b1524c668a919c6024283808080808080ff, 0xc9820),
  (0x62b1524c668a929a6024283808080808080ff, 0xda808e12142246080030c0112101015008a88005145021100186004484040540081a4744173a009bd001da880fc82066e203f10819a882f360033b001c9820004300010480041400106),
  (0x62b1524c668a93196024283808080808080ff, 0xa1410),
  (0x62b1524c668a94966024283808080808080ff, 0x910a12810c0a205002c22030a20220a004884040540081652608000c3159008932801440300ca2006502004300010480041400106),
  (0x62b1524c668b119a6024283808080808080ff, 0x1cd800),
  (0x62b1524c668b15136024283808080808080ff, 0x18f801fa040fc42079304333105e740067a0031d080cc820004300010480041400106),
  (0x62b1524c668c550e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1524c668c948e6024283808080808080ff, 0x1dd000),
  (0x62b1524c6709919c6024283808080808080ff, 0x116104),
  (0x62b1524c6709929a6024283808080808080ff, 0xb10c1a8544122039121828a042040232d410620482e4c01fa40475282189810c480a1c88a640a8514044015110220c0044840404c0081a6a504000c31f9001f4c00fc82069f003f1081a7420f3600313041163008b0824500300c61006302004300010480041400106),
  (0x62b1524c670a53166024283808080808080ff, 0xac410),
  (0x62b1524c670a92966024283808080808080ff, 0x13240202a244070a26400132268818144c20606309101c502180220c000c3004054001864b8506a641002248288144d85032a20b8f80197420cdc4061f08317105e6c00726083190805100c004300010480041400106),
  (0x62b1524c670a93156024283808080808080ff, 0x9c280462100a0b00225801a42011a10050e200188800b08904204023000a2803b028006204023000a280405400896000c3248284616026001c00690a6660201438008966120926c481160146801a34007060e055280464c112b140813c058c80401d8200e49349204a160201d8149060a4818512084080460014536820b96105920a100690804098ac510033a0019c0a01149120840028a000c3248304400a8c641022228100160a043092281018070825100112c0202a000c3004684400a8d26806134101d09116905c268263201007248412880018665841728a0bac500011a1008133588212450401d8101807248a040051408046001860e6412a0430080460018600760403922890422002c000c301008c0028a7260876820b96105011a1018073190400204c009110048a0072440601c9228100145020118088500202a00186002444088300804608120b190811200c004300010480041400106),
  (0x62b1524c670b11966024283808080808080ff, 0x1cd800),
  (0x62b1524c670b13136024283808080808080ff, 0xa7c00fd0207e2103c9821e740053a101990411200c004300010480041400106),
  (0x62b1524c670c530e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1524c670c928e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1524c670d118e6024283808080808080ff, 0xcc820),
  (0x62b15264362a931c6024283808080808080ff, 0x1e140070380601c01416022088080a80103844aa181e12012c850208c0028a080260203080581c0300e27140818a440581c0030c028c88030b00282c8c09150a120020714e8410d38196890800a285a302011a1124d0c0f0a1040940300e168c0a28a08200980028a025908203080381c00186022108040991e105708403840814203061018004300010480041400106),
  (0x62b15264362b131a6024283808080808080ff, 0x14f801),
  (0x62b15264364a531c6024283808080808080ff, 0x2b42080051401026185820088a14a840708403840814203061018004300010480041400106),
  (0x62b15264364b119c6024283808080808080ff, 0x112104),
  (0x62b15264364b129a6024283808080808080ff, 0x1cd800),
  (0x62b15264364b13196024283808080808080ff, 0x10e145011a156841102145260c070a080180700bc040030c48a810071081104800514080c1380241c0060e001800a1838022102905000c400e210044d002860400a80028a0802605207a0892202321008d08c245091502404682800e0481a08149010348081a0814058402a2050162002c0a6607088c080062568410a2e04e00901004c6931054bc0118124880a2568410cbc00a5c1032d040c1c0a4c0886122828b81568410046846720902f0100710800a286122840a41081a4040d04e00a070014090341c0121000c41004c0014500bc04046420300e1848a102920206901034140031100160200980028a01780808c840143000a11000c31c0120402a20300e2002c2001880030c1004c02211000a2801422044120802602030404058e6c00b360879d0014a840004300010480041400106),
  (0x62b15264364c560e6024283808080808080ff, 0x1ce801),
  (0x62b15264368a531a6024283808080808080ff, 0x20304e00907000c0014515a8233f001a54025cc016a620b4f801daa00c5e4061f20337101f8840c3e1056a82317105e5c005ae003930414a840004300010480041400106),
  (0x62b15264368a919c6024283808080808080ff, 0x112104)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x62b15264368a929a6024283808080808080ff, 0x2a61101420030c008908080a801034d68086f40076a803f10815aa08f360035b001c9820004300010480041400106),
  (0x62b15264368a93196024283808080808080ff, 0x47a1055a8236a2099742052a022940191210c70a08000c3122a05100c20028a040609c0120e00307000c0050c122a04e00880028a0802609225b720859b082081a4040d0449329854601ac825029204912db9042cd8411d1040915025001c081a4040d0449329854601ac825029200143000a110220a0d26125192368451cba10122248a161028096122281c01408149010348007108110500061828191005089001615610528b8138024040130bd40156a0882590be21022d01d21d81c40309c01202009802e8814ac08a2e046e00c89181008d080c03805d029b0824ba1009225a8149085460008d20a0259100c2700480280b0110502009810348140c881d0a005d0282068440309c012081490022a101807014058088281004c00508802268e00a056a08d280300388408a42a54020014500061820098080c10101516a8234a840004300010480041400106),
  (0x62b15264368a94966024283808080808080ff, 0x12d018c94410221215a0300d01cde800fc8204a26105130270048000c304013010182db040e3e007e21038e8415b208f360035b001498208b2804584100ca2006502004300010480041400106),
  (0x62b15264368b119a6024283808080808080ff, 0x112104),
  (0x62b15264368b15136024283808080808080ff, 0x4d05202214401942008911002a091140ec0803600c00145020304e00903602404061020304101820089200448be8102ec080700501b012000a28513027001863e00793043ce800044240101631d080ec80066410000c3122a04ec008004300010480041400106),
  (0x62b15264368c550e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15264368c948e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15264370d118e6024283808080808080ff, 0x112104),
  (0x62b15264562a931a6024283808080808080ff, 0x20680882293c0243e4061f083c982193882c3c41460c1030602004300010480041400106),
  (0x62b15264564a531a6024283808080808080ff, 0x549000a280204c022280111080409801034a5882dac012950094f80187c80c3e1061e20bcb800c4c1052a10060c1030602004300010480041400106),
  (0x62b15264564a919c6024283808080808080ff, 0x71208),
  (0x62b15264564a929a6024283808080808080ff, 0x18d800),
  (0x62b15264564a93196024283808080808080ff, 0x890c14082300c0380d4420542400145003884c912506a2102a12000a2801c4264892a5540e4c028045420300e008d08110480204cc642052a100e2c00916027004408026020510f108058a081c482060c1030602004300010480041400106),
  (0x62b15264564a94966024283808080808080ff, 0xc288064143080e3800c0a26100e940032a0000c33243061028240251080263e2012502221810c5c4826480385120c280510c0861001600030c081414003121a28a0e9400161101851011088024420202a0040b3e41038f801f8840f360031908149820183040c18080ca2006502004300010480041400106),
  (0x62b15264564b119a6024283808080808080ff, 0x1cd800),
  (0x62b15264564b15136024283808080808080ff, 0x20098800e14b8505c014000514800e10c086020504800b0fe000ab90475d001ae010800e1380281400706003804c112002c200189260440588a024510130440884404412400709c0140a00383001c0220900224801122781040119080c03802542008913800a1c003004058f8840e3e007e8103c9821e740062a10060c1030602004300010480041400106),
  (0x62b15264564c550e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15264568a919a6024283808080808080ff, 0x34a8232401c0389200a4880c8a0021420202a0054c0080a8021440081a7e40071f003f808187c20f360035b001c9820183040c18080ca0806502004300010480041400106),
  (0x62b152645709919a6024283808080808080ff, 0x3528232401c044281408a008098021440081a53e0061f083cd800b6c006260822c60116104183040c18080c60806302004300010480041400106),
  (0x62b15264570a91966024283808080808080ff, 0x10016020098e8441c083082050402142e8c01fc4024a044430218891810220c248038a101c40251140288604300611440058000c3020505000c404418010150042880102cfc800e3e007e21030f841e6c006b6003930418c840183040c18080ca0806502004300010480041400106),
  (0x62b15264570a93136024283808080808080ff, 0x78104008d080c03804542008913800a1c003091702781041408a0024580030c5620ae3600b0b2052601402e810050d01106000514022a101807004684011240102663e0069f0030f841e4c10e3210060c1030602004300010480041400106),
  (0x62b15264570c918e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1528c654a531c6024283808080808080ff, 0x4914898205004258011a1001860c0444c101850211031050100a804450b11812810c000c3004c22071246220931102870308001864824880b4840b8484880e385080e06040234230111304061408440c4140222100813002070067028900602807018a200c502004300010480041400106),
  (0x62b1528c658a531a6024283808080808080ff, 0xc0444200a2800620111080409801034d6c00c3e0162e20b4f801f8840c3e107c30431b105e5c0056e002b6008067028900602807018c200c602004300010480041400106),
  (0x62b1528c658a919c6024283808080808080ff, 0x86420018602016004284040548a00e44013245084c98086880638508140860a0422043211808898206006114010a102016002070c9820053810300700ca0806502004300010480041400106),
  (0x62b1528c658a929a6024283808080808080ff, 0x22a102016000618022420202a01150800a28a04223011102886004484040540081a7a6007e2103e18218e882f360033b0019d0040338103007014c100a602004300010480041400106),
  (0x62b1528c658a93196024283808080808080ff, 0x9003c301113000e0c0450012380030c02190ac4284c0038301111400b0c04500601c022a8011508100b09003c38181001450c2c04c0038301111400b0c045000618c7420448c11c24400030c043210101523c0811e0048900628508142820a1402004300010480041400106),
  (0x62b1528c658a94966024283808080808080ff, 0x600e0298080ca2006502004300010480041400106),
  (0x62b1528c662b150e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1528c664b148e6024283808080808080ff, 0x1dd000),
  (0x62b1528c668a948e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1528c670a530e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1528c670a928e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1528c670b118e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1528cc549919c6024283808080808080ff, 0x600e0294080c60806302004300010480041400106),
  (0x62b1528cc549929a6024283808080808080ff, 0xcca08a81089a00306022203106008908100a8085420030c020150044840404c0081a7c6007e2103e1821053810300700c61006302004300010480041400106),
  (0x62b1528cc589919a6024283808080808080ff, 0x332822a042203086008508100b0200a280062010130042880103493882fa60069f003f108187c20f860879b0015d800053810300700c60806302004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x62b1528cc58a93136024283808080808080ff, 0x800e1004490c044400618301413400c200384011245021100186140904d00280804c786085a01411e040004300010480041400106),
  (0x62b1528cc62a930e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1528cc64a530e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1528cc64b118e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b1528cc68a918e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15294654a529c6024283808080808080ff, 0x6602),
  (0x62b15294658a519c6024283808080808080ff, 0x6502),
  (0x62b15294658a529a6024283808080808080ff, 0x6602),
  (0x62b15294658a53196024283808080808080ff, 0x409804442022210050c0028457280040a485c8202e4008067028900602807018c200c602004300010480041400106),
  (0x62b15294658a92996024283808080808080ff, 0x9003cb80600220e241180c00385001a20524102905a4804904603000e1400688149040a4104023014430011340028a011508024700224200a1847011060059208449041202f10014430012380089a0050c000a28040540018601150804484080580338103007014c100a602004300010480041400106),
  (0x62b15294658a94956024283808080808080ff, 0x600e0298080ca2006502004300010480041400106),
  (0x62b15294662b148e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15294670a528e6024283808080808080ff, 0x6602),
  (0x62b15294c529919c6024283808080808080ff, 0xa502),
  (0x62b15294c529929a6024283808080808080ff, 0xa602),
  (0x62b15294c54992996024283808080808080ff, 0x143000a1100186010a840224200a1800508800a29c03255001a24584000a2801c42508926a2102c900860324c5421c82093148868b443bb10080916000c306482854c8159208142a04a112240851080291a012043323609111800b35004802a220722859208142244a0034d6082c2e10c00a2801c425089222d40e5830b648208426108029351100d0088d440259210241140200a4960c28802935110010098f0c10ea2080054440e450b2410482090028440143096482c7a10426e071c014042a1018830044840404c053810300700c61006302004300010480041400106),
  (0x62b15294c589519a6024283808080808080ff, 0x6302),
  (0x62b15294c58991996024283808080808080ff, 0x47030102904106828006247006204185000c420054174824a24508b4430432162910ec9040a0034043210050c0028458e84145b01c7006204184d00880308600850802860014220028a021908042840404c053810300700c60806302004300010480041400106),
  (0x62b15294c58a53136024283808080808080ff, 0x41cc0f380a307303ce028b018a23d0831e140283145e8020c24456200c8c00e41c50cc245162840800e11002a0110716288068050041a08082a8005144005840070a0018810098ce208c1cc0c024590714300892004488022480112200186008d081883004442309113000e120070a0034ce028d6882630039071430620c0048b0100b00030c011a10050d000a280444200892008133c7003e18210338102807018c200c602004300010480041400106),
  (0x62b15294c62a530e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15294c62b118e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15294c64a528e6024283808080808080ff, 0x6602),
  (0x62b15294c68a518e6024283808080808080ff, 0x6502),
  (0x62c34a8c670b0e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c34a8cc5898e1a6024283808080808080ff, 0x782403c1101e0180004300010480041400106),
  (0x62c34a8cc64b0e0e6024283808080808080ff, 0x1e8100),
  (0x62c34a8cc68a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c3528c658a8e1a6024283808080808080ff, 0x2194000c306022850421282088100b00405400a9800145300288a08220101c010150020680f810004300010480041400106),
  (0x62c3528c670a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c3528c670b0d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c3528ca5898e1a6024283808080808080ff, 0x301140101301f0808ca4307d0117806015c055d0042900e282109c14045e20918a811808a0100b08ca4307d0117806000c300ae02ae80214807141084e0a022f1048c5408be0100f808e6c00f321069f0005f800004300010480041400106),
  (0x62c3528ca58a8e166024283808080808080ff, 0x20030900184200a20804a25144000a29801420402c02a06141045140440028a6005080407004054008166514032820914014004300010480041400106),
  (0x62c3528ca64b0e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c3528ca68a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c3528ca68b0d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c3528ca7098e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c3528ca70b0b0e6024283808080808080ff, 0x15f000),
  (0x62c35294658a4e1a6024283808080808080ff, 0x4c5008058022280054c3002851004c0612401110802068080580101c1cc08018c200c602004300010480041400106),
  (0x62c35294658a8e196024283808080808080ff, 0xc9842280160c00b22803920824c22a060050810c840c01c022a80115085f023a01220540c60248817440005149041261110a6c20a85643022a103007010c840030cc6c20a37105c70428d45105a2800c8a0100b00405400a11021920100b0014220101c6d041406c2003602004300010480041400106),
  (0x62c35294670a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294670b0c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294a5894e1a6024283808080808080ff, 0x148a866002c8802a60050ae220b64122d0091610c0b0028510054001867b2004cf0420e22806228010908100b0026300402c01092004071cc841398100c405018c100c602004300010480041400106),
  (0x62c35294a5898e196024283808080808080ff, 0x15e0088802a5d8010168a1801420191402016002844086480402c0101300284402038f6400f72007e8203f4081e6420ed041406c2003602004300010480041400106),
  (0x62c35294a58a4e166024283808080808080ff, 0x180e009888026445b209b0c1065140328280730084a2811cc08018c200c602004300010480041400106),
  (0x62c35294a58a8e156024283808080808080ff, 0x4328020160080a8012220540c6821086c22a945100592400145300284034300402c0048880407194500ca08245005006c1003602004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x62c35294a62b0e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294a68a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294a68b0c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294a7094e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294a70b0a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294c5298e1a6024283808080808080ff, 0x2a600103450491261840e60100030c057010274400603809d0292c8294982000a29e49009a882d9e000ef00067820ba802261808e604052018004300010480041400106),
  (0x62c35294c5494e1a6024283808080808080ff, 0x161125ce2204a610000a2806c420131118c090c0648c48420402a312108100a801034d648081092319283a9900ce420ce441400618c4a0294c02251808e604052018004300010480041400106),
  (0x62c35294c5498e196024283808080808080ff, 0x6f200778203ac901fa040eb21075820a536002990414806006c2003602004300010480041400106),
  (0x62c35294c54a4e166024283808080808080ff, 0x750906c304094242c628002c16004c440301c30891184090188280102c0402a01114318280730203980414806018a200c502004300010480041400106),
  (0x62c35294c588ce1a6024283808080808080ff, 0x5c4290412465144368a27a209acc20369800a4c106002c0028a180ca130c809845000a9118c0a0006180805800a980040d000a28080580101c6924034908073020c20a06104130820452018004300010480041400106),
  (0x62c35294c5898d196024283808080808080ff, 0x2c900920844d042118c4a006a400030cc00a1020160b60321b419f8840b74807e8103cc8416e104978826dd0015e800af00436580006a2003502004300010480041400106),
  (0x62c35294c58a4d166024283808080808080ff, 0x9c600),
  (0x62c35294c58a8c966024283808080808080ff, 0x432402016000c3002422022a201015000a28024220081607d045b64029e6014f20896c825b4c0161820004300010480041400106),
  (0x62c35294c58a8d156024283808080808080ff, 0x10ca0080580202a00186002444800c20129800145300288808a28204a47006300304800c20804c01015000618012220101a365801b241126804004300010480041400106),
  (0x62c35294c58a8e136024283808080808080ff, 0x22a801015000a2801122400610120d1011458034890450211608805441069008341410251001841009842b8181150a38031801420402c000c300224402038f2c00e864034220852018004300010480041400106),
  (0x62c35294c62a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294c62b0d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294c64a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294c64b0c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294c68a4d0e6024283808080808080ff, 0x17b000),
  (0x62c35294c68a8c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294c708ce0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294c7094d0e6024283808080808080ff, 0x17b000),
  (0x62c35294c7098c8e6024283808080808080ff, 0x17d000),
  (0x62c35294c70a4b0e6024283808080808080ff, 0x17b000),
  (0x62c35294c70a8a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c35294c70b098e6024283808080808080ff, 0x1ea801),
  (0x62c362a465298e1a6024283808080808080ff, 0x549000a28084420081a450110e60411400c004300010480041400106),
  (0x62c362a465494e1a6024283808080808080ff, 0x1092008484026220180e005488b682394300ca0a01cc0412860473020004300010480041400106),
  (0x62c362a465498e196024283808080808080ff, 0xc14423101400c8a0100a8014220101c60060900184800c2080466005080809994300ca08245003006c2003602004300010480041400106),
  (0x62c362a4654a4e166024283808080808080ff, 0x159105e6420631400188280102c0402a0111431828073020398040c403018a200c502004300010480041400106),
  (0x62c362a46588ce1a6024283808080808080ff, 0xe6420c50430c40500030c0402c0040d0d50400c7028c00e650c00e602094302398106105030820984102004300010480041400106),
  (0x62c362a465898d196024283808080808080ff, 0x200308401500805800a11200308401500404c00a110080d2d7002eb801fc040eb2104d7042bc2091f104dba0027d00194300ca08245003006a2003502004300010480041400106),
  (0x62c362a4658a4d166024283808080808080ff, 0x16b800),
  (0x62c362a4658a8c966024283808080808080ff, 0x23a20b801820600e009089554059030290c140090c0100b1698080030c53e006ba0204f81127a08b3e007b8802de40167600fe0207990826b82167208db6002bb0003100c004300010480041400106),
  (0x62c362a4658a8d156024283808080808080ff, 0x400611002c000618012220101a020160f60123b20975c00be4807f0103cc84135c10ae4826dd0015e800004300010480041400106),
  (0x62c362a4658a8e136024283808080808080ff, 0x39b003f8081f8840f321072a20a6a820004300010480041400106),
  (0x62c362a4662a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c362a4662b0d0e6024283808080808080ff, 0x177000),
  (0x62c362a4664a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c362a4664b0c8e6024283808080808080ff, 0x17d000),
  (0x62c362a4668a4d0e6024283808080808080ff, 0x17b000),
  (0x62c362a4668a8c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c362a46708ce0e6024283808080808080ff, 0x6a820),
  (0x62c362a467094d0e6024283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x62c362a467098c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c362a4670a4b0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c362a4670a8a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c362a4670b098e6024283808080808080ff, 0x1ea801),
  (0x62c362a4c4c8ce1a6024283808080808080ff, 0x20030840150800c20804c73210418219180580081a4600731860184140c2082610408e4100720202900c0c8060186080c302004300010480041400106),
  (0x62c362a4c5298d166024283808080808080ff, 0x9490108840203400816010130026500404c01292009488108a00051444781800c331d203ac84192c2049e4061f2038c94183c82c5c416cf00137800b1c104dc01130c0473020004300010480041400106),
  (0x62c362a4c5498c966024283808080808080ff, 0x402630030580142928064961000b0905101c61411282909011449064848321080a8a1b20a0580c5051124192120c8401324009910360500b0480580c5051124192120c840030c2005816d047e2103ac84192c2008429339082700a00804c200308080980061801211021510100a80404c0028a00908802058da411004300010480041400106),
  (0x62c362a4c5498e136024283808080808080ff, 0x4490022459c140c6c80e721071b0838d105390401c8080a403032018004300010480041400106),
  (0x62c362a4c588cd166024283808080808080ff, 0x16b800),
  (0x62c362a4c5898d136024283808080808080ff, 0x4490022440030cc00a1020162f40218014202026004488040695a4110030c69e007e2103e188197c00ef0807f0103ac841b1c10af08247c4136e8009f4004f802006a0803502004300010480041400106),
  (0x62c362a4c6298d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c362a4c648ce0e6024283808080808080ff, 0x18c840),
  (0x62c362a4c6494d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c362a4c6498c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x62c362a4c64b098e6024283808080808080ff, 0x1ea801),
  (0x62c362a4c688cd0e6024283808080808080ff, 0x17b000),
  (0x62c362a4c68a898e6024283808080808080ff, 0x1ce801),
  (0x64c55294654a4e196024283808080808080ff, 0x1f0080),
  (0x64c55294670a4c8e6024283808080808080ff, 0xe410),
  (0x64c55294a5294e1a6024283808080808080ff, 0xc602),
  (0x64c55294a5298e196024283808080808080ff, 0x1e4800),
  (0x64c55294a5494e196024283808080808080ff, 0x8029020128a082400186010908100a801422421c1410a2208505e08085041220070840345000c80804a011160068300030c0402a0109200284402038f044026005006c2003602004300010480041400106),
  (0x64c55294a54a4e156024283808080808080ff, 0x200a40804a282090084b0032180402a01114002445bc10112a91e32127c101141a08a0424660120e40494720803e100048880407163821f044027140138208980140628803140806c1003602004300010480041400106),
  (0x64c55294a588ce196024283808080808080ff, 0x11801c80161021909410883202c1889202d141201a0a082400e2100c8a020128400a800186010508100b001422043240201600284402038a540478220006c2003602004300010480041400106),
  (0x64c55294a62a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x64c55294a68a4c8e6024283808080808080ff, 0x1e8800),
  (0x64c55294a7094c8e6024283808080808080ff, 0x1f9000),
  (0x64c5629465294e1a6024283808080808080ff, 0xc602),
  (0x64c5629465298e196024283808080808080ff, 0x20260211080407001422da40069210328101940408a00625003006c2003602004300010480041400106),
  (0x64c5629465494e196024283808080808080ff, 0x2154060648e884039050104288e4049900c010052000c30084840805400a1118807082144201a20222c00d06200190200a40018602015008490014220101c5ae004d7043ea800bd4007e020006c2003602004300010480041400106),
  (0x64c56294654a4e156024283808080808080ff, 0x8006420070880160034300222100488804070200a4c8060640120e40480c41401b10011108100a967801f8840dcc2069f003cc841b1c10faa002f5001f80800628803140806c1003602004300010480041400106),
  (0x64c562946588ce196024283808080808080ff, 0x4454180162924081744001c4202491522142286109410ce6420d68826246534a8100540c00714015030049220222a1c809015030a48428a184250433990835a209f4420184488e40483002c0028a040e2020119900c005a2800c8a000618041420402c00508810c900805800a110080e006c2003602004300010480041400106),
  (0x64c5629465894d196024283808080808080ff, 0xa08c04006210524082904a08c02005804023359082a08443101803086002470034140101a16c0642a6460d22802511282110024702554352a21a504304aa86012380101a0128a00bc04a0844001866b21044ae066350031a0832807100384620a0100d118805082920410a24006228951020704a08c0504221c8030a4038620a03100a104288201183002c2d80c854c8c1a45004a225042209550c09444a0844001866b2105968222532331a08184488c40483002c018920080d006828e18424a0860c0ca0c22440c54402511068874cb0860883812ca189550fd1080e28402901c00710941088620300610c0048e0068280203406228105240188a0031240101a2391172011104288310500402332018008058063200080d002844e28200630403180806a2003502004300010480041400106),
  (0x64c56294658a4c966024283808080808080ff, 0x445002221009088088a0044420028a00908802059cd801e6420fa600363001b1080d88020c403018c200c602004300010480041400106),
  (0x64c56294658a4d156024283808080808080ff, 0x632904024500805806d200319029b400ce81167208b3e0049f803cc84127a08b8a08018c200c602004300010480041400106),
  (0x64c56294658a4e136024283808080808080ff, 0x98a0100b0044500028a00448a00190a08a000ca220031000a28801c2c8006400b0842145000c8200580c4430cf04247c2123a188390c018490044420402c000c300224402038e7400f3210418c200c602004300010480041400106),
  (0x64c56294658a8c956024283808080808080ff, 0x3602),
  (0x64c56294662a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x64c56294662b0c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x64c56294668a4c8e6024283808080808080ff, 0x1f9000),
  (0x64c5629467094c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x64c56294670a4a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x64c56294c4a8ce1a6024283808080808080ff, 0xc302),
  (0x64c56294c4c8ce196024283808080808080ff, 0x53410),
  (0x64c56294c4c94d196024283808080808080ff, 0x540e51608a8a4445201cc40220305100682802034cc028630500e40507201814d90b0a141003849801c08348041a09841a02a32528a0c620300829041009820a4110428840149cc84169a0898809018418031240101a020130038852882808344041a0a501508a5459095198828100189042828206120031020131638218a10c49488f182818804431018030510068280804c0101a18c48010098042420101a005089c5041a884006184030c0806a2003502004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x64c56294c528ce166024283808080808080ff, 0xc502),
  (0x64c56294c5294d166024283808080808080ff, 0xc602),
  (0x64c56294c5298c966024283808080808080ff, 0x1a5800),
  (0x64c56294c5298d156024283808080808080ff, 0x80980844239a103690473a4038ca4139c10e7090004068012222da08c74825c5041a4840004300010480041400106),
  (0x64c56294c5298e136024283808080808080ff, 0x4c50006180202602114000a2801122021a401013000618011220101c4788274908052018004300010480041400106),
  (0x64c56294c548ce156024283808080808080ff, 0x15a41129a10660143300300c450020a1020150024440424c1005204026080944e8820cc02414d0800244402038f6400fc4206e61036b801d6420d8e087d50017a800fc04014d800a6820520180628203140806c1003602004300010480041400106),
  (0x64c56294c5494c966024283808080808080ff, 0x1e9800),
  (0x64c56294c5494e136024283808080808080ff, 0x85500402a00145002244026300030c020150084900030c008910080e2d70026b821f54005ea003f010052018004300010480041400106),
  (0x64c56294c54a4b156024283808080808080ff, 0x1ea800),
  (0x64c56294c588ce136024283808080808080ff, 0xa5104),
  (0x64c56294c628ce0e6024283808080808080ff, 0x80e0010480041400106),
  (0x64c56294c6294d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x64c56294c62a4b0e6024283808080808080ff, 0x1f3000),
  (0x64c56294c6494c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x64c56294c64a4a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x64c56294c688cc8e6024283808080808080ff, 0x1f9000),
  (0x64c56294c68a498e6024283808080808080ff, 0x1f9000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst, b5.map Prod.fst, b6.map Prod.fst, b7.map Prod.fst, b8.map Prod.fst, b9.map Prod.fst, b10.map Prod.fst, b11.map Prod.fst, b12.map Prod.fst, b13.map Prod.fst]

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
  exact nomatch hl

set_option maxRecDepth 65536 in
private def certTree : SetTree := buildTreeAux 20 allReps

set_option maxRecDepth 65536 in
private theorem certTree_all : certTree.All Impossible :=
  buildTreeAux_all 20 allReps allReps_impossible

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
  if !((decide (p6.countP (fun m => ([70, 74, 76] : List Nat).elem m) = 1) && !(p6.elem 112))) then true
  else
  let c0 := countBit p6 0
  let c1 := countBit p6 1
  let c2 := countBit p6 2
  let c3 := countBit p6 3
  let c4 := countBit p6 4
  let c5 := countBit p6 5
  if !(c0 ≤ 2 && c1 ≤ 4 && c2 ≤ 4 && c3 ≤ 4 && c4 ≤ 4 && c5 ≤ 4) then true
  else
    (treeN.lookup (149794 - degKey p6)).all fun pN =>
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
private theorem checkAll_0 : checkAllMod 16 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_1 : checkAllMod 16 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_2 : checkAllMod 16 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_3 : checkAllMod 16 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_4 : checkAllMod 16 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_5 : checkAllMod 16 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_6 : checkAllMod 16 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_7 : checkAllMod 16 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_8 : checkAllMod 16 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_9 : checkAllMod 16 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_10 : checkAllMod 16 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_11 : checkAllMod 16 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_12 : checkAllMod 16 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_13 : checkAllMod 16 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_14 : checkAllMod 16 14 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_15 : checkAllMod 16 15 = true := by decide +kernel

private theorem checkAll_ok : (chooseList pool6 5).all checkPair = true := by
  refine all_of_mod _ _ 16 (by omega) fun r hr => ?_
  interval_cases r
  · exact checkAll_0
  · exact checkAll_1
  · exact checkAll_2
  · exact checkAll_3
  · exact checkAll_4
  · exact checkAll_5
  · exact checkAll_6
  · exact checkAll_7
  · exact checkAll_8
  · exact checkAll_9
  · exact checkAll_10
  · exact checkAll_11
  · exact checkAll_12
  · exact checkAll_13
  · exact checkAll_14
  · exact checkAll_15

private lemma base12_in_target (k : Nat) (hk : k < 12) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base12, ofMask m ∈
      (insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {0, 3}, {4, 5}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 1}, {0, 2}, {0, 3}, {4, 5}} : Finset (Finset (Fin 7))) := by decide +kernel
  have hp_inv : ∀ j : Fin 12, ∀ x ∈ pMasks,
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
private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro T
  dsimp only
  intro hTcard hT3 hdeg hsubP hex hch
  let T6 := T.filter (fun t => (6 : Fin 7) ∈ t)
  let TN := T.filter (fun t => (6 : Fin 7) ∉ t)
  have hT_eq : T6 ∪ TN = T := by ext t; simp only [T6, TN, mem_union, mem_filter]; tauto
  have hT_disj : Disjoint T6 TN := Finset.disjoint_left.mpr fun t h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have h6_pool : T6 ⊆ (pool6.map ofMask).toFinset := by
    have hEq : (((univ : Finset (Fin 7)).powersetCard 3).filter
        (fun t => (6 : Fin 7) ∈ t ∧ (({{0, 1}, {0, 2}, {0, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)) =
        (pool6.map ofMask).toFinset := by decide +kernel
    rw [← hEq]
    intro t ht
    obtain ⟨htT, h6t⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT3 t htT⟩, h6t, hsubP t htT⟩
  have hN_pool : TN ⊆ (poolN.map ofMask).toFinset := by
    have hEq : (((univ : Finset (Fin 7)).powersetCard 3).filter
        (fun t => (6 : Fin 7) ∉ t ∧ (({{0, 1}, {0, 2}, {0, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)) =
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
  have hPdeg6 : (({{0, 1}, {0, 2}, {0, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (6 : Fin 7) ∈ p)).card = 0 := by decide +kernel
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
  have hPdeg0 : (({{0, 1}, {0, 2}, {0, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 3 := by decide +kernel
  have hPdeg1 : (({{0, 1}, {0, 2}, {0, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg2 : (({{0, 1}, {0, 2}, {0, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg3 : (({{0, 1}, {0, 2}, {0, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg4 : (({{0, 1}, {0, 2}, {0, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg5 : (({{0, 1}, {0, 2}, {0, 3}, {4, 5}} : Finset (Finset (Fin 7))).filter (fun p => (5 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit p6 0 + countBit pN 0 = 2 := by have h1 := hdeg 0; rw [hPdeg0] at h1; have h2 : countBit p6 0 + countBit pN 0 = (T.filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0; omega
  have hd1 : countBit p6 1 + countBit pN 1 = 4 := by have h1 := hdeg 1; rw [hPdeg1] at h1; have h2 : countBit p6 1 + countBit pN 1 = (T.filter (fun t => (1 : Fin 7) ∈ t)).card := hdeg_split 1; omega
  have hd2 : countBit p6 2 + countBit pN 2 = 4 := by have h1 := hdeg 2; rw [hPdeg2] at h1; have h2 : countBit p6 2 + countBit pN 2 = (T.filter (fun t => (2 : Fin 7) ∈ t)).card := hdeg_split 2; omega
  have hd3 : countBit p6 3 + countBit pN 3 = 4 := by have h1 := hdeg 3; rw [hPdeg3] at h1; have h2 : countBit p6 3 + countBit pN 3 = (T.filter (fun t => (3 : Fin 7) ∈ t)).card := hdeg_split 3; omega
  have hd4 : countBit p6 4 + countBit pN 4 = 4 := by have h1 := hdeg 4; rw [hPdeg4] at h1; have h2 : countBit p6 4 + countBit pN 4 = (T.filter (fun t => (4 : Fin 7) ∈ t)).card := hdeg_split 4; omega
  have hd5 : countBit p6 5 + countBit pN 5 = 4 := by have h1 := hdeg 5; rw [hPdeg5] at h1; have h2 : countBit p6 5 + countBit pN 5 = (T.filter (fun t => (5 : Fin 7) ∈ t)).card := hdeg_split 5; omega
  have hS_cnt : p6.countP (fun m => ([70, 74, 76] : List Nat).elem m) = (T ∩ ({{1,2,6},{1,3,6},{2,3,6}} : Finset (Finset (Fin 7)))).card :=
    countP_inList hnd6 hlt6 h6_pool [70, 74, 76] {{1,2,6},{1,3,6},{2,3,6}} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hm112 : p6.elem 112 = true ↔ ({4,5,6} : Finset (Fin 7)) ∈ T := h112 ▸ elem_filterPool6 112 (by decide) (by decide +kernel)
  have hf112 : p6.elem 112 = false := Bool.eq_false_iff.mpr fun h => hch.2 (hm112.mp h)
  have hchild : (decide (p6.countP (fun m => ([70, 74, 76] : List Nat).elem m) = 1) && !(p6.elem 112)) = true := by
    rw [hf112]; simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq]; omega
  have hp6_ok := List.all_eq_true.mp checkAll_ok p6 (mem_chooseList (filterPool_sublist pool6 T6) hl6)
  unfold checkPair at hp6_ok
  dsimp only at hp6_ok
  simp only [hchild, Bool.not_true, Bool.false_eq_true, ite_false] at hp6_ok
  have hle : (countBit p6 0 ≤ 2 && countBit p6 1 ≤ 4 && countBit p6 2 ≤ 4 && countBit p6 3 ≤ 4 && countBit p6 4 ≤ 4 && countBit p6 5 ≤ 4) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle, Bool.not_true, Bool.false_eq_true, ite_false] at hp6_ok
  have hdk : degKey pN = 149794 - degKey p6 := by rw [degKey_eq pN, degKey_eq p6]; omega
  have hpN_mem : pN ∈ treeN.lookup (149794 - degKey p6) := hdk ▸ mem_treeN (filterPool_sublist poolN TN) hlN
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

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 :=
  R38Unit21Proof.solve_all
