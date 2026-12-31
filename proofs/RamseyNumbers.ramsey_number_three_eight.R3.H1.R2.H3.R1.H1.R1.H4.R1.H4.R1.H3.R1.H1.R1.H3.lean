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
  (0x70a51a2c370b151c6024283808080808080ff, 0x30302),
  (0x70a52634368b151c6024283808080808080ff, 0x50502),
  (0x70a52634370b131c6024283808080808080ff, 0x50502),
  (0x70a52634370d160e6024283808080808080ff, 0xe840),
  (0x70a52634564b151c6024283808080808080ff, 0x50602),
  (0x70a52634568b151a6024283808080808080ff, 0x50602),
  (0x70a52634570a931c6024283808080808080ff, 0x50602),
  (0x70a52634570b131a6024283808080808080ff, 0x50602),
  (0x70a52634570b15166024283808080808080ff, 0x50602),
  (0x70a52634570c960e6024283808080808080ff, 0x50602),
  (0x70a52634570d150e6024283808080808080ff, 0x50602),
  (0x70a5322c364b151c6024283808080808080ff, 0x30302),
  (0x70a5322c368b151a6024283808080808080ff, 0x30302),
  (0x70a5322c370a931c6024283808080808080ff, 0x30302),
  (0x70a5322c370b131a6024283808080808080ff, 0x30302),
  (0x70a5322c370b15166024283808080808080ff, 0x30302),
  (0x70a5322c370c960e6024283808080808080ff, 0x30302),
  (0x70a5322c370d150e6024283808080808080ff, 0x30302),
  (0x70a5324c564a931c6024283808080808080ff, 0x30602),
  (0x70a5324c564b131a6024283808080808080ff, 0x30602),
  (0x70a5324c568a931a6024283808080808080ff, 0x30602),
  (0x70a5324c568c950e6024283808080808080ff, 0x30602),
  (0x70a54634570b150e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a5464c658a931c6024283808080808080ff, 0x40e2810440030c081c100145020118098184880e50030980305008c0102417c42052e20b8f8008fc0065c010c2c040f840004300010480041400106),
  (0x70a5464c668b150e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a5464c670b130e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a54664358a931c6024283808080808080ff, 0x30104940822014162840701c0a0080580202a60209281044048345080e038120100b00204c0081c6dc0071f0012f80007c20340601a0208d0102004300010480041400106),
  (0x70a54664368b150e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a54664558a931a6024283808080808080ff, 0x81a50208a5f001a7004c2c1003e10060c1030602004300010480041400106),
  (0x70a54664564b150e6024283808080808080ff, 0x188820),
  (0x70a54664570a930e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a34358a949c6024283808080808080ff, 0x600e0298080ca2006502004300010480041400106),
  (0x70a94a34370b148e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a4c654a531c6024283808080808080ff, 0x81243a41000c4140222100813002071c28200338102807018a200c502004300010480041400106),
  (0x70a94a4c658a919c6024283808080808080ff, 0x2c5001038200520018602011820482bb040cfc0077240376101f8840ae4824ec20b89820053810300700ca0806502004300010480041400106),
  (0x70a94a4c658a93196024283808080808080ff, 0x13c1009c18c041400710800c3020482400540174100b8294082400e2100145040904400a4010264791047a82230702183810050c002845d280068050402283a4101c2820004300010480041400106),
  (0x70a94a4c658a94966024283808080808080ff, 0x1c1820),
  (0x70a94a4c662b150e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a4c664b148e6024283808080808080ff, 0x148820),
  (0x70a94a4c670a530e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a4c670a928e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a54358a531c6024283808080808080ff, 0x88840204c0081c70a0800ce04305041828102807018c200c602004300010480041400106),
  (0x70a94a54358a929c6024283808080808080ff, 0x8a840805800186008908080a8016300402c008920020718f80187c20e260800ce04305041828103007014c100a602004300010480041400106),
  (0x70a94a54368b148e6024283808080808080ff, 0x188820),
  (0x70a94a54370b128e6024283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x70a94a54554a531c6024283808080808080ff, 0x1f3001),
  (0x70a94a54558a531a6024283808080808080ff, 0xb80c804502002a000618102821004a7c82061f08256303e5c006ae0001883004442010260040d385040067023080a02807018c200c602004300010480041400106),
  (0x70a94a54558a919c6024283808080808080ff, 0x864200186020160042840405404c0c00a49004498086420018610029002c61008c00030c040a0a5e8031a483a04124bd00634907408248046040228000618102821004a01845004284080580081c7e4007e210389820053810300700ca0806502004300010480041400106),
  (0x70a94a54558a929a6024283808080808080ff, 0x2b0a182886002a60010340202a0089223c8822d11596a08c5940c5a82b6580048114516082ca008067023080a03007014c100a602004300010480041400106),
  (0x70a94a54558a93196024283808080808080ff, 0xdd800fc8207e2103c2820004300010480041400106),
  (0x70a94a54558a94966024283808080808080ff, 0x1c1820),
  (0x70a94a54562b150e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a54564b148e6024283808080808080ff, 0x148820),
  (0x70a94a54568a948e6024283808080808080ff, 0x188820),
  (0x70a94a54570a530e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a54570a928e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a54570b118e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a549549929c6024283808080808080ff, 0x1607011a44280d01004a100688608281048200b11021508da20b6d0043680a01883004484080548342c82348b00190016300824100588800c30c0322d280c56048ada0086d014031060101300449001038f8810f46086fa0034f801804607c42061f083cd800b6c0071208014e0430510182810300700c61006302004300010480041400106),
  (0x70a94a549589919c6024283808080808080ff, 0x6b80f89100104824cd010e50645a832006189ca08818432cc20b40824c6d00fc42051b412ad209e6c006b60035a010ad018c4c1071208014e0430510182810300700c60806302004300010480041400106),
  (0x70a94a549589929a6024283808080808080ff, 0x600e0298080c61006302004300010480041400106),
  (0x70a94a54958a53166024283808080808080ff, 0x1c1820),
  (0x70a94a54958a92966024283808080808080ff, 0x1c1820),
  (0x70a94a54958a93156024283808080808080ff, 0x40944590301400785052204f043000b01385180828e8c10fc820578822aa41948b0424580b170830f84100a1c00186028384048340c16108025281049d1821f9040a2e82413c040030c0c161502090801483041401026065c0c14039008c0022a101807004684aa80ca1c2150c90980059992400600e4649081c0a00112c001860201610187a90438e14200050e0a0a4436340600160120d1544331c843c0c11027808138452e8408c9210050e000c3002348001866a8062a828491602e14201800d032e060e050043210280700c038023428f420f46084798226618520052080252810486618540944204a08138a0301840600e021940022580030c0402c008d0814038086422005208025060828400a48046001015040128104820432800186182604a003c6001662e1061f08260034070280044b000618080580202a008d080245001222e5c00f0a08060a2030502004300010480041400106),
  (0x70a94a54962b130e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a54964b128e6024283808080808080ff, 0x148820),
  (0x70a94a54968a530e6024283808080808080ff, 0x188820),
  (0x70a94a54968a928e6024283808080808080ff, 0x188820),
  (0x70a94a54968b118e6024283808080808080ff, 0x188820),
  (0x70a94a549709928e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a8c658a948e6024283808080808080ff, 0xf410),
  (0x70a94a8ca58a530e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a8ca58a928e6024283808080808080ff, 0x80e0010480041400106),
  (0x70b15294654a528e6024283808080808080ff, 0x6602),
  (0x70c34a34370b0e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a34558a8e1a6024283808080808080ff, 0x15240028a011508100b0040540101c5160801e0280c01c4c30103e0406061030302004300010480041400106),
  (0x70c34a34570a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a34570b0d0e6024283808080808080ff, 0x14a820),
  (0x70c34a4c65898e1a6024283808080808080ff, 0x101300407001034a3c10250c0818038a8602004300010480041400106),
  (0x70c34a4c658a8e166024283808080808080ff, 0x5430103007148a045100c004300010480041400106),
  (0x70c34a4c664b0e0e6024283808080808080ff, 0x148820),
  (0x70c34a4c668a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a4c668b0d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a4c67098e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a4c670b0b0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a6435898e1a6024283808080808080ff, 0x202660210a5e020a860207c0803c0601803894302004300010480041400106),
  (0x70c34a64364b0e0e6024283808080808080ff, 0x148820),
  (0x70c34a64368a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a64368b0d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a6455498e1a6024283808080808080ff, 0x14f800),
  (0x70c34a64558a8d166024283808080808080ff, 0xb8600)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x70c34a64564a8e0e6024283808080808080ff, 0x148820),
  (0x70c34a64564b0d0e6024283808080808080ff, 0x148820),
  (0x70c34a64568a8d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a6457098d0e6024283808080808080ff, 0x14a820),
  (0x70c34a64570a8b0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a8c658a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a8cc5498e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a8cc5898d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c35294654a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c35294658a8c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c35294a5298e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c35294a5494e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c35294a588ce0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c35294a5894d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c35294a5898c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c35294a58a4b0e6024283808080808080ff, 0x162820),
  (0x70c35294a58a8a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a34558a4e1a6024283808080808080ff, 0x1314020160088a063030500260c083018490026220180e0054c002a44044420081a020160040718f801c6c20f0220381081c0820181840c0c0818c200c602004300010480041400106),
  (0x70c54a34570a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a4c65894e1a6024283808080808080ff, 0x19c0490402c010923a0111b40835e180031c10207053b01195a0883b80000619c08040028a04023040905bc0819f800cf88047cc03f1101f88408f8825e220bc0880e042070208018c100c602004300010480041400106),
  (0x70c54a4c65898e196024283808080808080ff, 0x18381007140a4038611220804608120803884307024a0221400b000a29f1081c6c20d8e085568223e20954a28a85c0fa9001d4080ea00202d14381101c0840019140201600284402038e041025003006c2003602004300010480041400106),
  (0x70c54a4c662b0e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a4c668a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a4c67094e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a6435894e1a6024283808080808080ff, 0x6488a940288150a0042420402c0098c0100b0042480101c144453e81022bc1105e880b0a201dc000ec100540c00145020304206900750402a060060380030c080c1080263e2103c0880e042070208018c100c602004300010480041400106),
  (0x70c54a64362b0e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a64368a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a6455298e1a6024283808080808080ff, 0x844202026100293e81038d8411f104b16415ca20bc7800b3c0051e083ca009c0880e042070208060c1030602004300010480041400106),
  (0x70c54a6455494e1a6024283808080808080ff, 0x1c9800),
  (0x70c54a6455498e196024283808080808080ff, 0x33600),
  (0x70c54a64554a4e166024283808080808080ff, 0x4cc82466418d1902a1c11944c0a970103049008141080262560300c41497208f26407e2102c990574882f2e002d70014b820f480270220381081c0820183040c180818a200c502004300010480041400106),
  (0x70c54a645588ce1a6024283808080808080ff, 0xae100540c040a0aa70439c8411d5040c124015030102821004c7360071b083c0880e042070208060c1030602004300010480041400106),
  (0x70c54a64562a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a64564a4e0e6024283808080808080ff, 0x148820),
  (0x70c54a64568a4d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a645708ce0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a6457094d0e6024283808080808080ff, 0x14a820),
  (0x70c54a6457098c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a8c658a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a8cc5298e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a8cc588ce0e6024283808080808080ff, 0x1e4800),
  (0x70c54a8cc5894d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a8cc5898c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55234358a4e1a6024283808080808080ff, 0x1314020160088a06201c0131100548808884020380402c184070e054180844201510406090018801034fc800d3e00601181f1081c6c20f2e002d70014a820181820c0c0818c200c602004300010480041400106),
  (0x70c55234358a8e196024283808080808080ff, 0x2008c48061402300401181018275104e361042ac86944425600a02d14060218045420600e02190806450080580202a00508810c900805800a110080e29f0034a820181820c0c0806c2003602004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x70c55234370a4e0e6024283808080808080ff, 0x14a820),
  (0x70c55234370b0c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5524c65298e1a6024283808080808080ff, 0x18988010884010344a0225cc086c704377001a7c00fc42071b083c78008045051e083a9001d4080e242000186150a049400c004300010480041400106),
  (0x70c5524c65494e1a6024283808080808080ff, 0x2f4407e8103008c0f88409d88257220b89840004300010480041400106),
  (0x70c5524c65498e196024283808080808080ff, 0x1890480482c01a0c0402301382801c50021a1402280409200e814a1d10158837a8008632200402a00508b830465201c1838174028201141c4820ea00200d06008098014220101c752003a8101c484031b0025003006c2003602004300010480041400106),
  (0x70c5524c6588ce1a6024283808080808080ff, 0x17b001),
  (0x70c5524c65898d196024283808080808080ff, 0x1ce800),
  (0x70c5524c662a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5524c662b0d0e6024283808080808080ff, 0x1ce801),
  (0x70c5524c664a4e0e6024283808080808080ff, 0x188840),
  (0x70c5524c664b0c8e6024283808080808080ff, 0x188840),
  (0x70c5524c6708ce0e6024283808080808080ff, 0x14a820),
  (0x70c5524c67094d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5524c67098c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5525435894e1a6024283808080808080ff, 0x2b11482a14015030909224a14160209120184a00d0188920c124201180101821004a419a0b01088304900540c00988806039008c040062000c3020304400a8025110311400848408058013180201600849002038fc800fd02069f003f1081e6420f2e002d70014a820182820c140818c100c602004300010480041400106),
  (0x70c5525435898e196024283808080808080ff, 0x1c4804c04224ad044068304ea09a5d0002f800dc413ce800b74005b802295041c4840182820c140806c2003602004300010480041400106),
  (0x70c55254358a4e166024283808080808080ff, 0x22216021125c8234ba01f8840831060974120ee0035904f2e002d70016b008a541070608168a00b4104182820c140818c200c602004300010480041400106),
  (0x70c55254358a8e156024283808080808080ff, 0xb4104),
  (0x70c55254362b0e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55254368a4e0e6024283808080808080ff, 0x148820),
  (0x70c55254368b0c8e6024283808080808080ff, 0x148820),
  (0x70c5525437094e0e6024283808080808080ff, 0x14a820),
  (0x70c55254370b0a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5525455298e1a6024283808080808080ff, 0x549000a28084420081a010132ec0135620931814010d227c4035620900186394417ca0094f801d6880ef010739082bd101804507d02071b082ad105e3c0059e0028f041c4840004300010480041400106),
  (0x70c5525455494e1a6024283808080808080ff, 0x66491e04974882b84494a8e079c043ea08155080aa8084941422910c00c07004c440152400a911408a0a443050222e1c1062608000618042420402a0098c008484020380402a0040d35300189840d480200186128604a8014004300010480041400106),
  (0x70c5525455498e196024283808080808080ff, 0x302c9189018942482991003a05301048085428046002015002844c480c04c9103a05010a85008c00202600508804070d6209f8840dcc206ee002943040018608025020505f4081e24200300712860453600299042a005006c2003602004300010480041400106),
  (0x70c55254554a4e166024283808080808080ff, 0x2e0600dc200301c804500098c000c3010282481a1004c92e604363820560a001110b281874182460c06240d0802649008c002221020150a2419f408100186040a0840129f3001f88408080e383040ac500560822a005018a200c502004300010480041400106),
  (0x70c552545588ce1a6024283808080808080ff, 0xc60500805800a9800145008284010340402c0080e3780839c841bd800f3600601141f8081c6c20f2e002d70014a820004300010480041400106),
  (0x70c5525455898d196024283808080808080ff, 0x1ce800),
  (0x70c55254558a4d166024283808080808080ff, 0x1cb800),
  (0x70c55254558a8c966024283808080808080ff, 0x17b001),
  (0x70c55254558a8d156024283808080808080ff, 0x51208),
  (0x70c55254558a8e136024283808080808080ff, 0x17b001fc040fc420695040a4014004300010480041400106),
  (0x70c55254562a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55254562b0d0e6024283808080808080ff, 0x1ce801),
  (0x70c55254564a4e0e6024283808080808080ff, 0x188840),
  (0x70c55254564b0c8e6024283808080808080ff, 0x188840),
  (0x70c55254568a4d0e6024283808080808080ff, 0x148820),
  (0x70c55254568a8c8e6024283808080808080ff, 0x148820),
  (0x70c552545708ce0e6024283808080808080ff, 0x14a820),
  (0x70c5525457094d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5525457098c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55254570a4b0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55254570a8a8e6024283808080808080ff, 0x52208),
  (0x70c55254570b098e6024283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x70c5525494c94e1a6024283808080808080ff, 0x3622806101ca24115020a0a445004a22021210080e2d4031911227480a1cd0400d8846201c00a9118407289045e9004ab11001288818418042420081a020132e604353821bd800fd02069f003f1081e5c005ae00297041c8840182880c1408186100c302004300010480041400106),
  (0x70c5525495298e166024283808080808080ff, 0x1c5800),
  (0x70c5525495494e166024283808080808080ff, 0x13240018602015004c6002622021240080e383040b85005c0822a005060a2030502004300010480041400106),
  (0x70c5525495498e156024283808080808080ff, 0x688919880b0708a06201c042a100c860100a8012226240654e080708a06201c042a10101300244402038a3c10f1210158018b85005c08214d800a6410a8014182880c140806c1003602004300010480041400106),
  (0x70c552549588ce166024283808080808080ff, 0x41420402c1002a201141f8081c6c2092e824d6413cb800b5c005ac02295041c18205a2802d041060a2030502004300010480041400106),
  (0x70c5525495894d166024283808080808080ff, 0x1cb800),
  (0x70c5525495898c966024283808080808080ff, 0x1c5800),
  (0x70c5525495898d156024283808080808080ff, 0x1ce800),
  (0x70c5525495898e136024283808080808080ff, 0x4fa01fc040fc42068f0424ea0937104f3a002dd0016e008a541071210060a2030502004300010480041400106),
  (0x70c55254958a8b156024283808080808080ff, 0x100384200940600e250508100b0012224a0a10300700641804054009110080b3780839c841df000f2e00601141f8081a5c10f3a0035d0018e840e14102d140168208a4014182880c14080661003302004300010480041400106),
  (0x70c5525496298e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55254962b0b0e6024283808080808080ff, 0x1ce801),
  (0x70c5525496494e0e6024283808080808080ff, 0x188840),
  (0x70c55254964b0a8e6024283808080808080ff, 0x188840),
  (0x70c552549688ce0e6024283808080808080ff, 0x148820),
  (0x70c5525496894d0e6024283808080808080ff, 0x148820),
  (0x70c5525496898c8e6024283808080808080ff, 0x148820),
  (0x70c55254968a4b0e6024283808080808080ff, 0x148820),
  (0x70c55254968a8a8e6024283808080808080ff, 0x148820),
  (0x70c55254968b098e6024283808080808080ff, 0x148820),
  (0x70c5525497094b0e6024283808080808080ff, 0x1ce801),
  (0x70c5525497098a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528c654a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528c658a4d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528c658a8c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528ca5298e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528ca5494e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528ca588ce0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528ca5894d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528ca5898c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528ca58a4b0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528ca58a8a8e6024283808080808080ff, 0x162820),
  (0x70c5528cc5298d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528cc548ce0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528cc5494d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528cc5498c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528cc54a4b0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528cc588cd0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5528cc58a898e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55294658a4c8e6024283808080808080ff, 0x1f0080),
  (0x70c55294a5294e0e6024283808080808080ff, 0xc602),
  (0x70c55294a5894c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55294a58a4a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55294c528ce0e6024283808080808080ff, 0xc502),
  (0x70c55294c5294d0e6024283808080808080ff, 0xc602)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x70c55294c5298c8e6024283808080808080ff, 0x1e4800),
  (0x70c55294c5494c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55294c54a4a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55294c588cc8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55294c58a498e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c562a46528ce0e6024283808080808080ff, 0xc502),
  (0x70c562a465294d0e6024283808080808080ff, 0xc602),
  (0x70c562a465298c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c562a465494c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c562a4654a4a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c562a46588cc8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c562a4658a498e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c562a4c4a8cd0e6024283808080808080ff, 0xc302),
  (0x70c562a4c4c8cc8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c562a4c529898e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c562a4c588c98e6024283808080808080ff, 0x80e0010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst, b5.map Prod.fst]

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp hp
  rcases List.mem_cons.mp hl with rfl | hl; exact ok0 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok1 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok2 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok3 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok4 p hpl
  rcases List.mem_cons.mp hl with rfl | hl; exact ok5 p hpl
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
  if !((decide (p6.countP (fun m => ([70, 74, 76] : List Nat).elem m) = 1) && p6.elem 112)) then true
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
private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have ht112 : p6.elem 112 = true := hm112.mpr hch.2
  have hchild : (decide (p6.countP (fun m => ([70, 74, 76] : List Nat).elem m) = 1) && p6.elem 112) = true := by
    rw [ht112]; simp only [Bool.and_true, decide_eq_true_eq]; omega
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

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 :=
  R38Unit21Proof.solve_all
