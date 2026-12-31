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
  (0x51992a34370d192c6024283808080808080ff, 0xd840),
  (0x52952634570d192c6024283808080808080ff, 0xd840),
  (0x52992634370d192c6024283808080808080ff, 0xd840),
  (0x52992634570d192a6024283808080808080ff, 0xb840),
  (0x52992a34370d18ac6024283808080808080ff, 0xd840),
  (0x52992a34570c98ac6024283808080808080ff, 0x5000e2418086061030302004300010480041400106),
  (0x52992a34570d18aa6024283808080808080ff, 0x5000e2418086061030302004300010480041400106),
  (0x52992a34570d19296024283808080808080ff, 0x5000e2418086061030302004300010480041400106),
  (0x52a32a34570d162a6024283808080808080ff, 0xe840),
  (0x52a33234370d162a6024283808080808080ff, 0xe840),
  (0x52a33234570c962a6024283808080808080ff, 0xd840),
  (0x52a3324c668c962a6024283808080808080ff, 0xf840),
  (0x52a3324c670c96266024283808080808080ff, 0xf840),
  (0x52a3324c670d15266024283808080808080ff, 0xf840),
  (0x52a33254668c562a6024283808080808080ff, 0x44240220a0090840884804414012108020a873010004300010480041400106),
  (0x52a33254668c96296024283808080808080ff, 0xa198264c11200288207044009864c41040230cf022e980360b81b25808a0c19b490150b81c700a238019a59000028a287409433052601c1004a040e0a2c039f01808e01447003309301801823804401250b092400030c6492118007060038a594007ca04800d309280037040301e0300b309240049420018601209000a280484405d2009e14580870c062228306226c0d12e079c9000301e0280e06c28b1c0288e00669640000a28a1d020242228650b092400494250ca1612480038440c02c05f000014511f082278511382aa9610980c50a59020702a02a141934040051460f01188150174811a01c8e410470113194411c00cc2411038150150a00ba4004511012110090480030c17c20a85c0c20708800a20301e03e5000b2a00a8506021c02290980c51f01808e0144700330930184920c00c1012509001440c02c1004a412303194400e05405428188150c00385001c64d0102e88014c500a038045113018a0174800030c6d10481211101184700880102c012110090480030c50e81207208e011001c3005d2000c920040b003418c2490012110090480030cc6c1082e900038440324804424008160110500205800a216d041406c2003602004300010480041400106),
  (0x52a33254670d14a66024283808080808080ff, 0x109504058440028a21ac0d05e078012461381b1a8098cc04c0628404611002600944404a42c6c10834070094440c03848d815a414060e085070228306456103294400030c48d81034070094859c8218ac1024ac0eba011801822800e08160860038103823804820bc0c00a280104c009a4000c3140a446a4194178181212000a280104c024146360841a038048280602c012888148600104c05421034070118440502c01611016110042a80482800826001453002451500c0251102214011060a2d0227824980070207043001c102c1000c30044b0808c20601c4002910014482c823804420bc0c158400ac100542101212000a280104c0030c00413004884ea411004300010480041400106),
  (0x52a33254670d16236024283808080808080ff, 0xe840),
  (0x54a52a34370d16296024283808080808080ff, 0xe840),
  (0x54a52a34570c562a6024283808080808080ff, 0x4418012108110a008830024210041502ce0663014283811800706061030302004300010480041400106),
  (0x54a52a34570c96296024283808080808080ff, 0x112e080028a012508068300a848e8441fb0202dc008ee0043700a02e900128600984204418005108aa287102280824c4002a080b040a82804e1000145015030049423700a02610806830014420102c0250c0064900883000a21008162001512620df300259805340609e00144245068028340019100a202422012090604184009410046040a08a0e046001c181840c0c0806c2003602004300010480041400106),
  (0x54a52a34570d15296024283808080808080ff, 0x28cc18c083006828400940030c101608205052a01ce8441fa220195101a0088684c18c0830205042008c75082b2a011940280205404c2132a10360410ca01405ca0026108090500061800a21012120a0e046001c181840c0c0806a2003502004300010480041400106),
  (0x54a52a4c668c562a6024283808080808080ff, 0x44240220a0090840884804414012108020a8f110518381140070c0a2060502004300010480041400106),
  (0x54a52a4c668c96296024283808080808080ff, 0x18c820),
  (0x54a52a4c670c56266024283808080808080ff, 0x885004418012108110a008830024210041331f0030f841c6c10d4c8244ce065300c18381140070c0a2060502004300010480041400106),
  (0x54a52a4c670c96256024283808080808080ff, 0xc07808c228bc04c5c826626074e0180242251807329040049420190c0220c0024842f4418bc0480c8622741208830ca41002f100024840205887c20ccc82460e045001c3028818140806c1003602004300010480041400106),
  (0x54a52a4c670d14a66024283808080808080ff, 0x56086560030b0419500818381140070c0a2060502004300010480041400106),
  (0x54a52a4c670d15256024283808080808080ff, 0xf218101b8240630b0904831b03f80c0652200801281038202d10000c30040a805a4002d0400186040904b08c34a4224818c00909002544ca4203a904320110006180092141032320110f218182064640220207050f84149c82b5a012630860370498861e5210000618012420102a4c4c0d653020370418cc1fc06000061810382ca440652010409041008c6b0828081500b0841f841ca410652080110a00030c0092100815011060f210518381140070c0a2060502004300010480041400106),
  (0x54a52a4c670d16236024283808080808080ff, 0xe840),
  (0x54a53254368c562a6024283808080808080ff, 0x8848044140121081109008828024210041502ae06630182838118007060a0830502004300010480041400106),
  (0x54a53254368c96296024283808080808080ff, 0x18c820),
  (0x54a53254370c56266024283808080808080ff, 0x4842024110220c31b043632090ab81fac002d6010630182838118007060a0830502004300010480041400106),
  (0x54a53254370c96256024283808080808080ff, 0x48440241202310ad482362219a500c00c86011060012420242201209017880012420102c43e104a0e046001c182820c140806c1003602004300010480041400106),
  (0x54a53254370d14a66024283808080808080ff, 0x5300a100148200948245002a1080b0880030c080c14002a009050006180122100910802099f9001f8840fb40039b001858202838118007060a0830502004300010480041400106),
  (0x54a53254370d15256024283808080808080ff, 0x484610c045020304908c21808a1002600061840682080c1080250d682351603a290c23e104dc823ee0007700801610811060006180092154580f090484f84127a20800c3002484020542838118007060a0830502004300010480041400106),
  (0x54a53254370d16236024283808080808080ff, 0xe840),
  (0x54a53254664c56296024283808080808080ff, 0x1f0080),
  (0x54a53254670c54a66024283808080808080ff, 0xe840),
  (0x54a53254670c55256024283808080808080ff, 0x1f0080),
  (0x54a53254670c94a56024283808080808080ff, 0x3602),
  (0x54a53254964c56266024283808080808080ff, 0x3000e14180860a2030502004300010480041400106),
  (0x54a53254968c94a66024283808080808080ff, 0xd840),
  (0x54a53254968c95256024283808080808080ff, 0x18c820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x54a53254970c93256024283808080808080ff, 0xc003850602182880c14080661003302004300010480041400106),
  (0x54a54654668b15296024283808080808080ff, 0x300e01580806a2003502004300010480041400106),
  (0x54a54654670b14a66024283808080808080ff, 0xa0034a0111640031802440c0380521802a1080c8300030c0082600145002684088300122120e30f200194028205218100288c0a4401342a0114102308801442009486d04836030190500a842710a130048b2001940228a01110320a01508408850044184568245f0820641801221010160c4e063500c01b810140700cc2006602004300010480041400106),
  (0x54a54654670b15256024283808080808080ff, 0xa0034600912800d080144ae4115500a24e10dc0a04d0302600c1640213200188b8435001a0d8110006184b50325c21d008a018071402220fc20814860110600124229c21d008a00a430088300028a008150006180254200921010160a2e063601401b810180700ac1005602004300010480041400106),
  (0x54a54664a62b15266024283808080808080ff, 0x1000a82005152288019c2181888d80440416092502800618a014160603180304800a42005132248015a2181884d8042081a0a490318180ca01410cc210006198188886d04acc4161ac069b103a4381e9602167008a380c6808a5318086c029606101800e58180b0301833084001866062221b412b310586b01a6c40e90e07a580859c0228e03298c0436014b03080c0072c0c058180c1b8400d42206ca203071049c82cd60206c0303001c6828134144190e0760218652814920606c030d05101800e34140b03019402820030c521c0da02294c6024940a0d8052c0c203001cb0301001862805058180c600c1001453e2102048380300e0dc20005068370804801a3006086003810582800540120e0050680182c200517c420400c3001342a80e1a400d28045002542a01110120e0050680182c0102a004d08080b148703a49817c060360120006180028a041609250298180c600c108026229038350881b00c0c0071a0904006181034149206000a2820098600c1606032805040134270161c800e18024804642600910120e0050680182c0202c004d08040a8c8703649817c0a0360120006181004c00145040d0524818600c1606032805040030c0804a0041301108437010004300010480041400106),
  (0x54a54664a64b14a66024283808080808080ff, 0xb4a20880c4c00163004910014820682600911c9447e2103991059001c0190600209800514600c167401313009402822d0c16260233b001b5080f80c001906000a2810582da80467401360120c01821004c000c313228a01342c4c2034140860039e0a81f81406c024000618200981034408026085905200380320c00413000a2999105600c167401313009402820804a004130048858982001b810140700cc2006602004300010480041400106),
  (0x54a54664a64b15256024283808080808080ff, 0x4b20aa6811120068c01a030318120708112849a014600c16220a180340606304446034160081184c01821034104161020b04200980018649682004a840051431e01b68413200389003460092300488112440a0343031150088a80450606229001c50088811088088240290c004908c3c04088440028a008150006180254200921010160c2e063601401b810180700ac1005602004300010480041400106),
  (0x54a54664a70a93256024283808080808080ff, 0x13540e80511402821034100c830d2c041e1150028a3006093c20ac01820804a7e8007f01023e41130b81ef80017c0203601402b810180700661003302004300010480041400106),
  (0x58a94a54662b14a66024283808080808080ff, 0x1f0080),
  (0x58a94a54664b14a56024283808080808080ff, 0x3602),
  (0x58a94a54668a94a56024283808080808080ff, 0x3602),
  (0x58a94a54668b14a36024283808080808080ff, 0x3502),
  (0x61a33254668c951c6024283808080808080ff, 0x1109008828c04416022082011980822024220040e0040a8048241b882f64804b6413b61016c904cd84141f0800f820004300010480041400106),
  (0x61a33254670d190e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a52a34370d161c6024283808080808080ff, 0xd820),
  (0x61a52a34570c961c6024283808080808080ff, 0x2982840c05402422400308040b0cc0248045144090980160048448006100816002071f4101760828c08304011810288f80c0f90416b0a071260228381180070606103030205c2002e080170200b018004300010480041400106),
  (0x61a52a34570d151c6024283808080808080ff, 0xd820),
  (0x61a52a34570d161a6024283808080808080ff, 0xe840),
  (0x61a53234370c961c6024283808080808080ff, 0xe1018ec041d09822b09063010c080c1384063b01075828301f0465240284c103010c2004c00145080d04101821004618c867282094260228381180070606083030205c2002e080170200b018004300010480041400106),
  (0x61a53234370d151c6024283808080808080ff, 0xd820),
  (0x61a53234370d161a6024283808080808080ff, 0xe840),
  (0x61a53234570c951c6024283808080808080ff, 0xe840),
  (0x61a53234570c961a6024283808080808080ff, 0xd820),
  (0x61a53234570d151a6024283808080808080ff, 0x3000e141808606103030205c2002e080170200b014004300010480041400106),
  (0x61a5324c668c951c6024283808080808080ff, 0xb01c060260300b0114440030cc2481012093090440f8083020c38d044b641396105da081ec0c0dbe0009f8006d80448940860e040f84007c10140070c0c2060602004300010480041400106),
  (0x61a5324c668c961a6024283808080808080ff, 0x162600),
  (0x61a5324c670c931c6024283808080808080ff, 0xe94113020c01c072194865320dda081a3608d96029b0303c2481612089ae00804824010263440331f0038e841cb082448c0860e040f84007c10140070c0c2060602004300010480041400106),
  (0x61a5324c670c96166024283808080808080ff, 0x162600),
  (0x61a5324c670d131a6024283808080808080ff, 0x4a2204428012120020680204c6080e63e005d6022e94116780832c053ac4038e841ab104b4c415be000cf8006b802448c0860e040f84007c10140070c0c2060602004300010480041400106),
  (0x61a5324c670d15166024283808080808080ff, 0x885004418012888ae412d3105d8181b7c0019f0005700c912810c1c081f0800f82048806140070c0c2060602004300010480041400106),
  (0x61a5324c670d190e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a53254664c561c6024283808080808080ff, 0x81c01208811049b8105c648063210319040f1080004300010480041400106),
  (0x61a53254668c551c6024283808080808080ff, 0x884804414012088040a808848024110040e16620af1004c7c00fc8407e41038e84147c10ec8415f6000f1080004300010480041400106),
  (0x61a53254668c561a6024283808080808080ff, 0x4414012088040b00884804414012088020695a209a13013c4201e2008a1014004300010480041400106),
  (0x61a53254668c949c6024283808080808080ff, 0x1426023000e0c007244a04f1080004300010480041400106),
  (0x61a53254668c96196024283808080808080ff, 0x14ba003000e0c00734b20127803d2881495409e820b41703d2c80040e08e01086001c2800e52e800006198f801b1b00c7a1076a2030f84104414012090028618d821b1a08d688276820b4b600004300010480041400106),
  (0x61a53254670d119c6024283808080808080ff, 0xd820),
  (0x61a53254670d129a6024283808080808080ff, 0x509809e2008a1014004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x61a53254670d13196024283808080808080ff, 0x28ac04968040028a0300e0e01106001cd9480e5a402246049600c02521686409400680061890e810c0073bc003ed001e6c00fc4207d21038f801f4a00f58807e4203f2081c74208220c00905001430c6c10da5046ac413b2105004300010480041400106),
  (0x61a53254670d16136024283808080808080ff, 0xe840),
  (0x61a53254670d188e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a54654668b151c6024283808080808080ff, 0x4894418024940842a0411010160040a9000c2200512c42116620b1d209a0421502088080b001038f9080fc06076420b48a0206c200360801b0100d018004300010480041400106),
  (0x61a54654670d160e6024283808080808080ff, 0xe840),
  (0x61a54664664b151c6024283808080808080ff, 0x954000a28c0124a0421010160040a80464830a18490920c2c21408420202c0040e3b420208824cd082f22403910400f840004300010480041400106),
  (0x61a54664668b151a6024283808080808080ff, 0x68920c00c308109410341001452d0c05246021800e560c093620a0030c600c126c415803041008c7c804bec0047a4123f0089f800fe0806f84033e201fc040cf08257e0000f840004300010480041400106),
  (0x61a54664670a931c6024283808080808080ff, 0x22a80014518024940842a0411022140080a809818a0421300491802440204c0081c21e414006196860230b0103e0116e0098f801cb480e3a4076c2038e841cb082afc0015f0000f840004300010480041400106),
  (0x61a54664670b131a6024283808080808080ff, 0x80061502208110a020098800610402306e4123102c1800e49114000a28c0124a0421502088110a0040580081a0081326c4100f840004300010480041400106),
  (0x61a54664670b15166024283808080808080ff, 0xa630102a110118440f0180232101807004a842f4119a90480145381205246082898450210a810440030c600910220c0080b1885420018602a110118440f0180631800186008c840601c012a10bd0472620a00514e048150210a81044c012204418008150020592e411689803444101f0809100c004300010480041400106),
  (0x61a54664670c960e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a54664670d150e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a94a54662b151c6024283808080808080ff, 0xb030088220202c0081500b030088220202c0040e2e420af1080004300010480041400106),
  (0x61a94a54664b149c6024283808080808080ff, 0xa541912a0ec68c0e04904205900320c429c0eb06040030c081c11e4417b0204b100c080467e02056a413781057e8002f4021e20103001c912813c42000cc2006602004300010480041400106),
  (0x61a94a54668a949c6024283808080808080ff, 0x126500),
  (0x61a94a54668b149a6024283808080808080ff, 0x338413037033e8021c4c1000618d0282680440402301a039d8202681810c007244a04f1080788021840500cc2006602004300010480041400106),
  (0x61a94a54668b15196024283808080808080ff, 0xf408006180e8140601c560908c006836044912810044d000a28025420300e01190880149000c280061040230040a80205480061407209a0110c002c280160018634b0060601c912810c00731f0034f8018f420dcc4064ea030f841044140050c39304327411ce104dc84171b40163500004300010480041400106),
  (0x61a94a54670a531c6024283808080808080ff, 0x8006110029011060005140222100813002070d00a0f90408bd04566413721057d8003ae0019704112302788040c007248a04f1080004300010480041400106),
  (0x61a94a54670a929c6024283808080808080ff, 0xb1800186004484010382005240030a001841008c00186008908080a974105922810c007224604f1080004300010480041400106),
  (0x61a94a54670b119c6024283808080808080ff, 0x912810c007224604f108006c200360801b0200d018004300010480041400106),
  (0x61a94a54670b129a6024283808080808080ff, 0x52a10d7a02182a020310c0220c00448401034c1381801450680a80621860191240ca0006192054207620008908080b196209c74200c007224604f1080788021840500cc1006602004300010480041400106),
  (0x61a94a54670b13196024283808080808080ff, 0x240a85000c2680423000b1200580204cdf000f360046003996a01c6d006b6007e2103e9081c7c00eb50076c403f2101f9040e3a1041106001430e4c10cb50472c41372105004300010480041400106),
  (0x61a94a54670b14966024283808080808080ff, 0x2154009940040b0080b116a411288ee4a80d22610005140018644ac0e24e040a4300202c00910b2b4032e4115a904a56827a1404088301800e489409a2100d1020488061440300cc2006602004300010480041400106),
  (0x61a94a54670b15156024283808080808080ff, 0x40054000c3208d04205820028a506c0a6ca0005e020300e489409a2600513027800a0c00732b4038da00680423000b12005981a02800614892086003910342489840095080061902582881a10c007040b202058200186411a0808c840601c680502002a20018420094a9421b000b120059d18020028a546408a26043001c91281244c20022580030c012a101807008c84040580030c7360041106001228e4c10cb90472a41372105004300010480041400106),
  (0x61a94a54670c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a94a54670d148e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a94a64a62a931c6024283808080808080ff, 0x20700882227c0293c414ee0094f80137c009de002ec2035e101a7480fc82069d082cb821ab082bdc001e2100a1018004300010480041400106),
  (0x61a94a64a62b15166024283808080808080ff, 0x1000c200c2608026200184100940442101e12007038c10240300e00a0d01104404058008160081526c820f1080004300010480041400106),
  (0x61a94a64a64a531c6024283808080808080ff, 0x1246021800e451409e2100a1018004300010480041400106),
  (0x61a94a64a64a929c6024283808080808080ff, 0x16300030c00890802071000c27804260a108110480030c01121010152b8209145021800e489809e2100a1018004300010480041400106),
  (0x61a94a64a64b119c6024283808080808080ff, 0x20018404058a542052841142c04100940680e52840a48c04f10081800e449409e2100a1018004300010480041400106),
  (0x61a94a64a64b129a6024283808080808080ff, 0x126600),
  (0x61a94a64a64b13196024283808080808080ff, 0x15b101f9040fc42071d08336600044120050c39304335411d3104d684174ac00ca820004300010480041400106),
  (0x61a94a64a64b14966024283808080808080ff, 0x126600),
  (0x61a94a64a64b15156024283808080808080ff, 0x1b4241923202400f140070c002cf0c01d8e00e42e060030cd2d004918086003912502ad48003a120140698c8430018660290b1d08201438c6c208119081d0315a9009b300168050140698c8430018660290b1d0838d8410028a011908040a905703892810c007248c040601ce6c00e9580002451a5208044125684139304136410004300010480041400106),
  (0x61a94a64a64c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x61a94a64a68c948e6024283808080808080ff, 0xcc820),
  (0x61a94a64a709919c6024283808080808080ff, 0xfd000),
  (0x61a94a64a70a53166024283808080808080ff, 0xfb000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x61a94a64a70a92966024283808080808080ff, 0x1000c20202a004c90026440224860814081a20006198a602ac28100145020b043d4113880a040253f01033c4113a882bf4000fa00914502788020c007244c04f1080004300010480041400106),
  (0x61a94a64a70a93156024283808080808080ff, 0x1cb801),
  (0x61a94a64a70c530e6024283808080808080ff, 0xfb000),
  (0x61a94a64a70c928e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a52a34570c561c6024283808080808080ff, 0x81c012088170200b018004300010480041400106),
  (0x62a52a34570d149c6024283808080808080ff, 0xd820),
  (0x62a53234370c561c6024283808080808080ff, 0x81c012088170200b018004300010480041400106),
  (0x62a53234370d149c6024283808080808080ff, 0xd820),
  (0x62a53234570c551c6024283808080808080ff, 0x3000e1418086061030302004300010480041400106),
  (0x62a53234570c949c6024283808080808080ff, 0x3000e1418086061030302004300010480041400106),
  (0x62a53234570d149a6024283808080808080ff, 0x3000e1418086061030302004300010480041400106),
  (0x62a5324c664c561c6024283808080808080ff, 0x207004822c4402140070c0c2060602004300010480041400106),
  (0x62a5324c668c551c6024283808080808080ff, 0x7d800ec8417b6001da00418381140070c0c2060602004300010480041400106),
  (0x62a5324c668c949c6024283808080808080ff, 0x5701000c302011800514081c108120a380900492200186022888110900162800b11009140048a11c048ca00621228011090010383020c081208801319c800ce0020c1c0b0908184820c2402140070c0c2060602004300010480041400106),
  (0x62a5324c670c531c6024283808080808080ff, 0x22140090458082402411008130020718f801c7420a3e087a420a3070289006140070c0c2060602004300010480041400106),
  (0x62a5324c670c929c6024283808080808080ff, 0x15110221400d290903228a42400f82328019b4105c244008120be010a32b0310791800c3220098b0a2331f0002b1218203808c4205e2000f80800a28e941174818bcc8040544408850011240040e0e64126b60035a080c1c0b0908184820c2402140070c0c2060602004300010480041400106),
  (0x62a5324c670d119c6024283808080808080ff, 0xd820),
  (0x62a5324c670d129a6024283808080808080ff, 0x2511022140090900224803421736003aa0098982018381140070c0c2060602004300010480041400106),
  (0x62a5324c670d13196024283808080808080ff, 0x9c10cb40061a1032c0083070289006140070c0c2060602004300010480041400106),
  (0x62a5324c670d188e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a53254668c549c6024283808080808080ff, 0x2212011050048420122103e1001f04007602004300010480041400106),
  (0x62a53254670d12996024283808080808080ff, 0xb4180601c0058a0180b180982c04502400b0a0038800a4102c10c007020705948042800e101a2080d0580884c04120014529d082c5a21ca42004ec0c86e07d8880ca440001453290086001c1800e6a2200801300c03800a180260881b44003e020352003c060180b00c03804e1002700800c314ac4166c10ea208047a0643703f24406a220000619a88042800e0c00732910180982c0460480150c0039000c4081c10c007040b05948802800e101a4080d0580884c0422000c3080130076020030c012888180b009822011240050880d0840c0380462101a10802470088300030c00890802860088500602c026088094440245804428012120044900061800a110120a01f0800f820004300010480041400106),
  (0x62a54654668b149c6024283808080808080ff, 0x16280202c00914020118400a20018618148962018cb82105c11009108080b001038f80c0fc04140f8200fa0007b0003c8201b0800d82006c040340600cc2006602004300010480041400106),
  (0x62a54664662b151c6024283808080808080ff, 0xb030088220202c0081500b030088220202c0040e391201c8820004300010480041400106),
  (0x62a54664664b149c6024283808080808080ff, 0xb14010160048a134048880260d5824c4e06616029a0061858200f480058300018601606000a2802c2203124009108080b00103833b007224039020988840c44106220100cc2006602004300010480041400106),
  (0x62a54664668a949c6024283808080808080ff, 0x180244400a20081c6f04040c8299c1050018630060b3820ac0182080463f4005f24027b201fc0409e48247a413bd0005e8041ad8000ca2006502004300010480041400106),
  (0x62a54664668b149a6024283808080808080ff, 0x1f9001),
  (0x62a54664668b15196024283808080808080ff, 0x51320c11050a003c00a117684064e82364491d024a951a0c40d200030c081c10bc8254603bd81021780c89d066b84065d20322b819b4823e010b3200c9904210520820119f8081d9082ef800000a280d602dd0024d80106003861602004300010480041400106),
  (0x62a54664670a531c6024283808080808080ff, 0x14092248016300490120b00c8420212c00813000c30503225880c30048802c500061801026001450110a004450a3421f4841224604067025580c2c4063810440c842c0412001450088840204c0081c1b5800da8211200c004300010480041400106),
  (0x62a54664670a929c6024283808080808080ff, 0xb180018600448401038281912400b162030616100030c00a888110a1528429a024284070054440163004418244070c2c40016224819230048802070ad41179900b40c1000618022420202a0dc824de8027360117a089cc824d6c018c840004300010480041400106),
  (0x62a54664670b119c6024283808080808080ff, 0x281912400b162030c012200186008508080b0046480461145a1152c21a9604dd680805a90cda821c81300112650848a244851004c2952145a117010499080c046110018623d082527035880c30048804284040580081c00145385201c210406c200360801b0200d018004300010480041400106),
  (0x62a54664670b129a6024283808080808080ff, 0x12843ac0122064240300e0006186a2229b3004d910228a898980401511448511620600ec400028a18188b010883001c0310c0220c00448401034b5201c5007005444064508a00e5a900e6cc000051430311602110020687660106414032060006186a602c4c020c0070a4e060ec4001121010163f2003d1901e4c807a6007e2203f1081e8882e260800cc1006602004300010480041400106),
  (0x62a54664670b13196024283808080808080ff, 0x3d002a6d41089181017808c2c20aa01ce948070240a83a040c8480601c008130024700464260a812400b002470046420202c43b106246086161006b080018600061805e0204e2002708000a29ba0045001e702409d30420464200a1802608b25008c150248016001450a06440d41804a2802608808c84088500202c00508811061b21051b0060c0070c2c051200c004300010480041400106),
  (0x62a54664670b14966024283808080808080ff, 0xa26040d01c075200c0070148600a84204418009108110a0088301800e02a10b01088c01220320c0091080205804058fc800f26407a3201e9801f8880fc420793042d1300688822440300cc2006602004300010480041400106),
  (0x62a54664670b15156024283808080808080ff, 0x1858086003851302004300010480041400106),
  (0x62a54664670c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a54664670d148e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a92a34370c561c6024283808080808080ff, 0x81c012088170200b018004300010480041400106),
  (0x62a92a34370d149c6024283808080808080ff, 0xd820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62a92a34370d16196024283808080808080ff, 0xe840),
  (0x62a92a34570c551c6024283808080808080ff, 0x4428012088040a808850044180120880207050702a100a1800706061030302004300010480041400106),
  (0x62a92a34570c561a6024283808080808080ff, 0x18f801),
  (0x62a92a34570c949c6024283808080808080ff, 0x58a0020700a422c6c10594050b68077218005a0c16940fd0121d808325a0ad0941142038e1090f80c0e3a10522c103020c0028a10025000c304058208141240288180680a4300602a026120092440162204c14026061a31064b415a128263a10400a28ed0209002602d06080b040984801611001450092440982804c0c74220cda0294250248b015b0417da001ec0044811124028921491400548958184bc0fa1107a48400028a69011122c1000618a1281480130110a00a84227a08b84242091800051408a5100588942038900a2024220120906041810282100462cc826cc20bed0007681002e82013090cd820f600202d060148600a842044180091080207002450283811800706061030302004300010480041400106),
  (0x62a92a34570c96196024283808080808080ff, 0x80b040061801321040a09001500482404c110220c0028612201c800e10c083000a28400940030c10160820504800a80102c7d80071f003f208147c10fb80039d0018e840283811800706061030302004300010480041400106),
  (0x62a92a34570d149a6024283808080808080ff, 0x948404a220601c0018635a011e900401e8102b102930080b414052185094081106001034a480a50e40a400980c05800a91022140048a00a842e6c0052e4029202942142054210120a000c30024420242463e0061f0838d820283811800706061030302004300010480041400106),
  (0x62a92a34570d15196024283808080808080ff, 0xa84c18c083000a28400940030c101608205046a41501e813a8053a1107e8880a544054260c6041810282100465a8416950080603c05a81025108118840c0380252100186348051425040028a245809400580883000a180260899b0434a840a54200120a00909050702a100a1800706061030302004300010480041400106),
  (0x62a92a4c664c561c6024283808080808080ff, 0xfb00159904f6c001b6010a760018381140070c0a2060502004300010480041400106),
  (0x62a92a4c668c551c6024283808080808080ff, 0x11090088280241100815011090048220081c589402c420830702a100a140070c0a2060502004300010480041400106),
  (0x62a92a4c668c561a6024283808080808080ff, 0x18f801),
  (0x62a92a4c668c949c6024283808080808080ff, 0x2d843301116218002422344031a211003e103020a000c302011800618081c108120ac412002c22880640040e1111408dc21824600058a002070006188802600b08811090024500122118f044048a11c04468806000c3015c0409c2205e082222800584404844024121810504090440094ce400632103190416250018381140070c0a2060502004300010480041400106),
  (0x62a92a4c668c96196024283808080808080ff, 0xa112002a0006181008c0030c040e08409040b608444500018610015008828a90061810504090440094fb000e3e007e41028f821ef000672003190818c82018381140070c0a2060502004300010480041400106),
  (0x62a92a4c670c531c6024283808080808080ff, 0x4428012088110a00883002411008130020718f801c7420a3e085a64123070289006140070c0a2060502004300010480041400106),
  (0x62a92a4c670c56166024283808080808080ff, 0x18f801),
  (0x62a92a4c670c929c6024283808080808080ff, 0x530141a20500b4500081c55043400618cd01858511981050178800b450010a6000c30120b0a12220081c5001500908802248024a143a505d28229d820ca41045a5032d200f12206881400890a980a14c014ca410012488110a008830c7c00e3a1051f042b320918381140070c0a2060502004300010480041400106),
  (0x62a92a4c670c96156024283808080808080ff, 0x1103420030c25e02411884ab410e7008338060092840883049d048c6c0c03484088300030c08120900150012280102c35c0252e413d6008f7000e3e007e41028f82159904f780039d0018e84018381140070c0a2060502004300010480041400106),
  (0x62a92a4c670d119c6024283808080808080ff, 0xd820),
  (0x62a92a4c670d129a6024283808080808080ff, 0xa602602308809090022480311401888805445f2081c7c00ba40c6a320b32903cec0000186224604088300081a7a4045d2823f1101f8840e3a106e220b8d82018381140070c0a2060502004300010480041400106),
  (0x62a92a4c670d13196024283808080808080ff, 0x4e0865a0030d0803070289006140070c0a2060502004300010480041400106),
  (0x62a92a4c670d14966024283808080808080ff, 0x32b00008830488140120a002059858200030c654022c4a003070248806140070c0a2060502004300010480041400106),
  (0x62a92a4c670d15156024283808080808080ff, 0x1103420030c548032252871e840ca4200220c3281100c05804621440320110a004848800e1000c302011800618081c10812099a06262450ca420285809226059480418d818168200948401a42044184520900287008c42ca4202840e142c0491302ca4020c6c0c1807004a4200d210220c00905001228009114c4c0d001500dc20ca404285809226059400cca04402214244285220c2a900600186040904400940102a589402c420830702a100a140070c0a2060502004300010480041400106),
  (0x62a92a4c670d16136024283808080808080ff, 0xe840),
  (0x62a92a4c670d188e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a93254364c561c6024283808080808080ff, 0x7030048220081c0081631d0828f8217190498d06460229b810563b0031c82238208507026080c18007060a0830502004300010480041400106),
  (0x62a93254368c551c6024283808080808080ff, 0x132104),
  (0x62a93254368c561a6024283808080808080ff, 0x18f801),
  (0x62a93254368c949c6024283808080808080ff, 0x8025080d0410182f804480f840a5c061670305f00000c300da040b610034a8012508120b05a60305e10000c3015c040c04ca7420c4051060229b410569301b2608011090c160860b01012110048a18c840c64104c940264208507026080c18007060a0830502004300010480041400106),
  (0x62a93254368c96196024283808080808080ff, 0x291886c003800e210300b00928401c420102c6d0415c780263c1131b0880186394413ce800f5004000c3197400ca808024120050c2c40318f80147c10b2c823190818c8202838118007060a0830502004300010480041400106),
  (0x62a93254370c531c6024283808080808080ff, 0x1038024110221431d0828f82171904fac001d6010507026080c18007060a0830502004300010480041400106),
  (0x62a93254370c56166024283808080808080ff, 0x1eb000),
  (0x62a93254370c929c6024283808080808080ff, 0x40e009244c98089600a02f00ba5006006180018614b80d930400bc4064c10012110090499e801c7c008221431d0828f8211808a6d0415a4c06507026080c18007060a0830502004300010480041400106),
  (0x62a93254370c96156024283808080808080ff, 0x6500c02310811061ae004046210099080245002058da08282f10197800c8828024a1030150110a0020586500c4b0110118440484400186004888090498f80147c10fb80035d0018e8402838118007060a0830502004300010480041400106),
  (0x62a93254370d119c6024283808080808080ff, 0xd820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x62a93254370d129a6024283808080808080ff, 0x1a50c402069200540311100186009444088500112401a10b9c01208c220030c0221400d08406222025110121200449004828fc800fc82071f003f1081c7420fb40039b0018d8202838118007060a0830502004300010480041400106),
  (0x62a93254370d13196024283808080808080ff, 0x140078098227500c3c4a030d008c128235a08901a0a201840c058001862002a01807055603789046aa0119a41111d02d500664a4100bc058680460b013a80619805009c4004e1002704013804006181808a04060814078800a804e1002704013804006182004c000c3080d04101821004a13912705049aa00cc3402026088090900204c0030c00508809051fa001f9040fb80039d001868402838118007060a0830502004300010480041400106),
  (0x62a93254370d14966024283808080808080ff, 0x7c40279a01004848e68043840a2400a802c2204428009140148600a422008167e4007e2103ed000e6c0061608264a01321042838118007060a0830502004300010480041400106),
  (0x62a93254370d15156024283808080808080ff, 0x132104),
  (0x62a93254370d16136024283808080808080ff, 0xe840),
  (0x62a93254370d188e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a93254664c549c6024283808080808080ff, 0x44220220900904402450044220220900904401038788403c40200ec04c1018004300010480041400106),
  (0x62a93254664c56196024283808080808080ff, 0x884404412012088028448f8219d082fe800000a28c1602dd0025c8202e400807602004300010480041400106),
  (0x62a93254668c94996024283808080808080ff, 0x1228009108048840143000a11672003190818c820004300010480041400106),
  (0x62a93254670c519c6024283808080808080ff, 0x88500241102214011060048220081c3c4201e2010c1018004300010480041400106),
  (0x62a93254670c529a6024283808080808080ff, 0x4428012088110a008830024110040d3e41038f801c7420e36087f2000f1080004300010480041400106),
  (0x62a93254670c53196024283808080808080ff, 0xd820),
  (0x62a93254670c92996024283808080808080ff, 0x12905008c4204c11030153280181790360b0830486000c300030c09d8184dc0f29040094508b4a065a401a64079400c0bc81b0584182430006180018604ec0c26e079482004a2845a5032d200d3203ca00605cc0c0061813b0309b81fc220329040094508b4a03058418243196900824600018602070443a820122c304a22003859400c024a16d041597400c3a0201f01040e08128a0800a80030c081608600387009067c0090dc0ca00388d02d05a0c6500301a2480030c0602a0251401304404922044280220c11a05a0b418ca006034490006180c05404a28026088092440885000a110050c215982103821800e08160818068406902034142b306091801008c876209a58455b0432c024f9040e50030024709002c65e00412300c0038103821800e08160900150006180018600f8081388009c2004e0802700800a28179030602a025142242880214ccb480652080180a8049220122c02214011060307027481880916000c30c88286440c304888c0e045001c800623c02822428996104609111800715b0433610596022026088090880051400a1101209100545048c02034808025000a2803e0200186081608801306961111b81a9608c00c30a522396022030150128a0098220442801211004490014220112163e0071d0828f821004300010480041400106),
  (0x62a93254670c94956024283808080808080ff, 0x44b0800a808046001860180680e4148246048941204b0594808ca440000c3040b08700883000e001860207043001c102c100896100150006180601a0390520918020582380481400706003805b020601a4b01100349005b020601a4b01101549001a4805a0c0050e0d682303b03910c103905101191100c8102c11c0240a00383001cca40414007182c051004cc2424650033211100061802d813048622b204ac01cca00674220fe1100700883000e0c007244a04049224a41418007040b040061802d81040e0880d200061802d81040e08006189d821ca41005e40ce0120400989600a6522004012802258400540300d01c829048c03804404023158039d0883a84c1bc4823e11012c014ca4401c0220c0038103821800e08160b2908030704102c230580922604b420d21b81bc4823e1101948803000e040e0860038205822004c0018600061803e026402c3000e12005805b020112c2400b0006198e8414ec10ed04172808895822ca41005e40f291003001c102c1412300e01219484060b04480150028700061891281440d10c0e091004c283821c0210c00385001c21b81f2220e20099000c4102c11c0240a00383001c489813000e0006180b602046110301501d2812250260b0403a50122604700843000e14007182c05948408802652a20e400a86001c1800e08161040b04800a80112c001863911069404c60b0400186244a052218282460440130a0039000c4102c10c007020704022584005400186020705700c0910a248940a443052005435a0190dc0c03491e888082460081608e01205001c1800e040e09911800524c088d1141c08a0c199484060b04256821e0140103822004c65208027607c88834a02648860982c111004c2800e081608600381038238048652020a0038c1602074a0612121226059400c8802600186204b04800a80112c001860207043001c910c112e208c0038103821800e48860880131b410585c41e5003122419ea08191282652203f01002009418382000c3016c0408c220602a012488150848d8291800e244c09824318d82135308cb2102580492c0140602a2520a06003922502c24243048611b2432e900074a02360a416c040592805211023088180a80a8420249100896000c300a43078050180070207043001c102c108025200385908a0881a1440130c00385001c780500402326c20b2c014910a2038510006180c0340521802a1080928408830044283c0280c0038103821800e08160840129001c2c8450440d0a200986001c2800e3c028020119361059600a4885101c2880030c0601a0290c0150840494204418009108048a0c16025a10690dc0c0a498f1208f8440652200c0038103821800e08160a091800c0347805014007220099225029108a03845018069048c00112c2002a0e01104009844e50652100170900b24888026008960879040524c789047c22032910070088203411800706003820582080464b011000c300030c01f0102b080158800ac10056010014500b6040c0340521800690811060205848246032016180070913024801605e40ce012040098824600802501486004922024a12360a460038913026090c636084d4c232c840960124b005009244022580601a2360a460038913026090c636084d4c232c840960124b00500924402258044280220c000c300a84202412001450048840484401f0100145000618205821800e65220209140800a8824603201618007091302ca0064896000da046001c0112c08164040b040061802d81040e080928405b020030c00145007c041038200d21000c311b05240098ca44000f80800a280030c102c10c007329101048a040054412300e0120200940601a0290c01508408830024120091080245001222004300010480041400106),
  (0x62a93254964c531c6024283808080808080ff, 0x3000e14180860a2030502004300010480041400106),
  (0x62a93254964c56166024283808080808080ff, 0x18f801),
  (0x62a93254968c919c6024283808080808080ff, 0x3000e14180860a2030502004300010480041400106),
  (0x62a93254968c929a6024283808080808080ff, 0x3000e14180860a2030502004300010480041400106),
  (0x62a93254968c93196024283808080808080ff, 0xe840),
  (0x62a93254968c988e6024283808080808080ff, 0x71410),
  (0x62a93254970c53166024283808080808080ff, 0x1eb000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x62a93254970c92966024283808080808080ff, 0x18f801),
  (0x62a93254970c93156024283808080808080ff, 0x3000e14180860a2030502004300010480041400106),
  (0x62a94654662b151c6024283808080808080ff, 0x1606011044040580102a01606011044040580081c03580a6c00922014004300010480041400106),
  (0x62a94654664b149c6024283808080808080ff, 0xc022260141100288970464352360a1109d05644a0800514016115a8482200983001c3029148851000a2802c2204422000c3011048cb82103a183008880c490024420202c0040e1fa003f8101bd080fe0206f020b3c105de8006f00100cc2006602004300010480041400106),
  (0x62a94654668a949c6024283808080808080ff, 0x140c8922038c162060111005888080a8400a2302914d00322019140922a1541e2209330019d828060141000c30801441008c044240040e3b240227c11316814d003011090006180202a009109b241326500930824900500ca2006502004300010480041400106),
  (0x62a94654668b149a6024283808080808080ff, 0x20051400310020692701513a0ae3e0069f003f1101b9880fc42061f083c9821b8882cd44177a0019d800da80258d4000cc2006602004300010480041400106),
  (0x62a94654668b15196024283808080808080ff, 0xa003c6011100a0d00061941d02912824c80321d0860cc425e104c7a1026c08005e026011400710802470088280030c01190802861409420091c0081500061827c119128209d066e420b4c8439900643a10c1ac04a9229645100348a180450046421181e80950800618020540091c01190802860014228f4204d81013a412800a8800e1000c32e030bfc001f80c090520820705f808117a08af08267420bbe000de00403610811050040589b0020c0070c2a0522014004300010480041400106),
  (0x62a94654670a531c6024283808080808080ff, 0x16280030c0111080207144d0200b1400588a89a040061804c14502488046900030ca04910040e01908540942044180040e0110a00051402221008130da8231200c004300010480041400106),
  (0x62a94654670a929c6024283808080808080ff, 0x58c000c30022420081c26c064020700905805c212440706003912302a04912c4091220380b4500028a3a60845e8231230200b18140c8922038c162000b110040e000c30016300081c001860110a00103860111000c300448404054e5c00b4c8259704124014004300010480041400106),
  (0x62a94654670b119c6024283808080808080ff, 0x9200e01190980444b100c04621440132850846951116a88ad4824a4e064a703b52800c0070d4a04010380028a010161620503001c97028c4843285204029220081c010160681a03001c48016300a0840128400a21a0680c007120058c028220051040230080b0400a2a109140830a20190103824880e254a2580510c028220051040230080b0010385a904ad602000c3056a03293818c0070dc8064ec0327301819c0a6c2080051400186010160042857210506c200360801b0200d018004300010480041400106),
  (0x62a94654670b129a6024283808080808080ff, 0x224801121000c3180444088300081a6b404002068c022203228022140044840405856a088014539b003f2081c7c00fc4407e21038e841e4c10dc44166a20bbd000d6c006d40100cc1006602004300010480041400106),
  (0x62a94654670b13196024283808080808080ff, 0x60b01025140080b1ad01196a08835062812840030c9002a3008a0128a004058023210050c01304596a010030c25a8255a032c022204a2802608808c84088500202c0050881106005e025b104ef80035d0018e8401b0060c0070c2a051200c004300010480041400106),
  (0x62a94654670b14966024283808080808080ff, 0x290c00c490088300122101016200188400a2e0d0148940a680283001ce8d0003a900148600664004418000c31804440102ce6c00fc420793043711059a882ef40035b000d1300689042440300cc2006602004300010480041400106),
  (0x62a94654670b15156024283808080808080ff, 0x41650cc0a44b003495420244830006192a8040501a0370801a4900c84806c2125486400c3069431910a163a10283604c1430a04a11a508d600689120c0018603290a440880a8440028a0178092a4320d43000d210119081106141b020028a00815003484014380441800186008c84040581b00a344c0060038513029100a30488182410c1202004300010480041400106),
  (0x62a94654670c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94654670d148e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94664662b151a6024283808080808080ff, 0x381404411010160040a8038140441100815002069cd801f8840c3e10793043b7000004300010480041400106),
  (0x62a94664664a949c6024283808080808080ff, 0x509c0e28039d81201a02c185840044b0006186011101905011048040540122810028980504400a208046300888020706270370904381808c2c043001c681812840600ca2006502004300010480041400106),
  (0x62a94664664b149a6024283808080808080ff, 0x6011110028a001880103487c02e3e0069f003d9101ad880fc42061f083c9821ac882c744177a0019d800ce80252e4000cc2006602004300010480041400106),
  (0x62a94664664b15196024283808080808080ff, 0x1360407091018584180450012380030c011908028609002c0202c4d810180444e122000186011909c24400464200a1800508811048020549b0023858006003861602004300010480041400106),
  (0x62a94664668a949a6024283808080808080ff, 0x1f9001),
  (0x62a94664670a531a6024283808080808080ff, 0x80145000c4044180111080409801034978088bd0469f00200618b6a00fc42061f083c982136a08eec003570011200c004300010480041400106),
  (0x62a94664670a919c6024283808080808080ff, 0xd01c0482c0260a019048ca82330b0803b10000c30c022201491019140110a0021420202a10028980504400a20804630088802070e1600709042840600ca0806502004300010480041400106),
  (0x62a94664670a929a6024283808080808080ff, 0x1cb801f9040fc420793042f220906c200360801b0200d014004300010480041400106),
  (0x62a94664670a93196024283808080808080ff, 0x4d8010c2c051200c004300010480041400106),
  (0x62a94664670a94966024283808080808080ff, 0x2058c0222f8900fc420793042d1300689042440300ca2006502004300010480041400106),
  (0x62a94664670b119a6024283808080808080ff, 0xd6808300a0840130400a28006250a10b6a0100885000186008508080b0400a280062008510020698f8018b882d3e007e21030f841e4c10d4c4177a001ad800004300010480041400106),
  (0x62a94664670b15136024283808080808080ff, 0x106a43054220280d21d08716044881a218188804a84020549b02000448a6c0809002c008922800e38340400618da104d05c0da244000514a0c810220c393043360101b00c344c006003851302004300010480041400106),
  (0x62a94664670c550e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94664670c948e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94664a62a931c6024283808080808080ff, 0x2902440234201c0e00186180444088220202a01e090090680581c011a100e0718044408822010260040e0c2c053600470b0038482228028a1018004300010480041400106),
  (0x62a94664a62b131a6024283808080808080ff, 0x1b7000),
  (0x62a94664a62b15166024283808080808080ff, 0x400a28006200a0d007038088220202c10028a00188088220102a0040b39b003f108187c20edc0039304112014004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x62a94664a64a531c6024283808080808080ff, 0x4450c5420385801c2410a1018004300010480041400106),
  (0x62a94664a64a929c6024283808080808080ff, 0x60111008908080a8c0222011240040e397002cb82170b0038482228028a1018004300010480041400106),
  (0x62a94664a64b119c6024283808080808080ff, 0x3780086160202f01034070ea8220224ca109162013295200616106011102a10811088010380028a010160042894a840a5082385801c2410a1018004300010480041400106),
  (0x62a94664a64b129a6024283808080808080ff, 0x11240089098044401034da80830a20980504515021800e38180800a29cd801f9040e3e007b2203f10810018630a808110898e841e4c10c744177a0019d800ce8025644100cc1006602004300010480041400106),
  (0x62a94664a64b13196024283808080808080ff, 0x1858086003851502004300010480041400106),
  (0x62a94664a64b14966024283808080808080ff, 0x1a52096011101892004884040588006210028b83405b52010320c6948263c08b427038f00ac389140cc800030c6011102211002059cd801ec880fc8206b6203f1081ac882c744177a0019d800ce8026260800cc2006602004300010480041400106),
  (0x62a94664a64b15156024283808080808080ff, 0xfe000fe00167420b0e843c40260225080907001438529240c1c1140070505220028a017088110880030c0441244940b1d080046420202c732107f000b3a1051d20ac3a10f1d081125040028a01190811049120441b00a38580060038616028900a30488182410c1202004300010480041400106),
  (0x62a94664a64c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94664a68a531a6024283808080808080ff, 0x80145000c404414001860088840204c0081a4dc0446e8234790187c80d56400eaa03f108187c20f26084ea82317105dd8006ae002aaa018a840004300010480041400106),
  (0x62a94664a68a919c6024283808080808080ff, 0x116104),
  (0x62a94664a68a929a6024283808080808080ff, 0xb10305880a45011180444006180112101015002069c98216550032a0819441114014004300010480041400106),
  (0x62a94664a68a93196024283808080808080ff, 0x30b010c0070a2a0514014004300010480041400106),
  (0x62a94664a68a94966024283808080808080ff, 0x40b180445ad008c4c0432288000c31e9201f8840ba482713041165008b0824500500ca2006502004300010480041400106),
  (0x62a94664a68b119a6024283808080808080ff, 0x13401410341005490401301009420051005488110500030c010a101016080145000c4010a20040d31f00317105a7c00fc42061f083c9821de8006b6002a6a0153104004300010480041400106),
  (0x62a94664a68b15136024283808080808080ff, 0x180450800a8f8044bb082086e06366100030c3008a100151e80897c044bb08206cc20e02180030c300a2297006ac0885600c300a0840130400a200a1a1046084013000618a49812b006224a08515046014100145040d05120840018650640b584120061801e1100950811090040580018600448811051c98201b00c0c0070a2a0512014004300010480041400106),
  (0x62a94664a68c550e6024283808080808080ff, 0xcc820),
  (0x62a94664a68c948e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94664a709919c6024283808080808080ff, 0x400a200b18100288042840404c0081c0ad84436c221f01525b01c086100c2184a703508440b486400c30c028260141040251fa003f80813ca088f50477a000e1600709042840600c60806302004300010480041400106),
  (0x62a94664a709929a6024283808080808080ff, 0x1bd000),
  (0x62a94664a70a53166024283808080808080ff, 0x1bb000),
  (0x62a94664a70a92966024283808080808080ff, 0x1cb801),
  (0x62a94664a70a93156024283808080808080ff, 0x26c008616028a00a30488182410c1202004300010480041400106),
  (0x62a94664a70b11966024283808080808080ff, 0x1bd000),
  (0x62a94664a70b13136024283808080808080ff, 0x1be000),
  (0x62a94664a70c530e6024283808080808080ff, 0x1bb000),
  (0x62a94664a70c928e6024283808080808080ff, 0x1ce801),
  (0x62a94664a70d118e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a54662b149c6024283808080808080ff, 0xf600),
  (0x62a94a54668b14996024283808080808080ff, 0x2450012210091080286001422ec40076001040129d8080e441003e040078200fa0007b0003e1000cc2006602004300010480041400106),
  (0x62a94a54670a529c6024283808080808080ff, 0x6602),
  (0x62a94a54670b12996024283808080808080ff, 0x8423d880262508e62803996809cb104cd00301f04009822064240048e0110600224200a18026088024700982204428005088110609720907c0401e8200448404058c7c00e3a1041f8000f60007c2003d0400cc1006602004300010480041400106),
  (0x62a94a54670b14956024283808080808080ff, 0x5883b40844a04123402200225881282081c12002a12b413688044898174201040129d0880b40221400b26808922502489840044b00061922142970288c00701ac1003e020601c0290c01508406418044180048a0080b00245007c2003d0400cc2006602004300010480041400106),
  (0x62a94a64662a949c6024283808080808080ff, 0x581c04411010150048a00581c044110040e1e2100f100805b012840600ca2006502004300010480041400106),
  (0x62a94a64662b149a6024283808080808080ff, 0x581c0442100910a1f083c98215a904fd40036a010f10807880402d4080cc2006602004300010480041400106),
  (0x62a94a64662b15196024283808080808080ff, 0x358080c0380b502004300010480041400106),
  (0x62a94a64664b14996024283808080808080ff, 0x9140048840244200a1800508bb1001d8080ec002522102910400051401e015220100cc2006602004300010480041400106),
  (0x62a94a64668a94996024283808080808080ff, 0x9140048840244200a1800508bf8001d8800ec0407220800ca2006502004300010480041400106),
  (0x62a94a64670a519c6024283808080808080ff, 0x6502),
  (0x62a94a64670a529a6024283808080808080ff, 0x6602),
  (0x62a94a64670a53196024283808080808080ff, 0xd410),
  (0x62a94a64670a92996024283808080808080ff, 0x25d08340824800e1000c3008a88a1482103414d00322ca80045423600e4d030000619340440601a026088c0078a16101800e28520902d040051479104b40221a0050d000c36a088048e000c312401c8204a448609a010802a282005255241427607884c304c1153201142c05d0804a0412001453f0100c9a215950480f8082070420098e84404ba106810492e44117a2088dc0c600380030c0202a0bb104da02b4c024a600a32e086990080d41404a2802608800c3002a2204428000c30080a808830176209b4056980494c01465c10d320101a8280945004c1100186005444088500018601015002844014300202a0089085e8234c840004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x62a94a64670a94956024283808080808080ff, 0x10c8c080062006908022580030c1004c41870220689408a08802634028000618206821004c40070bd11003001ce8440100290dc8234c804a600a03a500180680a430054210220c0034840112c00186040e08801481008ce84404ba104600394c804054214ba104d882b4c804a600a03a500180680a430054210220c0110a004054800e1081a4040d05408a0881a224483220098d008468012340031938426e41117308d3005000c300030c01f0103a500190880c0340521802a1080c288088300202a019050180680a842044180048a00244404054012215321000ca2006502004300010480041400106),
  (0x62a94a64670b11996024283808080808080ff, 0x4312d81061742020a0059d00c06804201194008c84400a480062040233a11010e443a14815084925d082ac84074c10fb20015b400a160805a810260881a8300061852d040c00716a4134290401e810251400061804058da240900290207040c0380018603212040131d088050b01742010022680c84800186081a09a0108d000c50b010c1c0860038137035600c0368801a4610e84509b81800c3016a054084404a210300e22c885123020089a02608a3c8820b502064240044d0080b00030cb80c2ad2827f0100ad60056a08040e0840131d08801800e285809a00494290487620dc0617a1101d08401838174208060039e882017a0882d4431d0820113410341340211800589002c50b014d0032242180de0006a0c0178080061804058e4c10d084921d882ac01801e8102710013805408240028a2b2022852080c82801e8100a48840d04d00846001600145142c043001ce8060340488481a00c828a0460080261a0141340188908650a109a0050b5209569042b00601a8300945004c110221400061804058044182b2022852080c82801e8100a48840d04d00846001600145142c043001ce8060340488481a00c828a0460080261a0141340188908650a109a0050b5209569042b00601a8300945004c11022140006180405800a110050c0080b002142004300010480041400106),
  (0x62a94a64670b14936024283808080808080ff, 0x80062081a0860039d088046826904289a0018a04a256024081a0860039d08801324803a90220098d00a0064240300e014860062480202c542032003840030c081c15064104c9200a43068014340032810880c8280320c032123a11018e841600161042880245910344680500992401d480063440601c0290c2263820122c881a23402804c9210259007520018d10180700a430810e84007080c8300405828982000c3040d043001c8006208026000a29000c4103412f0827b200a41182ac88280145283205fc000fc0406f002060038913020202c00910818070011225600c01016015085140544801600b08a81088d0084680062818a25c0a2ac01805421019060042a8088500202c00914000a2801122044187260840cc2006602004300010480041400106),
  (0x62a94a64670c548e6024283808080808080ff, 0xe840),
  (0x62a94a64a62a531c6024283808080808080ff, 0x7038088220222872840a85018067021004c00e072810480c4222005202208800a2804442010260040e197043f3000f90403c42001ac04a1018004300010480041400106),
  (0x62a94a64a62a929c6024283808080808080ff, 0x2c6000618011210040e00b0380483405424028888020714082404421000c3004484040547884002d80a28028a1018004300010480041400106),
  (0x62a94a64a62b119c6024283808080808080ff, 0x2c0c02208800618021420202c0160601104400514010a1010160020714a900a5420528411e2100a1018004300010480041400106),
  (0x62a94a64a62b129a6024283808080808080ff, 0x144440645004411008908080b00581c00c2a0288880c8a0022420202c5021101104401034c7c00e3a10793043f5000788401440500cc1006602004300010480041400106),
  (0x62a94a64a62b13196024283808080808080ff, 0x1a3052510a205b8145803281048240d02801a0120e01306001430014163c00a22c088094420028a28580a81089c28040442170a010110840204cc7420fd80004013010094f90404d80100c0380d602004300010480041400106),
  (0x62a94a64a62b14966024283808080808080ff, 0x132200816000c300309800514049a1080260201280581c075200221080488540844608140290880c83008822012210040b0080b1f5000e0c103c42000cc2006602004300010480041400106),
  (0x62a94a64a62b15156024283808080808080ff, 0x136080851a180186000a28206820018644860a24108800a805b810120e0130500924200914400311e0140a1602780185021122408809242001860048880506912502a940202210942c04c002c282910050e000a280405800896428d0eb42040b7028928154a010a0069360400241c0260a012484012280141a50209011084020541b00a0180701ac0512014004300010480041400106),
  (0x62a94a64a64a529c6024283808080808080ff, 0x6602),
  (0x62a94a64a64b12996024283808080808080ff, 0x3000b23888a356119e202c714146a82a1b503ac282018860028612401c1800e69a02416e058e8090028a2002a020b04c002c0028a145409ca423364409a0604d0121e2420f00905001c018860028600405803e206988271f00206640c7420a9d8014e41148840a44105220100cc1006602004300010480041400106),
  (0x62a94a64a64b14956024283808080808080ff, 0x9b1200d905224a0912144800e1400708a0160810a20804a5600521468b12144001861400d23c20b5a104c7420f604161118148084044a156005248038105828a00e400709e01211c2452829801892012685580149a00a43e1040f82002c300018600f80800a29a42455001c40031000618c002c40944204a0816e041e4158a00e44870102145001c21004c000c3040d051e10511b81fc2202b4208364148928200145228039121c0800e12002a000618c002ca44400402531d082a16080320c0050e0080b1000c4780503044880c6880030c2801a44851142844364148928263a10748493d8105ac00a12228080345000c4001861400d020b051401c800e13c02434a4120051401611018920080b001222009140101600488548840a44105220100cc2006602004300010480041400106),
  (0x62a94a64a68a519c6024283808080808080ff, 0x6502),
  (0x62a94a64a68a529a6024283808080808080ff, 0x6602),
  (0x62a94a64a68a53196024283808080808080ff, 0x1ca800),
  (0x62a94a64a68a92996024283808080808080ff, 0x6a882606e0635511788903c0280a2248500349b2802800e25c09202248836a0eb802414451aa20981e8181740aa90083001c50b01322090006190ec4101f010220a000c30ab2088a2820050c39104114014004300010480041400106),
  (0x62a94a64a68a94956024283808080808080ff, 0xc8824a04220260880906803e020161828506142431c88400018650250a056860b83005a180050e000c3002c2204c11000c30a0068374118b0a05026098005881288409410050e0a0a49408c00030c01b480a0a480c03ca046000186007c0408a42001864502108014912182800e104160a055860030c1004c400708a0a4850034890615023002012954804d4124a8582000c3002c22951248300f25c48223703951218c0070080a99284360016450110e8832e920974814f2210142c10014380030c024920e286116140801e43c028182604f002400186141488a00683001c0202a3a608750493c884050b04001861e00483001c74c10ca89261c4922f01964412720031564100b218016116a48241249009822009110048a0080a802442c9421b000b2280887441974904ba40a791080a160800a1c0220a000c30024420091402212391041165008b0824500500ca2006502004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x62a94a64a68b11996024283808080808080ff, 0x12401c892210c007142c04c8824a14820369001ac800030c0232401190800c3116c411800e28580980058515102801a722101580300c0380452143a1161d8820030c01e8101192008c8516c412801a50230020b043001c103414003122d88250034a046004160860038206820804a43b1040061803d020030c00710808c9000618044140044d004284a160264412448450022693405006d200359022d08a137039200e05d10e2488534018d6104c3e106852080061800e210220a000618021420202c44941142c04c002c0030c0071080061804058a1421449410a2248500341800e449408110500214200a180050895a411c8820004300010480041400106),
  (0x62a94a64a68b14936024283808080808080ff, 0x82c250230283301408c0400542b1823910814194028a82001452832080641801e811b0070a2a040c830444500416086003820682800623800710054450034890a14d0050a2a04888a0082c10c007040d041009428a822b006012684c8824e44201454100286800514a042203a903d801051502a046000b08824384105828a00e400708d8038515024445004160860038206828006214541281180800a89200e448308a2a04888a0082c10c007040d05000c428a825023004013004058e40243000b0a2a04014340028a502112a10292401c8a00e6b08275841303703819a1cd9040058600ea40031240101600c830340541800e4ba10558c10a0628e442050451193440064180202c03a902832080030c80062081a0820b202009800186081a08201282370395421c2e10c6ca2000514950a1ab00a018070011240089165205182444014340028a502112a10292401c8a00e6b0826832080ea40016110189201109004058001860044881105004058012217220800cc2006602004300010480041400106),
  (0x62a94a64a68c548e6024283808080808080ff, 0x80e0010480041400106),
  (0x62a94a64a709519c6024283808080808080ff, 0x6302),
  (0x62a94a64a70992996024283808080808080ff, 0x1fc000),
  (0x62a94a64a70a52966024283808080808080ff, 0x6602),
  (0x62a94a64a70a53156024283808080808080ff, 0x1fa000),
  (0x62a94a64a70a92956024283808080808080ff, 0x892004484022420091400488bf8001140840804a7e0202b90014c8400018602d80ab800914014004300010480041400106),
  (0x62a94a64a70b11956024283808080808080ff, 0x50a410076040112c00914000c30080b0ad20800186081a0860038105822d08a40830ab002861134de02067210102504ad2082d08a2b0062041855801406a0c037100a006808c428006250230200188400a4103410c00723c08b5a10406f000178080760401a42008960048a0006180405856904000c3040d043001c082c156841281108ad20800186081a086003810582ad08204025000a28046500202c00186002444088300202c00850bf8001f8080004300010480041400106),
  (0x62a94a64a70b12936024283808080808080ff, 0x20038451114a0c416f004158031408c0780480188601106002242a0c8249007182450515028a00e5064080c43003b0200ca10220c206a87c080c609143000b1824451401ca08a10c0070a2a04c1224600160048b00061940844a0c820014500224519442e0444145409e0110c1228a04600220c100150200980641403b1000448404058df000fe40075d003d9801e5c00e3e0071d083c9821fe0007e02000cc1006602004300010480041400106),
  (0x62a94a64a70c528e6024283808080808080ff, 0x1f9000),
  (0x62b15254662a531c6024283808080808080ff, 0x16280030c011108020700a32212a0ebc40801ac1005c1800c2c031088020718e04352a0acd841000c3124504b9082938c0c084b00a32200c2c03108805058c1030871818321421c2860670201c0e02210800a2804442010263c42001ac051200c004300010480041400106),
  (0x62b15254662b119c6024283808080808080ff, 0x16060110440030c010a10101600b030088220028a008508080b001038fa8007d02018b040f1080004300010480041400106),
  (0x62b15254662b129a6024283808080808080ff, 0x1f5000),
  (0x62b15254662b13196024283808080808080ff, 0x4d80101ac051200c004300010480041400106),
  (0x62b15254664a529c6024283808080808080ff, 0x6602),
  (0x62b15254664b12996024283808080808080ff, 0x1fc000),
  (0x62b15254668a519c6024283808080808080ff, 0x6502),
  (0x62b15254668a529a6024283808080808080ff, 0x6602),
  (0x62b15254668a53196024283808080808080ff, 0x1026011108088840143000a1156a002950811200c004300010480041400106),
  (0x62b15254668a92996024283808080808080ff, 0xc7206c8830922822800d0028600b85050a0a0014514b820c9a20d240229704007c0405d0200e21009160028458e8415001a3a608446e0734304d2420568822246083001c89181010152243043001c102c143a50402268205821491a928a200ba0880cc2609117d020102904a0034920600300f003884012385a2488164918013080cc240a412700714ba00a5c10102c10c0072241851802c880644903000b248205829a006448a22849864a28820b41017410851845002c00e21010150201180b2180091c20520b7800924580922824d003224604488a0890c1040e086003820582200540300f00284403e0202e810018616882aa481465c10297042b444002a22c7420a800d0b6413e882005b0448648b490415a208891820c007224604024580202a001860028440a2280202a02a1096882aa481465c10297042b444002a22c7420a800d0b6413e882005b0448648b490415a208891820c0072246040a8420122c022120080a80061800a110220a008a8800514a442230580982444c12305001a43a11407c052404400e210288a01508401238044140050c000c3004054001860101500448524014004300010480041400106),
  (0x62b15254668a94956024283808080808080ff, 0x220684700342c0263050c1c30460b41804c1100488802870a3c0351a81a800d14686223703049240221206003801228009110249201308423d035368029b0426801803e02044240018624c28002442ce0060044b0058440924804c110089601109000618009112800d24c281b4105012210101531d08326500930824900500ca2006502004300010480041400106),
  (0x62b15254668b11996024283808080808080ff, 0x57006244a05a08a0780182800d3411803001c64418000c3198030cc84050a880044d100160014300028a080250207043001c102c10358200ce10006180690c080250207043610c00a1143a10e246043001c9128113c8243e4131210cc7420f7002224219020c20018601016091140046480202c00186002844400a80232401016000c30014220441401016004285cd801fe000772003e8100cc820004300010480041400106),
  (0x62b15254668b14936024283808080808080ff, 0x1f10819a882ff0003b9001f4080008913320800cc2006602004300010480041400106),
  (0x62b15254668c548e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15264662a531a6024283808080808080ff, 0x14407020704e0090201511002a0006180204c00a920014522410820682d2c08e950471b0218181400a9200813000c314f80187c80c3890c1aa4006702011a100e070110840444287c20f26084e6413f3000788403c40201aa051200c004300010480041400106),
  (0x62b15264662a919c6024283808080808080ff, 0x44843204309020c20241a400311001601008c02c0e0284880c22808822010a10040e002c44010380030c0061600061809642080460160701d88008842010a1010151c2100e10205080c1840600ca0806502004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x62b15264662a929a6024283808080808080ff, 0xb0280882200186008908080a8058140441100186004484040540081a726087ea000f1080004300010480041400106),
  (0x62b15264662a93196024283808080808080ff, 0xb50218354100b82806704280164d81022460804834022a8000c30080a801238014161848a054c860d50402e0a019430a0059360400241a00a0b0080a936040890221400b0090680282c0028a000c30046841581d081c100145224108e00a040851081a082b03a103820028a081a0809068800b0a905049830224108e00a040851080260e6412a160250a0c72608400c316a04306a8201705000a285002c9b020008130ac41a206820028a448608a50193608070a0828580a24108e00907000c18580808aa00a3220030c00a0b0080a8098300102602510809068014220241a02210802860088221b0060180701aa051200c004300010480041400106),
  (0x62b15264662a94966024283808080808080ff, 0x30902804054012282002c0401300581c044110290880c2880882201221010150020598f801e4c10fd40031d080f1080788041440300ca2006502004300010480041400106),
  (0x62b15264662b119a6024283808080808080ff, 0x1f5000),
  (0x62b15264662b15136024283808080808080ff, 0x2550008920081526c080e00280028a38006011085d10832894163e0071d083c9821289817d800020119f40809b0040d80600c0380b502004300010480041400106),
  (0x62b15264664a519c6024283808080808080ff, 0x6502),
  (0x62b15264664a529a6024283808080808080ff, 0x6602),
  (0x62b15264664a53196024283808080808080ff, 0xa1800508800c30044420102652a102b40091200c004300010480041400106),
  (0x62b15264664a92996024283808080808080ff, 0x1f0142230016e058c01406ca0490161c21052401c8a00e019c0a081a1001c240a48384a01c2410e00887000c670415c2c00e122004412000c30080a8a16100202a00890a3c20b8c840004300010480041400106),
  (0x62b15264664a94956024283808080808080ff, 0x100161001c240058400709c0111a2883b1441fc2200201187124920851004888a014820682800e13802233820bdc004b14218101535d003a68115360888dc0cc2c04513081800e144c0b4d0232401c8a00e699047f01018c810f884098486000c31001c20642842230040d0461218d1c01e9a04446e06a3c0250b010c007020704e0090800e1380241b22429952153a08a850c347007a68115b20888dc0d478043001c8e0a28101533820a83703289843800614d8223001c8e0a2800c3007c0402c30030a20101500c8299c1050202a03a50200188e00a0700180c00723828a0e940016110185101108804054001860048881104804054012216321000ca2006502004300010480041400106),
  (0x62b15264664b11996024283808080808080ff, 0xdc00c30a4100f40a11180c003840a411002a000c300030c10341400310038840a124054210044d100160088240028a008508028605c01c3094102d412111800a124044120c007000c30005141034102a108207051e1051172180f408a0058366403a904c7841446c860142213b0188dc0c142480a84204412400310801500030c010a10101639b002e00a066c10ff0003b9001f4080004300010480041400106),
  (0x62b15264664b14936024283808080808080ff, 0x63a0462803809822800e145007200384206821800e040e0a680883001c044a102608840d04091448006200145100161000c4700500c0070207040051410341400311001600914404c1100448802249001c24005800449000a290e145800e162c411b80180030c7a104f70021c0110c00385001c0190600c491001c24005800449000a290e145800e162c411b80180030c7a104f70021c0110e00287000c019060080b00c03c04c11400709c0120800b01004c081a094c82b8b10405a8277001002868088240089200145011088040580122172e007e2103d9081c7c00e3a10793043fc000ee4007d02000cc2006602004300010480041400106),
  (0x62b15264664c548e6024283808080808080ff, 0x80e0010480041400106),
  (0x62b15264668a519a6024283808080808080ff, 0x6502),
  (0x62b15264668a91996024283808080808080ff, 0x645040058081a087c01a2e4491b3040d9121c0141340489202c18580860e052401c70048040e0a28039021825600e081a0902920814820804600a4901807808a420308a0d016060e045002c30b010c0070090680292400a1800508a2d20a079040030c00f408110900fa400241a4d0300a00586160830914285061c0120814900030c00710a00188e08c0780420c1c20a00586160850a0c019c21c0120029240030c00710a0018881490810614d0030600382068256a08d60030c2c052401c8a00e40830900160061140089a0c007040d041038225914a0524096453008a4103410c00722460584814609112b406502920ad4118f40290e88e95084433238908600a489001607a20901e810199222421904094810c2040e0a2803902182219918044d15a8226b2090b886d2e00c86e0750884a5421448432043080b70203c82025908114851e105e80c2a023410292102184183c01e0c254b8225002c21b8192c0b4c2c042d01d89086205242043084b02d30b0120524204308206821800e040e0997042ad4118f08292e08c0e2480113401e8100710800c311401c081c1408612043051e10556a08b8024309028c1222ad120562010a00594882450a0c560030964860483421d2190d90c245851401c810613802421f0820061800e2101845002268064500202a0b407403884067089a0427c020fa1106ad019891814484310292102184081c14d0140a005948824f0441a85809c2044ad019890861858090292102184103410c007197042ad4118f08292e08e2803810382810c240860a3c20aad4117005038024005244064500202a005088028611e105081c10c007040d04ad411201514901620114843a2321991b8024080544029220322801015100160e00a00442400186002844088288f082840e08600382068208046000c30080a802142fe0007e02000ca0806502004300010480041400106),
  (0x62b15264668a94936024283808080808080ff, 0x18f801),
  (0x62b152646709519a6024283808080808080ff, 0x6302),
  (0x62b15264670991996024283808080808080ff, 0x116104),
  (0x62b15264670a51966024283808080808080ff, 0x6502),
  (0x62b15264670a53136024283808080808080ff, 0x24d282e882006a0a41e417f010153900a998054c41060038513020102640070a03304e0090874a0e3600b0b2050790302e810310c0110605942968a110280f0a00580c43006421008d1004684088302891444811000c300204c0028a00813008884023442891444811000c300444201026004488022498f801a7c00c3e107930431200c004300010480041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x62b15264670a91956024283808080808080ff, 0x896080260245845130220941040e086003820682008964d0120a2418616029200e144c0a280394a84325c21e320101d881000c4a846045007204184800b0a7420eb0060201180030c9a02449007111140e00a00030c048b0a28039020c2700480c007040d0410384081c14323011114102184810c12002c097046e12087004432608bd80206121800d21144831c0120c982203324380063930438482489182000c3294886e001864c11612092246053400c70b00185820a26043001c30b013220a0070580112c25c11db006204304e009064c1100e0b204308888a07004832608802258e0018014926d04162d20a13703da402612092246053400c1800e0a990c588b2014380030c081a0860038103820089638028040d20800b000896080262041853400c081c10c007040d041008c05b8114483012c8596105c640203b100080a84b8231a02c14029020118888a07005038024193044e0018cb082e320101d880029220442801015000c30088308a00e408609c0140800b01034122228040d041008c5e20884dc0c6003916905c3482632010052480ec400030c00ec080c8a0088500202a018450c2c045002c1800e448c0b190400c034044180048a00244404054010a16321000ca0806502004300010480041400106),
  (0x62b15264670a92936024283808080808080ff, 0x22d28336140c600a00448a242854b80387421e540572b00b8c8041800e4ba1055a822088300030c00890ad40930198201d813220a25c2825002c9b0a0380221c0050e001800916000c3004484011240202a6544171f0034f80187c20f260862e20b8c840004300010480041400106),
  (0x62b15264670b11936024283808080808080ff, 0x428802142010a100449002245f1081e6c00f26087f8000e00a0fa0403b200199040ec010004300010480041400106),
  (0x62b15264670c518e6024283808080808080ff, 0x80e0010480041400106),
  (0x70951a2c370c961c6024283808080808080ff, 0x30302),
  (0x70951a2c370d151c6024283808080808080ff, 0xd820),
  (0x70952634568c951c6024283808080808080ff, 0x50602),
  (0x70952634570d131a6024283808080808080ff, 0x50602),
  (0x70952634570d190e6024283808080808080ff, 0x50602),
  (0x70992a34364c561c6024283808080808080ff, 0x3000e1414086060830302004300010480041400106),
  (0x70992a34368c551c6024283808080808080ff, 0x3000e1414086060830302004300010480041400106),
  (0x70992a34368c949c6024283808080808080ff, 0x3000e1414086060830302004300010480041400106),
  (0x70992a34370d119c6024283808080808080ff, 0xd820),
  (0x70992a34370d129a6024283808080808080ff, 0x3000e1414086060830302004300010480041400106),
  (0x70992a34370d188e6024283808080808080ff, 0x71104),
  (0x70a32a34368b151c6024283808080808080ff, 0x3000e141408606083030206c200360801b0100d018004300010480041400106),
  (0x70a32a34370d160e6024283808080808080ff, 0xe840),
  (0x70a32a34564b151c6024283808080808080ff, 0x16f000),
  (0x70a32a34568b151a6024283808080808080ff, 0x40d3010452f800b380819805182a045070207c201800706061030302004300010480041400106),
  (0x70a32a34570a931c6024283808080808080ff, 0x81c6020880f0194e043011a119c416de0014f800b380219805122c045070207c201800706061030302004300010480041400106),
  (0x70a32a34570b131a6024283808080808080ff, 0x2b223808a01e0a120444023429180e0c0832920298082204428010160194452501c011a148c071204443020ca480a6020891164670114481110c0832900a980822044280220c2ec0820204c0081a5dc005b0a076f00007c0453e00182a045070207c201800706061030302004300010480041400106),
  (0x70a32a34570b15166024283808080808080ff, 0xb1300),
  (0x70a32a34570c960e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a32a34570d150e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a33254662a931c6024283808080808080ff, 0x188820),
  (0x70a33254664a531c6024283808080808080ff, 0xcc890cb85067420a01622022210040e0040993b0040028a6e4087330433f001b380899d0471f0032f801f2a00b9580601181f108187c20e36085ca8237b000004300010480041400106),
  (0x70a33254664b119c6024283808080808080ff, 0x81c60208a7c00a3e105de800fc8207741033f001dd080fc420411088021445d082df4003150818a820004300010480041400106),
  (0x70a33254664b129a6024283808080808080ff, 0x1108808824c04110191400448404058c041102211002069bd001dc880fc42057220a3d105be8004f40100cc1006602004300010480041400106),
  (0x70a33254664b13196024283808080808080ff, 0xec010a1502004300010480041400106),
  (0x70a33254664c560e6024283808080808080ff, 0x184820),
  (0x70a33254668c948e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a52a34368b149c6024283808080808080ff, 0xc003850502181820c0c081b0800d82006c040340600cc2006602004300010480041400106),
  (0x70a52a34562b151c6024283808080808080ff, 0x58180442143e107170426741171882871c0fce00167010f18023840501ac0466014283811800706061030302004300010480041400106),
  (0x70a52a34564b149c6024283808080808080ff, 0x188820),
  (0x70a52a34568a949c6024283808080808080ff, 0x340701144440094400d110160807c04303807288280b088ca82be50047080a019050080a802450e80518228881a039080c8c0491712011c20283020c10046040a201109001038dc810e660877a0038f801804607c42061f083ed000d6c00636080a0e046001c181840c0c080ca2006502004300010480041400106),
  (0x70a52a34568b149a6024283808080808080ff, 0x30128580922dc10470a10a8f0220641823e088220a3830400ea40012210040d00206808a2216906d0a50b830080ea4018106080230205100d01c045110040d04011810288804604022829d083c18200320c0220a0048840405887c20941c09820286001c181840c0c080cc2006602004300010480041400106),
  (0x70a52a34568b15196024283808080808080ff, 0x970246a00a387200c3d00e142001780807a04012380441400186008c84014300091c1981401a45004642012a100508b50051c3900e14200220a0080b18f80187c20e2e0842ae0666014283811800706061030302004300010480041400106),
  (0x70a52a34570a531c6024283808080808080ff, 0x1f3001),
  (0x70a52a34570a929c6024283808080808080ff, 0x7a0c03381602090881a0120c21810600a888205044009404428008908080a8016220030c01015142038b03204819100892002071f5001c7c00c02303e21030f841f6800732003190818c820283811800706061030302004300010480041400106),
  (0x70a52a34570b119c6024283808080808080ff, 0x5dc007e4102ca5027080a040a0880129008c0f8840ba8415e420a5a50328381180070606103030206c200360801b0200d018004300010480041400106),
  (0x70a52a34570b129a6024283808080808080ff, 0x189820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x70a52a34570b13196024283808080808080ff, 0x6a0c0321201388009c0204e0840228000a28400940030c101608205056c0908405803584018070012380030c008d080bc04405828405800a0b01d0180c828a7420008d08080b16d0119f004ba84165c031ea004a7808b4c40fa21060061860a81602091400580982201591008d0a5c031ea00406a0c02514013044088500202c0220c29a822d31030300e55500ea290780824202c1001450056484058280460402280205042008c60a812800b008ca0005149680cba8416dc0812e80806d040320a29d081ea00406a0c02514013044088500202c00508802861f60019b104fc8407e4102f2105283811800706061030302004300010480041400106),
  (0x70a52a34570b14966024283808080808080ff, 0x180a44024500122102908a011400102c0d381ba44159882a4058268a81019063a41064e4150028a539047e0123c8014e40484d4827e2202102822004a7c4205c2028b130058882141c09420186001c181840c0c080cc2006602004300010480041400106),
  (0x70a52a34570b15156024283808080808080ff, 0x2450c003406a180178080348404642044183000d0040a801a4200a1c0220c000c3004642009140101602ae07ca800c542062a080cc028b1300283811800706061030302004300010480041400106),
  (0x70a52a34570c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a52a34570d148e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a53234362b151c6024283808080808080ff, 0x581804411010160040a801038c5c1099d046ca412652190d381f9c002ce02066018283811800706060830302004300010480041400106),
  (0x70a53234364b149c6024283808080808080ff, 0x188820),
  (0x70a53234368a949c6024283808080808080ff, 0x1ed000),
  (0x70a53234368b149a6024283808080808080ff, 0x2008c2034100b0c3d2040303800752000910802068406820028a100260203042008c04414009108080b1f9001b7800d3e00601181f108187c20fb4000a0e046001c181820c0c080cc2006602004300010480041400106),
  (0x70a53234368b15196024283808080808080ff, 0x203410014508013010182100467c82061f08208828c5c1084dc0fdc00066018283811800706060830302004300010480041400106),
  (0x70a53234370a531c6024283808080808080ff, 0x40980c842062110230882030440098044280111401908408850011a410026020304800a40028a0111080409801038f9800e3e00601141f208187c20fac003970018b820283811800706060830302004300010480041400106),
  (0x70a53234370a929c6024283808080808080ff, 0x33504400c3004054011243840631f0034f401804507d02061f0824f411f6800736003190818c820283811800706060830302004300010480041400106),
  (0x70a53234370b119c6024283808080808080ff, 0x1c2031d80831808604060a01181008a002f040c043080130005142034104060840119652093290ca4a4129b0014d01028381180070606083030206c200360801b0200d018004300010480041400106),
  (0x70a53234370b129a6024283808080808080ff, 0x189820),
  (0x70a53234370b13196024283808080808080ff, 0x350600388409c2004e0102704000c3002b28074060320a01304402b280441872608400a280142240052101a0a011805264200a1800a0b2990809012480460008d08040983010c080c1100263e410266018283811800706060830302004300010480041400106),
  (0x70a53234370b14966024283808080808080ff, 0xb1104),
  (0x70a53234370b15156024283808080808080ff, 0x1f2081f884084dc0f1508001228c541019806162600b1104283811800706060830302004300010480041400106),
  (0x70a53234370c560e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a53234370d148e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a53234562b151a6024283808080808080ff, 0x3000e1418086061030302004300010480041400106),
  (0x70a53234564a949c6024283808080808080ff, 0x188820),
  (0x70a53234564b149a6024283808080808080ff, 0x188820),
  (0x70a53234564b15196024283808080808080ff, 0x188820),
  (0x70a53234568a949a6024283808080808080ff, 0x1ed000),
  (0x70a53234570a531a6024283808080808080ff, 0x189820),
  (0x70a53234570a919c6024283808080808080ff, 0xc003850602181840c0c080ca0806502004300010480041400106),
  (0x70a53234570a929a6024283808080808080ff, 0x189820),
  (0x70a53234570a93196024283808080808080ff, 0x3000e1418086061030302004300010480041400106),
  (0x70a53234570a94966024283808080808080ff, 0xc003850602181840c0c080ca2006502004300010480041400106),
  (0x70a53234570b119a6024283808080808080ff, 0x189820),
  (0x70a53234570b15136024283808080808080ff, 0x3000e1418086061030302004300010480041400106),
  (0x70a53234570c550e6024283808080808080ff, 0x71208),
  (0x70a53234570c948e6024283808080808080ff, 0x184820),
  (0x70a5324c662a931c6024283808080808080ff, 0x1d7000),
  (0x70a5324c662b131a6024283808080808080ff, 0x1c0e022088080b00381c0241c081208110440204c0081a6a6082ee003008c0f8840c3e10717042d310516381f5c003a60085600c18381140070c0c2060602004300010480041400106),
  (0x70a5324c662b15166024283808080808080ff, 0xe0701104404058081c110026000a281008c01c0e42028840904088220102a0040b25d08377001804507c82061f0838b82169882f5c003a60083070248806140070c0c2060602004300010480041400106),
  (0x70a5324c664a531c6024283808080808080ff, 0x188820),
  (0x70a5324c664a929c6024283808080808080ff, 0x188820),
  (0x70a5324c664b119c6024283808080808080ff, 0x188820),
  (0x70a5324c664b129a6024283808080808080ff, 0x188820),
  (0x70a5324c664b13196024283808080808080ff, 0x188820),
  (0x70a5324c664b14966024283808080808080ff, 0x188820),
  (0x70a5324c664b15156024283808080808080ff, 0x188820),
  (0x70a5324c664c560e6024283808080808080ff, 0x188820),
  (0x70a5324c668a531a6024283808080808080ff, 0x1db000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x70a5324c668a919c6024283808080808080ff, 0x1dd000),
  (0x70a5324c668a929a6024283808080808080ff, 0x1dd000),
  (0x70a5324c668a93196024283808080808080ff, 0x1de000),
  (0x70a5324c668a94966024283808080808080ff, 0x189820),
  (0x70a5324c668b119a6024283808080808080ff, 0x64280054c04090401522010a20040d3b2041c98206d802a6c417b20093f0018fc00ecc40601181f108187c20e2e0856620bdd00018381140070c0c2060602004300010480041400106),
  (0x70a5324c668b15136024283808080808080ff, 0x103822004c081208201180c818044240220a02011860680b3300800c32b8413664110028a36c0153620bda004dd800e6e00766203008a0f9040e2e0856620bde00018381140070c0c2060602004300010480041400106),
  (0x70a5324c668c550e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a5324c668c948e6024283808080808080ff, 0x184820),
  (0x70a5324c6709919c6024283808080808080ff, 0x4288021420028a0c8c8c110a0088500028a20029040904088500028a0812082011802922031240085080809801038f4810ea6087da003f2081c7c00fc42071d083dd000e6c0063608060e045001c303081818080c60806302004300010480041400106),
  (0x70a5324c6709929a6024283808080808080ff, 0x189820),
  (0x70a5324c670a53166024283808080808080ff, 0xcc10c9c0060e083260083070248806140070c0c2060602004300010480041400106),
  (0x70a5324c670a92966024283808080808080ff, 0x1226080405401124632103190403070248806140070c0c2060602004300010480041400106),
  (0x70a5324c670a93156024283808080808080ff, 0x54c82400619296020028a7380419c0299390049d8000ec09ac20a25703e740067a003ac0098c840044180048a3190405600c18381140070c0c2060602004300010480041400106),
  (0x70a5324c670b11966024283808080808080ff, 0x140a44015380232460a108c08314501cb620864c4132300916a412a90685a90f23040088300028a008508026500030c010a10040b0080b18f80187c20e2e085646063070248806140070c0c2060602004300010480041400106),
  (0x70a5324c670b13136024283808080808080ff, 0x19403808c220089105a90f13841928084940628540b25080046426500e02308802245168439a061e27083250109280c50a8164a1019403981822c904220461002458800a449c82040e080761003b0200ca1220351226049002c023210d070a981814c090c90420048b10230810382400520014504ae060ce08008920320a011884040582b50498106080130204904005200813080130204908045040230337002313433020c008d10040980051400ca12850c2dc0236c4108b520bb10440224416a438f42028540b250800464204418022143170425600c18381140070c0c2060602004300010480041400106),
  (0x70a5324c670c530e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a5324c670c928e6024283808080808080ff, 0x184820),
  (0x70a5324c670d118e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a53254662a531c6024283808080808080ff, 0x1f3000),
  (0x70a53254662b119c6024283808080808080ff, 0x16060110440030c010a10101600b030088220028a008508080b001038fa80062a10315040f1080004300010480041400106),
  (0x70a53254662b129a6024283808080808080ff, 0x344187e00a350a81420288e0111008a02004c0402300b039808440511101886011044022420081a101a0800a280185400186025508e011040098080460160701d8800884201121010163ea000f1080788022840500cc1006602004300010480041400106),
  (0x70a53254662b13196024283808080808080ff, 0x3306081608207056509105b811c0a080ca180051420341040e080061965411ab104ec8415e420600618c90067c020d42a05f60003804810026040129f20802b0060d80300c0380d602004300010480041400106),
  (0x70a53254664a529c6024283808080808080ff, 0x6602),
  (0x70a53254664b12996024283808080808080ff, 0x188820),
  (0x70a53254668a519c6024283808080808080ff, 0x6502),
  (0x70a53254668a529a6024283808080808080ff, 0x6602),
  (0x70a53254668a53196024283808080808080ff, 0x8130088840444200a1800508bf4001008a0f904066a003150818a820004300010480041400106),
  (0x70a53254668a92996024283808080808080ff, 0x9047a9804c4805428540816c20a481401f011c0220144500a8420091c10026020118088280030c00890802860059142004c081608ca82b808243000e140071001480030c01121010152bc0831e841af800e3e0069f0030f84180450636087f8001f4080004300010480041400106),
  (0x70a53254668a94956024283808080808080ff, 0x8458404054049240018614902891380c041202f080178200b6022800e040e202070403e020320a081608e011040098080460120d0801301008c8046040228149028801a202692140070207101038201f01602090e011002c220320a0402320118020582804501002601249009822044240220a149028801a202692140070207101038201f01602090e011002c220320a0402320118020582804501002601249009822044240048880245004054012217c4207b2103dd001fe0007d02000ca2006502004300010480041400106),
  (0x70a53254668b11996024283808080808080ff, 0x207100030c0202c101a2000c3003d02102c10014525f00223703380441002602011923482c04120044d000a2820582380440050c0801301008c8046040228008c90040580030c0050881105004058010a163e0061f0838b821004300010480041400106),
  (0x70a53254668b14936024283808080808080ff, 0x3d02102c1040e202070403d0220344101a0840b040051411b819c0220801301008c01e810816086003810388081c1100260022481008c8046040228080d11008c080450100261222198b8210752000b0880c490088480202c000c3002244088280202c0091080cc2006602004300010480041400106),
  (0x70a53254668c548e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a54654658a531c6024283808080808080ff, 0x2e030401280981897c00c02303e21030f84132381b8140b760003a00c0338102807018c200c602004300010480041400106),
  (0x70a54654668b148e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a54664654a531c6024283808080808080ff, 0x1bb000),
  (0x70a54664658a531a6024283808080808080ff, 0x181889802440c4180402c011140c0c440234260091031060088840204c0081a1b5047e60033f00149c82cbe00601181f108187c20991c0f760003a00c0338102807018c200c602004300010480041400106),
  (0x70a54664658a919c6024283808080808080ff, 0x19140080a809818a04113004880c228021420402c0040e3ea003f108196a088f48245a83252703de8004f4023850403c018053810300700ca0806502004300010480041400106),
  (0x70a54664658a929a6024283808080808080ff, 0x8a840805800186008908080a8c01822005110028820118045426009102886004484040540081a1e8827ea003f20819f800fc42077a001858200338103007014c100a602004300010480041400106),
  (0x70a54664658a93196024283808080808080ff, 0x7860865d080b68040402c000c30080a83e0406009202190808a8401430a04112d84177c001b60041d0060d80306003861602004300010480041400106),
  (0x70a54664658a94966024283808080808080ff, 0x600e0298080ca2006502004300010480041400106),
  (0x70a54664662b150e6024283808080808080ff, 0x148820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x70a54664664b148e6024283808080808080ff, 0x188820),
  (0x70a54664668a948e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a54664670a530e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a54664670a928e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a54664670b118e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a54654a529c6024283808080808080ff, 0x6602),
  (0x70a94a54658a519c6024283808080808080ff, 0x6502),
  (0x70a94a54658a529a6024283808080808080ff, 0x6602),
  (0x70a94a54658a53196024283808080808080ff, 0x50c3850403a00c0338102807018c200c602004300010480041400106),
  (0x70a94a54658a92996024283808080808080ff, 0x3e020018601740b0105140824ab0219800d0780880a2180089a00145008a8401238011210050c00226808058022a10b505400618022420202a63e0061f0823c0140338103007014c100a602004300010480041400106),
  (0x70a94a54658a94956024283808080808080ff, 0x600e0298080ca2006502004300010480041400106),
  (0x70a94a54662b148e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a54670a528e6024283808080808080ff, 0x6602),
  (0x70a94a64a529919c6024283808080808080ff, 0xa502),
  (0x70a94a64a549519c6024283808080808080ff, 0x6302),
  (0x70a94a64a54992996024283808080808080ff, 0x1230c2288920f01401c8a0005141126150209201140400a4fa0400188300809802248072a000508b890403c014053810300700c61006302004300010480041400106),
  (0x70a94a64a54a52966024283808080808080ff, 0x6602),
  (0x70a94a64a54a53156024283808080808080ff, 0x34900204c011a101110802450810a201d06081a08600381058201c86204a0820b043001c10348081a08006197e001f9800f8e007f4001008a01004c040253e4101c28200338102807018a200c502004300010480041400106),
  (0x70a94a64a58a91956024283808080808080ff, 0x68b0880148088388f4209f1044e8a22137030a0621414c178822a16025440c285823010918082885e01808930006190b603a0062508308a00691a0c30018600ec0a810490a2c3c04140220e0022590a2c3a0412081a08090680292420052000c3350111f8080082c162a10c11070800a8082c162830f870410b42340054100291025101058285861a848627c802006189e208c6d00c044980030c85b01d584108b07281282600165086082c309808280441c0089300061809e02082c10134c080148048340091400488a16c060030c1004c46920c349460224c400540802600061801222a04127e0200ad208105820804a04164201180012280091100186010c8406114010a10048a0024440030c04321008508080a83c018053810300700ca0806502004300010480041400106),
  (0x70a94a64a62a530e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a64a62a928e6024283808080808080ff, 0x80e0010480041400106),
  (0x70a94a64a64a528e6024283808080808080ff, 0x6602),
  (0x70a94a64a709518e6024283808080808080ff, 0x6302),
  (0x70c3465465898e1a6024283808080808080ff, 0x13f000),
  (0x70c34654664b0e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34654668a8e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a5465894e1a6024283808080808080ff, 0x150318084206228009888084840805801311010920040703b411bd8004ec04060038943023980218405018c100c602004300010480041400106),
  (0x70c34a5465898e196024283808080808080ff, 0x2a06301084032280402c00508810c90080580202600508804071be001fa080fd0205e820a76105bf0005d801006c2003602004300010480041400106),
  (0x70c34a54662b0e0e6024283808080808080ff, 0x188840),
  (0x70c34a54668a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a54668b0c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a6465298e1a6024283808080808080ff, 0x177000),
  (0x70c34a6465494e1a6024283808080808080ff, 0x17b000),
  (0x70c34a6465498e196024283808080808080ff, 0x17e000),
  (0x70c34a64654a4e166024283808080808080ff, 0x17b000),
  (0x70c34a646588ce1a6024283808080808080ff, 0x15031808429d80800548800618041420101c02016389080a8602398080cc0606003894302004300010480041400106),
  (0x70c34a6465898d196024283808080808080ff, 0x200308401300681cc042102016002844800c21004c01a07301084034140202600508804069be001de100fd02047c4137e0009f0042f082006a2003502004300010480041400106),
  (0x70c34a64658a4d166024283808080808080ff, 0xac600),
  (0x70c34a64658a8c966024283808080808080ff, 0x60210950c05800a20600e00908b8c2054082401218010152ea00800514de020e721067e0032f01117a08e3e0065f003ae40157300c02283e81038e841a3c10ab9046fa0005100c004300010480041400106),
  (0x70c34a64658a8d156024283808080808080ff, 0x27e003f4081f8840ae4826fc00146820004300010480041400106),
  (0x70c34a64658a8e136024283808080808080ff, 0x100184040540028a0080e100184040540028a0080e018039b82819d104800c32ee00257105e3c00d5e007aa2034082480450100293e81034782100892354416fc001c1820004300010480041400106),
  (0x70c34a64662a8e0e6024283808080808080ff, 0x188840),
  (0x70c34a64662b0d0e6024283808080808080ff, 0x188840),
  (0x70c34a64664a4e0e6024283808080808080ff, 0x148820),
  (0x70c34a64664b0c8e6024283808080808080ff, 0x148820)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def b15 : List (Nat × Nat) := [
  (0x70c34a64668a4d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a64668a8c8e6024283808080808080ff, 0x1ce801),
  (0x70c34a646708ce0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a6467094d0e6024283808080808080ff, 0x14a820),
  (0x70c34a6467098c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a64670a4b0e6024283808080808080ff, 0x18c840),
  (0x70c34a64670a8a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c34a64670b098e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a5465894e196024283808080808080ff, 0xf600),
  (0x70c54a6465294e1a6024283808080808080ff, 0xc602),
  (0x70c54a6465298e196024283808080808080ff, 0x211400284402038e041025003006c2003602004300010480041400106),
  (0x70c54a6465494e196024283808080808080ff, 0xa0648042420402a63250793201bc101ec082d0209080148005149b9008d98240683136209b58089ad0469f0032f80197a0080d8805ec034b82117a08fe8003f0101c0880e042070208006c2003602004300010480041400106),
  (0x70c54a64654a4e156024283808080808080ff, 0x903424c00e00d0c008884012220101c090b0820118206821800e040e0894a4a2e6110212c00c860b0a4a511a029292095c0ce6c007342029a122e012170018020380620a00d8800888408054f8840dcc206f6003fa000fc04070220381081c08200628803140806c1003602004300010480041400106),
  (0x70c54a646588ce196024283808080808080ff, 0x72028280162e0061282198d8413900602d140064500030c020a102016002844086480402c00508804071c0880e042070208006c2003602004300010480041400106),
  (0x70c54a64662a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a64668a4c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c54a6467094c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c5525465294e1a6024283808080808080ff, 0xc602),
  (0x70c5525465298e196024283808080808080ff, 0x10130108840203800a117d8003a9001d4080e242025003006c2003602004300010480041400106),
  (0x70c5525465494e196024283808080808080ff, 0x108d10080e0088b001c500370400d0620114020582042a8312c08e40485201ca206163210e7402943a2003d040816080bc04a91220101c0111600683094288421c163030f01048a8502063810215081503963821fa040c02300201189430401b10000c30100a8080540212153e0068f0403001c4a1812a005006c2003602004300010480041400106),
  (0x70c55254654a4e156024283808080808080ff, 0x1483041008c102c110428880150412822890679020fe4100513022104c4b940400619b810592a8180c8620ae072e4113901214807283045809225206102a07301048042580190c402300100a80b90c39048104288a40389890d0540e402280040702c49028984000c33a0110a41821004a00d880100a8044425c0062b140158208a80140628803140806c1003602004300010480041400106),
  (0x70c552546588ce196024283808080808080ff, 0x3090854082842061100a8803884200940540c00c8a0801500030c020a102016002844086480402c00508804071fc001bd800dae007f4001008a0fc04052a08006c2003602004300010480041400106),
  (0x70c5525465894d196024283808080808080ff, 0x1fa000),
  (0x70c55254658a4c966024283808080808080ff, 0x1f9000),
  (0x70c55254658a4d156024283808080808080ff, 0x1fa000),
  (0x70c55254658a4e136024283808080808080ff, 0x1f10815c882fe800201141f80800089152a08018c200c602004300010480041400106),
  (0x70c55254658a8c956024283808080808080ff, 0x3602),
  (0x70c55254662a4e0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55254662b0c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55254668a4c8e6024283808080808080ff, 0x148820),
  (0x70c5525467094c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55254670a4a8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55264a4a8ce1a6024283808080808080ff, 0xc302),
  (0x70c55264a4c8ce196024283808080808080ff, 0x20128402a280450722080c6440014220249201248822345008a0e4410030920082840804c00a110080e02ae06945020804a184a0860039f1081b9840dec007f4001f8080e442018d800c64106201806182030c0806c2003602004300010480041400106),
  (0x70c55264a4c94d196024283808080808080ff, 0x1fa000),
  (0x70c55264a528ce166024283808080808080ff, 0xc502),
  (0x70c55264a5294d166024283808080808080ff, 0xc602),
  (0x70c55264a5298c966024283808080808080ff, 0x1c5800),
  (0x70c55264a5298d156024283808080808080ff, 0x1f6000),
  (0x70c55264a5298e136024283808080808080ff, 0x35441400a280404c313040211438908062018004300010480041400106),
  (0x70c55264a548ce156024283808080808080ff, 0x63208),
  (0x70c55264a5494d156024283808080808080ff, 0x21240109080406801222fd000402303e41019a800c54206680128b04098014004300010480041400106),
  (0x70c55264a5494e136024283808080808080ff, 0x85500402a00145002244026300030c020150084900030c008910080e31f0034f801c6c20d1e0853002862018004300010480041400106),
  (0x70c55264a588cd156024283808080808080ff, 0x1fa000),
  (0x70c55264a5894d136024283808080808080ff, 0x1fa000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok15 : ∀ p ∈ b15.map Prod.fst, Impossible p :=
  of_valid b15 (by decide +kernel)

private def b16 : List (Nat × Nat) := [
  (0x70c55264a628ce0e6024283808080808080ff, 0x18c840),
  (0x70c55264a6294d0e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55264a6298c8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55264a6494c8e6024283808080808080ff, 0x188840),
  (0x70c55264a64a4a8e6024283808080808080ff, 0x188840),
  (0x70c55264a708ca8e6024283808080808080ff, 0x80e0010480041400106),
  (0x70c55264a709498e6024283808080808080ff, 0x1ce801)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok16 : ∀ p ∈ b16.map Prod.fst, Impossible p :=
  of_valid b16 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst, b5.map Prod.fst, b6.map Prod.fst, b7.map Prod.fst, b8.map Prod.fst, b9.map Prod.fst, b10.map Prod.fst, b11.map Prod.fst, b12.map Prod.fst, b13.map Prod.fst, b14.map Prod.fst, b15.map Prod.fst, b16.map Prod.fst]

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
  if !(decide (2 ≤ p6.countP (fun m => ([70, 74, 76] : List Nat).elem m))) then true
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
private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have hchild : decide (2 ≤ p6.countP (fun m => ([70, 74, 76] : List Nat).elem m)) = true := by
    simp only [decide_eq_true_eq]; omega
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

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 :=
  R38Unit21Proof.solve_all
