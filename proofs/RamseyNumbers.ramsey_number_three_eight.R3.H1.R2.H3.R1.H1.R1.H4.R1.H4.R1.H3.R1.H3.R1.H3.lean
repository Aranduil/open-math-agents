import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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

private def pMasks : List Nat := [3, 5, 24, 40]
private def base12 : List Nat := [127, 1, 2, 4, 8, 16, 32, 64] ++ pMasks
private def pool6 : List Nat := [67, 69, 73, 81, 97, 70, 74, 82, 98, 76, 84, 100, 88, 104, 112]
private def poolN : List Nat := [11, 19, 35, 13, 21, 37, 25, 41, 49, 14, 22, 38, 26, 42, 50, 28, 44, 52]

private def symFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 5, 4, 6]
  | 2 => ![0, 2, 1, 3, 4, 5, 6]
  | 3 => ![0, 2, 1, 3, 5, 4, 6]
  | 4 => ![3, 4, 5, 0, 1, 2, 6]
  | 5 => ![3, 4, 5, 0, 2, 1, 6]
  | 6 => ![3, 5, 4, 0, 1, 2, 6]
  | 7 => ![3, 5, 4, 0, 2, 1, 6]
  | _ => id

private def symInvFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 5, 4, 6]
  | 2 => ![0, 2, 1, 3, 4, 5, 6]
  | 3 => ![0, 2, 1, 3, 5, 4, 6]
  | 4 => ![3, 4, 5, 0, 1, 2, 6]
  | 5 => ![3, 5, 4, 0, 1, 2, 6]
  | 6 => ![3, 4, 5, 0, 2, 1, 6]
  | 7 => ![3, 5, 4, 0, 2, 1, 6]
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

private lemma permMaskFast_eq (k : Nat) (hk : k < 8) (m : Nat) :
    permMaskFast (symFun k) m = permMask (symPerm k) m := by
  have hfn : ∀ a : Fin 7, symFun k a = symPerm k a := by
    have h : ∀ j : Fin 8, ∀ a : Fin 7, symFun j.val a = symPerm j.val a := by decide +kernel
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
  | 2, m => ((m &&& 4) >>> 1) ||| (m &&& 121) ||| ((m &&& 2) <<< 1)
  | 3, m => ((m &&& 36) >>> 1) ||| (m &&& 73) ||| ((m &&& 18) <<< 1)
  | 4, m => ((m &&& 56) >>> 3) ||| (m &&& 64) ||| ((m &&& 7) <<< 3)
  | 5, m => ((m &&& 32) >>> 4) ||| ((m &&& 8) >>> 3) ||| ((m &&& 16) >>> 2) ||| (m &&& 64) ||| ((m &&& 7) <<< 3)
  | 6, m => ((m &&& 56) >>> 3) ||| (m &&& 64) ||| ((m &&& 4) <<< 2) ||| ((m &&& 1) <<< 3) ||| ((m &&& 2) <<< 4)
  | 7, m => ((m &&& 32) >>> 4) ||| ((m &&& 8) >>> 3) ||| ((m &&& 16) >>> 2) ||| (m &&& 64) ||| ((m &&& 4) <<< 2) ||| ((m &&& 1) <<< 3) ||| ((m &&& 2) <<< 4)
  | _, m => m

private lemma permMaskBit_eq (k : Nat) (hk : k < 8) (m : Nat) (hm : m < 128) :
    permMaskBit k m = permMaskFast (symFun k) m := by
  have h : ∀ j : Fin 8, ∀ x : Fin 128, permMaskBit j.val x.val = permMaskFast (symFun j.val) x.val := by
    decide +kernel
  exact h ⟨k, hk⟩ ⟨m, hm⟩

private def permMasks (k : Nat) (ts : List Nat) : List Nat :=
  sortNat (ts.map (permMaskBit k))

private def base12Val : Nat := 0x5060283808080808080ff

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
  let r := canonLoop ts 7 7 (pack21 (permMasks 7 ts))
  (r.1, base12Val ||| (r.2 <<< 84))

private lemma canonPack_spec (ts : List Nat) :
    ∃ k < 8, (canonPack ts).1 = k ∧ (canonPack ts).2 = pack21 (base12 ++ permMasks k ts) := by
  have hloop : ∀ (n bk bv : Nat), n ≤ 8 → bk < 8 → bv = pack21 (permMasks bk ts) →
      ∃ k < 8, (canonLoop ts n bk bv).1 = k ∧ (canonLoop ts n bk bv).2 = pack21 (permMasks k ts) := by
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
  obtain ⟨k, hk, h1, h2⟩ := hloop 7 7 (pack21 (permMasks 7 ts)) (by omega) (by omega) rfl
  refine ⟨k, hk, h1, ?_⟩
  simp only [canonPack, h2, pack21_base12_append]

-- Certified Unit21 proofs
private def b0 : List (Nat × Nat) := [
  (0x52a3324c668c94a65060283808080808080ff, 0x406400c0e00a108100d00181c014210041323a0080d060004280010c00041400106),
  (0x54a52634368c96295060283808080808080ff, 0x5090028180140c00610803025ac020181820c0c08158800ac10004280010c00041400106),
  (0x54a52a4c568c94a65060283808080808080ff, 0x2032006070050840806800c0e00a108020980d060004280010c00041400106),
  (0x54a52a4c668c54a65060283808080808080ff, 0x230a0080c402842046140201a0080c402842008266640200d88006c10004280010c00041400106),
  (0x54a52a4c668c94a55060283808080808080ff, 0x9c00c020b100e1201245019a0d6020a630180006198c0606020a000c30098881f8056b08295a414ad02a628140203267001017880090620063007e104e5822333024e00601058807090092280cd068ccc0817880024626020a6301833800809062001861804484012408c18602500248a0124440030c300c1381411c0144c04140260a30128320111000a8ce002400a8812450092220018618060820118080682800e010190170c0e048260248013050082c440094310a138120980848e01220403408830b201101008c0018638028b20111000a8080460c0c60441840321800d0c0248a200150080687005164003200544408c4314881c0c4262432220c20190c00686012451000a80403438028b20019002a22004a000c30080c86011408046180608a00380321205309019580124440c04c0329151908cc502823323ce0020045300ca44053220602602488800619cc42005c300230601a2c0601122800e00e120064240806802032004920024840a612032b00248881809806522a321198a050466479c004008a60194880a6440c04c04911000c33988400b8600460c034580c02245001c01c2400c848100d00406401409004920050859c020004280010c00041400106),
  (0x54a5464c664b14a65060283808080808080ff, 0x1206005084048480240c00a1080209999004004280010c00041400106),
  (0x58a52634568c94a65060283808080808080ff, 0x142c10),
  (0x58a94a4c664a53255060283808080808080ff, 0x124c10),
  (0x61a5324c668c93195060283808080808080ff, 0x1428280204c6820602690a4108560a020140e4821080503809a422800e0081331a842a14143010c582840104c40ec408918156a806974034aa4187520da6801c3823041a200186020988c05045001c07024200290401240806801026400308801300204c80061040230080c80281c90421180862c04845001c011a401019000618a11223010c0201a33c802965056d2040209881d88112302c7420b87046d34009e0408552181305000618023420203202098a1548604c1400186008d08100d0082620102656a806974034aa4187520da6801c382261610e5021940071380c09002c891810201a0080c80141200a11778007b44035a209cf0806584113c0080e060004280010c00041400106),
  (0x61a5324c668c94965060283808080808080ff, 0x80c85001c04034140070020589d0204e80258a802c4405228409140848a009220180d060004280010c00041400106),
  (0x61a94a4c664a531c5060283808080808080ff, 0x2880e520188b7009363009a181011188018c001418cf020e38184c382b8e04312e0a945050a2038014180460a47a407180c6605120248a520488b70098a0620063032818004098cb4206d01062118c018c008c14010260050a0050385b10505c0676c007b42015a1046d0024921024902124802004280010c00041400106),
  (0x61a94a4c664b13195060283808080808080ff, 0x1e1803d0d01486c0ec3204da020650304821080d0280680cc742081a112c2607de001db100e788076a40396209d2901768402b4208da004004280010c00041400106),
  (0x61a94a4c664b14965060283808080808080ff, 0x12120090312280268840344081220185100c004280010c00041400106),
  (0x61a94a4c668c948e5060283808080808080ff, 0x201a0080c80101cee800f31085ba800cd4206e01048a1024502122802004280010c00041400106),
  (0x61a94a4c668c950d5060283808080808080ff, 0x4cc443004c521a0250b0428506062611208420203200a0533a403dc2006e00202098802430a1412041310390300d0c15e8014e904c84c8e41025441226e0045105800061921a0250a0c01b01398843cc220c4130004860100d1de001dc900dd8406bc20373101d8980e64826ac20b333006e0100c4c080d88006c10004280010c00041400106),
  (0x61a94a54668a53195060283808080808080ff, 0x5c10),
  (0x61a94a54668c948d5060283808080808080ff, 0x21d88204c14061b00c445006484028420142100a048098294c2601888a510580c0829cc421c4130010190104c401218009097f0007e8203f4081cc904dd0415b80400bc10004280010c00041400106),
  (0x61a94a54968a53165060283808080808080ff, 0x631800186500589820480446200630023060040980281c0403400a07002058cb020658044d240268204e14208a420452042290040b00c004280010c00041400106),
  (0x61a94a54968c930d5060283808080808080ff, 0x67002038110082c40e00c04131008d099c00808262011a1008132cd20327901934a0c3a50667200b1c116601202098804684cc06030212181052638233381004034010193104c1b14033020a330180100d180262670020c4c081c0880e00c0413100486002425ee001f3080e2c826cc20a0e060004280010c00041400106),
  (0x61b14a4c668a53165060283808080808080ff, 0xa4c10),
  (0x61b14a4c668c930d5060283808080808080ff, 0x42c90c022380030c011a1010190104c401218010260209880243008068ef000c6c826bc2015610499980178010626040e060004280010c00041400106),
  (0x61b15294664a530d5060283808080808080ff, 0x1008c8006120124011829000c2080460280b00e2280780c0248a5389061d4830e341780484e8c02b4480c0428502122012401182984c10a01310031800a4840204ca01313c0243f0042a04149d18020124011829e84210403200a07009084048120140e0121080243001212fd000fe0206a64137a1009d08245cc00f400807302004280010c00041400106),
  (0x62a52634568c949c5060283808080808080ff, 0x2501c12004c00b09026120100d0040640c07101b4400ca24404a22810902702009828028123018a1452080b03804c14020b1180c50c04382da093010e10128807c2002a180413100a1080283040092f2082fe0207581003020c10046040a23e0303ac004181840c0c081384009c10004280010c00041400106),
  (0x62a53234568c94995060283808080808080ff, 0x3c10),
  (0x62a5324c568c93195060283808080808080ff, 0x1019180838040646020e285440046900030c50891023120118300e0480140e301070040980806850a88008d2000618a1122046240230601c0900281c04034008131808380142200a093870471c0818e004381401c0820e04040e060004280010c00041400106),
  (0x62a5324c668c53195060283808080808080ff, 0x2c90c940072240880030cc20a13010b0184500da023010c18084802c300584206121005048080c58414248016140070c04306021200b0c016108006180c24204034005048080c40204ccd0024480300b84005c10004280010c00041400106),
  (0x62a5324c668c92995060283808080808080ff, 0x4c440203218a108c0424c041cce02016c824c78200b2180511402e808170846021804034013110080c8a14143590118a840140c4602126020e324867380805b209904e0240c88207055a809a4e04d68824b6412a3303508c161301200385209c0301480105888013020092ce040040230c782008c180260a000c300988802a180503102e108c043008c484e0302400b0a003860218301090201a0006180406400a09005088018c06161002622003180100d00406401124005048044859c004004280010c00041400106),
  (0x62a5324c668c988d5060283808080808080ff, 0x5130184840c241061202004280010c00041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40410000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x62a5464c668a531c5060283808080808080ff, 0x8046181208006196450204034005063e030364303cd0024480301384009c10004280010c00041400106),
  (0x62a5464c668b13195060283808080808080ff, 0x120b0900148400a22416120125120058c012406214006188104c404a420300e10028840124208c2011a4008d081ac100030c41a16808d081ac100da0206c21600381200580c4280300e0201a0801442009250a0a7e0207341001008c30a407c060534018e150070881448030c28406141006604185008198800cc10004280010c00041400106),
  (0x62a5464c668b14965060283808080808080ff, 0x5084028120240c04023080144c0122008166c4417f010399080f80c0f6440332008d130068882244030198800cc10004280010c00041400106),
  (0x62a5464c668c960d5060283808080808080ff, 0x14850038120203202098805030012181898430048b080891004c30211181048150c00324801c09010190104c4028180090c0201a36820bf8081ce0407c0607b82019c004e20820c4c08158800ac10004280010c00041400106),
  (0x62a54664668a53195060283808080808080ff, 0x5c10),
  (0x62a54664668c948d5060283808080808080ff, 0x200512700a32801984084600c10c025020119f80813c9049af000d6c006b202ee080670013882080bc10004280010c00041400106),
  (0x62a92634368c949c5060283808080808080ff, 0x9040e10024b581003010c080c16b020350110880e09040e10024be05021018210046027022410380284200a0c00a04b5801152102181820c0c081384009c10004280010c00041400106),
  (0x62a92634368c96195060283808080808080ff, 0x542208602182008c080c27c0a0556413aa209a8981aa98275c800ae40805604542208602182008c080c27c0a0556413aa209a8981810190104c4aa60987421eb90015c8100281800a110050491f8028f421181820c0c08158800ac10004280010c00041400106),
  (0x62a92a34568c94995060283808080808080ff, 0x3c10),
  (0x62a92a4c568c93195060283808080808080ff, 0x4034308875624200ec4000186010190018c0a161038181180450080c90c863b04881854400b284041626320658240a41285c6404076200050880468546941874a0d1a415c3823c6105c7020638011624040e060004280010c00041400106),
  (0x62a92a4c568c94965060283808080808080ff, 0x634082c50200d060004280010c00041400106),
  (0x62a92a4c668c53195060283808080808080ff, 0x4098c94293008928484802c30c942930089000c3004684a53034d00643a10e812845001c03192000c32a500808c18070b00c0c49340510e84306d01005860184840a02c06a14016108100d001412020314480300b84005c10004280010c00041400106),
  (0x62a92a4c668c54965060283808080808080ff, 0x1408440203100a048020585001ccc81058840b3201162900b14082440300d88006c10004280010c00041400106),
  (0x62a92a4c668c92995060283808080808080ff, 0xd540505c21670011a08194081400186658410c0228a162089182000c30174040a062ce002341030030c5408140203263a10534c139c040c60302858422d2820b842aa482dca401c3823d410519981b41053380419c00450b086301831d082ba20917421f51013344119400c95421aac808c28280ba0205c21670012810280030ca2602448c10140c59c0040018601311142c218c060a040a013050080c800c604e0302400b0a00386018210049270181200585001c300c12002a0401241008c04034000c30080c80141200a11013110018c008068020320089200282402242004280010c00041400106),
  (0x62a92a4c668c94955060283808080808080ff, 0x48906024188006180122202612013050018c1d4804ea082e70010050859c00404831244832810885001c014212848481249070212a0422440130082c59c0083008900a04ac42045001c04034000c300244404064ce010630182c520162810004280010c00041400106),
  (0x62a92a4c668c988d5060283808080808080ff, 0xa26001031004848e260031302004280010c00041400106),
  (0x62a9464c664a531c5060283808080808080ff, 0x1c842305c06012861804440446200630012108028300382c601110050a3140c0b3209709045b040b340800b80c02421008132c8606e1202cd002385801c28411200c004280010c00041400106),
  (0x62a9464c664b13195060283808080808080ff, 0x334008e120289006185080c282061402004280010c00041400106),
  (0x62a9464c664b14965060283808080808080ff, 0x1212009030048180142100a04a3a20bdd001ac882344c01a24109100c004280010c00041400106),
  (0x62a9464c668a531a5060283808080808080ff, 0x6470300186040230c09046041200a12005052e220b33105fc800f6c0071f003931053a181840e0927018c0282f884082e030090850f8414d904d90c0eca2051200c004280010c00041400106),
  (0x62a9464c668a93195060283808080808080ff, 0x18054030312001865c060ce2604c1428200510230a041184a14182005108024a091800601c4005410028942830208c20018620126002a4970183389812410708014420092fc040e68200201194906350a0c62818134050082621014c20126040124400a208046285063140c008068181c802098800619001c248016400310100d0400a210049040233f01022dc1134981cd84102011861082100497c02166c2082dc1189022023060090880204c0240a268031c2c00e120289006185080c282061402004280010c00041400106),
  (0x62a9464c668a94965060283808080808080ff, 0x1008cf8041944c0932c120d40c70301725087b240199020930816640224d2012684093408344c01a24109100c004280010c00041400106),
  (0x62a9464c668c948e5060283808080808080ff, 0x201a0080c80101ca7420f740061f8030f841004280010c00041400106),
  (0x62a9464c668c950d5060283808080808080ff, 0xca022020989b8440082620090c00484a6c20af92016c904bc4c0338008e1600709010c4c080d88006c10004280010c00041400106),
  (0x62a9464c668c960b5060283808080808080ff, 0x11201c0403400a120006189a6090ba0abc5800e2e00e0620cf2007704026702133014ae0a0510580022280641c020b1400310401240281804034100288801441008cae880f7040002228040648b882f78006ea20371301aa8828c4c08158800ac10004280010c00041400106),
  (0x62a94654668a53195060283808080808080ff, 0x5c10),
  (0x62a94654668c948d5060283808080808080ff, 0x2380c1208141800e00447338008c02221800e020988080c94e841a70a0d98501904c0038180192100a108024318c0609040a00e060080c802812041316700118044401218040347f0007e820376101fa040b64826e820a0bc10004280010c00041400106),
  (0x62a94654968a53165060283808080808080ff, 0x8c180140e01210805038048420102632588592c128b609e4a10d50c0f1604134102c58044d2402690200b00c004280010c00041400106),
  (0x62a94664664a53195060283808080808080ff, 0x5c10),
  (0x62a94664668c948b5060283808080808080ff, 0x52850c1183008068ca006402253281081008cce0023a9801c0c4123c11a20b000e05006284028420088a004870104c544160020b100c50a00188080682005104023338008ce42101c0a0105880502401114020327f0007f040357101fc040be0826aa20a07c10004280010c00041400106),
  (0x62a94664964a53165060283808080808080ff, 0x783003c1201e05000b00c004280010c00041400106),
  (0x62a94a34368b14995060283808080808080ff, 0x3c10),
  (0x62a94a34564b14995060283808080808080ff, 0x3c10),
  (0x62a94a34568a94995060283808080808080ff, 0x3c10),
  (0x62a94a4c368a531c5060283808080808080ff, 0x100d00281ce50104d240060225348100403400a0739404134900180894924400922850122242b1cd0440e0a051210c880a274841192846cb420a50303281801ac040281ca5022011188040980b80c260b1c92443030380d42287424b2d083a42094a06060a12305053140900b80c04c2400a070100d00204c04a300270200409804842e50044d04081384009c10004280010c00041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 39375000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x62a94a4c368b13195060283808080808080ff, 0x4024c00813180118200924024c0081318011810184080c12d50454b821ca04038a800c0448e2821d210458981728100e2a003011230a88440508198118e84003489018070094840151403189000c322028430112280922d480e1d086b1302891813280a1800580c4280240c0201a00282401422e50041c4408198800cc10004280010c00041400106),
  (0x62a94a4c368b14965060283808080808080ff, 0x142100a048090908d6090770049b0471a413c9020e48044c8408198800cc10004280010c00041400106),
  (0x62a94a4c368c960d5060283808080808080ff, 0x31302),
  (0x62a94a4c564a531c5060283808080808080ff, 0x491406291240888401240030c08141402250088c42489045070181640604240a3240350620528120144401a240054031488102c50e90512061000c3020504400a49742080e0b21d28324910c7420a5c825686072481465a10628181940c00281c874a0c824515b802d3209ad08234c0a59a84297209b5082ad0c0d9684124814e501000a070100c8e942100a0c0b7044170180204c024212c480b94008b1208004280010c00041400106),
  (0x62a94a4c564b13195060283808080808080ff, 0x394008b1202004280010c00041400106),
  (0x62a94a4c564b14965060283808080808080ff, 0x48480240c012060050840281293608f240839200836202004280010c00041400106),
  (0x62a94a4c568a531a5060283808080808080ff, 0x10e849e5010023120088c40281c006300201a00409820092041311052808292010288c1c0649050809288240c2583042c120a242880234400186040a0a0018925c10e501002f0200503808c18010260201a0050380ce10e4a10728080100d00281c06708725083940419a208e50044d0c08100d00281c06708725083940400b8180140e72808307018503220250c000c30104c5ca0200223100a07004098902288742481118805038080680102660e03334411c200c9a18163e0078620bc380448111003180170180c61204131668820b40c4ca060e5004497043940400b81802231003180118300b80c01026005090028280204c0242147a107b60030f841004280010c00041400106),
  (0x62a94a4c568a93195060283808080808080ff, 0x28b101807002a48800a8001861002910093000c6050b08026908118314e840e50200145880c03801524400541002910093000c6050b08000c301348408c18a7420728100a22c608c480460c00318140c31ca0401810c184488006186141430891500380030c400c600018610029390140082620403400813334411c200ced800b6c804205109b2096020e5385054b8230e9411c981f68401364420e8608204a10125042920400a4fc040ba5086ac20aa9e00924880e4c0fa420839a029208a3250a4030c400c6060016708030118305a062189112c48401d880a1610e5020020988a22c608c485030c328181624103021830891000c30104c40204c04d1166882011831c200c04034026888801480030c308910230600d031c200ced800a002a136412880e01004928584142c400ec4007608085281d2843ca0209064caa3823344112099058904300230601301018c4811403a18208129c2024200527e0205d28422dc11ab0828e4c0fa420839a02b3082c3218c0c03800c602005272028394040c340d108510230a0118312094258904008d100468401618920c101807394040c008ce40500201a00061809a2200c3100318180058da208e10061c4c08030c401514011a1400310018c0400a40c0710230600d031c200ca007020126100150db0214d904860389001500601c0318a412300411840030cc118ac48d02246080186200186020988018c0400a4a0070085241b2442a1610af020b65084801482009204034020989624214e840e502019704162501c200c800e11006881183004942400540180700c628208c244070412301009309022802232060389624200ec400063028584209180208c2011a2008130301c4b121050b080209884012566105fc040f282000061810282e104253a101c881ab1208920a2012508134240030cb30828b7044118300484401026012052801c1001c2481140c0849001500030c08141100290801482009204614012050118314e84038981728101800580806800a0900508b94008b1202004280010c00041400106),
  (0x62a94a4c568a94965060283808080808080ff, 0x39204126810004280010c00041400106),
  (0x62a94a4c568c948e5060283808080808080ff, 0x403401019002039f9001ee800fc4406e620210282f884080a10a1f083cd40066a104ccc039804031302004280010c00041400106),
  (0x62a94a4c568c950d5060283808080808080ff, 0x31202),
  (0x62a94a4c568c960b5060283808080808080ff, 0x31302),
  (0x62a94a4c662a531c5060283808080808080ff, 0xb8c0c070580186806430020188090840204c1718180e0b0030d00c86004031012048040980142800a0c3a508658607d2080e9002448030198800cc10004280010c00041400106),
  (0x62a94a4c662b13195060283808080808080ff, 0x40230401240681400a090201880d0880680c56e002b58015a405d2080e90024480301384009c10004280010c00041400106),
  (0x62a94a4c662b14965060283808080808080ff, 0xa10805024048180242400a048100c40102c97600cba105a2100d102048806144030158800ac10004280010c00041400106),
  (0x62a94a4c664a529c5060283808080808080ff, 0x8890ec48c0940c4401868302910c0c506062401714583810230922103948c0468a10145053b0081480600460a520110c8e062670350b082858080bc200c560302890231100c42408064022311d4844cc6066470378908167013b00814806032381899c0d42c20a062200b1101784011828b7201ae08298148a6d201363001b18101118a900880491406291520090118280446210049020190201182489068050003180118886561133181d20110100c80030cac006490608c0b041038204622000c304c50400c605034126c825a0110204a26804418148818a4408c445031102607290088080640018626c825d2842a142200a0c0050a048184800a808046040e0a21039d804030291520182900895800c920a103350018a84a06826804452011002c4408c4404032000c31364132e84102231003180028300684804c0e20528040944d00a00460a400310028302009204c0e2052810015001428102513402801182820092080463cc806900880684803109020190044900224204c0e20528040944d00a00460a400310028302009204c0e2052810015001428102513402801182820092080463cc8069008806848031090201900902402248024212cc827b0101d8004004280010c00041400106),
  (0x62a94a4c664b12995060283808080808080ff, 0x1209420240c23c1261f0839e041c7420800c30044852091200b0c48e40c1981808c14c7420a9d80142c2005e10011214826080061808c4400b0c284a080c430022421004948260800618802a20310c2002a00448420092080460330301182800c6000a110201933c0129e209df000ed88056e402b620951981a9c80bb0101d8004004280010c00041400106),
  (0x62a94a4c664b14955060283808080808080ff, 0x48480240c0120600508401222014092d4827b0101d8004004280010c00041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 39465000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x62a94a4c664c560d5060283808080808080ff, 0x200a88401254c1028942252011220098032480403200a1200242420092680501400b0100c801212020312dc80566412a530353e0029d8014e405d8080ec0025304106260407c10004280010c00041400106),
  (0x62a94a4c668a519c5060283808080808080ff, 0x200d1092240128c00446280062000c3049121000c400186100688100d126110034220121080283020092200d10922400d0880484200a0c0802482011802144b9082f60203b001126900934204984081384009c10004280010c00041400106),
  (0x62a94a4c668a529a5060283808080808080ff, 0xa91000c310054404a1840054026070409451218407620340280088c400c600460c040e20006186058230a11340220201180981c07620011188018c008c18100490230a0018c00a0624f104c76016b3009369009b1800d8c08140c4068480250c28188880148204a21818c01744000618401a20503108024811830a068200186181608201195980407430005488006182029830a11026071a011008c180503108024820118d00a0040340398081c8840631468044012450006181008c1244803188820704044620248a04023248321d802068a1034028060720062180150c028188207100030c0460c32508cc0b0461422680440402301303806212e4a10497042246080ec4000630000c3140c240621200a1200505013039000c4100490c0c6080344d008804c0e081289a014008c1800a0a080248201180e86003424018848100d0022480112102607200188200921818c100689a01100981c102513402801183001414100490402301d0c006848031090201a0090240224802421564417b0009f9001f8880fc4206e220bd8080004280010c00041400106),
  (0x62a94a4c668a53195060283808080808080ff, 0x5c10),
  (0x62a94a4c668a92995060283808080808080ff, 0x400a410461511110018c001618308c176002200385001c2046240281884012408c182005200318002c31a3803ec0043402808034408068ba0c084870a20098208c2006302ca20e388195800cd1441a8e2083c41a273039b18066a024030c401618c542188024811830016180403463a10434c1ba380350b08448c134510720982ae202040e0818858d0088308c10852409a84a20092680505d0606b820a1008c04624003180100d0022480112102e18002c3000c600511408cc4d424240224204034005048028440030c51d01008920044840030c50909012110028240481451981aac809a01081008cec0025d8406e820bd8080004280010c00041400106),
  (0x62a94a4c668a94955060283808080808080ff, 0x284201409012112e820bd8080ec01049a4024d08126810004280010c00041400106),
  (0x62a94a4c668b11995060283808080808080ff, 0x401a20403408230a001880806820052000c313a412d008404131005862b42086118280062082308429206330330a88005450090300214200a1108024ab42086118230a8808524002a2804818010a1005088401241008cb9082f60200198800cc10004280010c00041400106),
  (0x62a94a4c668b14935060283808080808080ff, 0x121200903004818014210044880502559104ec0027e4007e2203f1081b8882f60200198800cc10004280010c00041400106),
  (0x62a94a4c668c548e5060283808080808080ff, 0x8068100495106124f202a3c118742280a0480203959105ec0027e4007e2203f1081b8882f602000d88006c10004280010c00041400106),
  (0x62a94a4c668c550d5060283808080808080ff, 0xc2600203100484ae43035a10552981f600105f8037610113e08dc8417b010031302004280010c00041400106),
  (0x62a94a4c668c560b5060283808080808080ff, 0x9844080680142400444820118200920140c0201a0022240406293e00dd44044f82371105ec0400c4c08158800ac10004280010c00041400106),
  (0x62a94a4c668c948d5060283808080808080ff, 0x1dc000),
  (0x62a94a54568a53195060283808080808080ff, 0x5c10),
  (0x62a94a54568c948d5060283808080808080ff, 0x1019241028082620090c00a04b980400bc10004280010c00041400106),
  (0x62a94a54668a52995060283808080808080ff, 0x5c10),
  (0x62a94a54668c548d5060283808080808080ff, 0xfc00),
  (0x62a94a54968992995060283808080808080ff, 0x24486008098a041c702064c240a21285e44045020e1c4408140c40142200a0943a507c820a0ba0205c21730010188380a062a0032482112410280481c030a2010131408387110200a11244848018c0916100202600890963823cc04038a801c50400c61006302004280010c00041400106),
  (0x62a94a54968a52965060283808080808080ff, 0x72408269020e1420004280010c00041400106),
  (0x62a94a54968a53155060283808080808080ff, 0x400a490442040249964113410291406500192410880281c024210201a00503804842010267280826920134810004280010c00041400106),
  (0x62a94a54968c530d5060283808080808080ff, 0x6130010188024248f209004280010c00041400106),
  (0x62a94a54968c928d5060283808080808080ff, 0x4490022420112100486002425cc020004280010c00041400106),
  (0x62a94a64368a53195060283808080808080ff, 0x5c10),
  (0x62a94a64368c948d5060283808080808080ff, 0x154104),
  (0x62a94a64564a53195060283808080808080ff, 0x5c10),
  (0x62a94a64568c948b5060283808080808080ff, 0x7e4007e2102cc028020b10230a04013008c18fc004be0824c2c2408262c600628106318090313029040e010588070280e72050250000c308034420098a204273001154c40313029040e00e050080c9f8009dc1048201a1980c03a2221804908026200189cc004553106e0825d8840313029040e51011007028080680203200c508100d020098a2042040a202050404162014090105880222801112fc040c8f0479804007c10004280010c00041400106),
  (0x62a94a64662a53195060283808080808080ff, 0x5c10),
  (0x62a94a64664a52995060283808080808080ff, 0x5c10),
  (0x62a94a64664c548d5060283808080808080ff, 0x10125000619441821004c0109a0084d003818880263c12014092144182880263c120140920103840018610125007030042688006204023100544cc42303b015201100c8440806401409004848118480806401409004848080c5d8080ec0025304100d88006c10004280010c00041400106),
  (0x62a94a64668a51995060283808080808080ff, 0x5c10),
  (0x62a94a64668c548b5060283808080808080ff, 0x170c120030c081c1400311e090144160a20914401301d09007502032110201a00502401112046140201a00502401112020317602000d88006c10004280010c00041400106),
  (0x62a94a64962a53165060283808080808080ff, 0x204c04031008130100c40102cb1882fac007962014b104e1802385080198800cc10004280010c00041400106),
  (0x62a94a64964992995060283808080808080ff, 0x19a0431810c0301a249029109140460a0050894085112b024891114448a21228a0428c5031023050028454802479900cba1074c0927131000630010130044910e94187482e3a104e38225151049981f3010162405cc00458b002c50400c61006302004280010c00041400106),
  (0x62a94a64964a52965060283808080808080ff, 0x403248207004490022423a308bc58018244474c11ab081c5050800619480445020c0089080d0908362958304458c09820500132800186150c4ce9822c102803424008922410380102c8b181004c88162c114112608144821306d08148044034240201900902402248024214d304792041c90041b5000da0406c404e1420004280010c00041400106),
  (0x62a94a64964a53155060283808080808080ff, 0x4612000c32282852280c0140e28106009084100923020e10068a4c608a72098a981c5060940911f048158a40281281141c00281c40054420381021454808418148728102450180030c04612023050090840204c006300d28401184800c600403201204802450012225890172801162c00b1208004280010c00041400106),
  (0x62a94a64964c530d5060283808080808080ff, 0x11091228289520091408500426802031008133184c12281401c8a038980118280030c874a0d2a4171d083ce100e502072801298208b160058a080c48406241031202004280010c00041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 39915000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62a94a64968991995060283808080808080ff, 0x28a8802312011830062480403400850808098ec408046241810716240400c6028a8800850802844014127ca00ba5084e3823cc04058b002c50400c60806302004280010c00041400106),
  (0x62a94a64968a51965060283808080808080ff, 0x802a2181440c0a08144c8302180081624188b12018b9601800627c42040428953105c142681204920c44302180591422d8846ac2202144a9882b2418069420b06100593032588552c13a9209f4a0045a04392041c90088b48045a1022c204e1420004280010c00041400106),
  (0x62a94a64968a53135060283808080808080ff, 0x64418c1185060d194a92194544000619141423860cba88262a606ea4085460472802394080a04180460c44518940830c002c8a8310d8c424d20806318001864505080c6243021818109454c0f94011400640140e7280822922000c608a0a10c0860006180b2600591472808005039ca0200140e000c30100d1153039140600813011850080680403400a070006189962197408d98445a2c40b06209a608cda040018c1149108792082c9806942008c28006300201a002248011229040e0201a00409800c608a4887280839400808c180583100a07009084011220240943e107d60032e841004280010c00041400106),
  (0x62a94a64968c530b5060283808080808080ff, 0x8132083c1001c2088c12002a080148400a4080490201a00222404062b1882fb8006ae20347105004280010c00041400106),
  (0x62a94a64968c918d5060283808080808080ff, 0x146104),
  (0x62a94a64968c928b5060283808080808080ff, 0x6a882626604923230088a73001160c40b06101810c02898014445aa209051144c704667021cc020004280010c00041400106),
  (0x62a94a8c658a53195060283808080808080ff, 0x5c10),
  (0x62a94a8c664b148d5060283808080808080ff, 0x7810),
  (0x62a94a8c668a948d5060283808080808080ff, 0x2422012050104c401218014092e4827b01000bc10004280010c00041400106),
  (0x62a94a8c668b148b5060283808080808080ff, 0x9090048180240c00a1080222802812b8882f60200198800cc10004280010c00041400106),
  (0x62a94a8ca68a530d5060283808080808080ff, 0x140c910814e5010008d10006180281c02c0c01490809084012180403400a0739404110814024210081301b82007302004280010c00041400106),
  (0x62a94a8cc64a530d5060283808080808080ff, 0x1184800c600403201204940444a02220090c00484962405ca004b40822c58016241007302004280010c00041400106),
  (0x62a94a8cc68a530b5060283808080808080ff, 0xf40904162400e6100390c0018640070920830100980460c72802394080051420140e0044480908408c28540315c421540505c2084e50022f180160c11253034c6047281022501805814028a1012108022280204cfd000fc42063f003f8401fc040c7a105f084207302004280010c00041400106),
  (0x62b12634568c93195060283808080808080ff, 0xc1410),
  (0x62b12634568c94965060283808080808080ff, 0xc2c10),
  (0x62b1464c668a53165060283808080808080ff, 0xa4c10),
  (0x62b1464c668c930d5060283808080808080ff, 0x3b804332114349210c4460022380030c011a10201a0080c8082620413100486002424733018f020478010626051200c70240381081c08200e060004280010c00041400106),
  (0x62b14a34568a53195060283808080808080ff, 0x5c10),
  (0x62b14a34568c948d5060283808080808080ff, 0x152183762047c060472c1313182188c80846505ac13ec4007621002f80016c100b602a20420c06110092010282100467e02071d0821b303b600202f0406061030302004280010c00041400106),
  (0x62b14a4c568a53165060283808080808080ff, 0xa4c10),
  (0x62b14a4c568c930d5060283808080808080ff, 0x31202),
  (0x62b14a4c668992995060283808080808080ff, 0xa1410),
  (0x62b14a4c668a52965060283808080808080ff, 0xa4c10),
  (0x62b14a4c668a53155060283808080808080ff, 0xa4c10),
  (0x62b14a4c668c530d5060283808080808080ff, 0xc2600203100484ae420aadc0052608568010626051200c004280010c00041400106),
  (0x62b14a4c668c928d5060283808080808080ff, 0x892004484022420090c00484ab800831302004280010c00041400106),
  (0x62b14a8c668a530d5060283808080808080ff, 0x800e10044700a485000c4024210048601185008262009093002500a485ac04306e0401210804099ad00356a012b48091f803f018189042180610c030480490080467e02045a606adc00ad0020370400e6051200c004280010c00041400106),
  (0x62b15234368a53195060283808080808080ff, 0x5c10),
  (0x62b15234368c948d5060283808080808080ff, 0x13090018c004064041316b2011d241203818019210048621c4c30089404f04100a8860218804a0080c16b2010104c403242402480101908054410182100463390851d842038180090c0201a35d003ec8000413100486005025fc001c7600fc42051f803f4081c742082f0406060830302004280010c00041400106),
  (0x62b15234564a53195060283808080808080ff, 0x5c10),
  (0x62b15234568c948b5060283808080808080ff, 0x23121009200806880062040a08401196c00467210a3b0840702801114020326960164b20bec800020b100445005025fc001f8840a3f007f01038e841c3e0001f0406061030302004280010c00041400106),
  (0x62b1524c368a53165060283808080808080ff, 0xa4c10),
  (0x62b1524c564a53165060283808080808080ff, 0xa4c10),
  (0x62b1524c662a53165060283808080808080ff, 0xa4c10),
  (0x62b1524c664992995060283808080808080ff, 0xa1410),
  (0x62b1524c664a52965060283808080808080ff, 0xa4c10),
  (0x62b1524c664a53155060283808080808080ff, 0xa4c10),
  (0x62b1524c664c530d5060283808080808080ff, 0x39128d012448c12412251a90587482994c0dcb800a4c1004032004848080c55a040ad002385040626051200c004280010c00041400106),
  (0x62b1524c668991995060283808080808080ff, 0xa1410),
  (0x62b1524c668a51965060283808080808080ff, 0xa4c10),
  (0x62b1524c668a53135060283808080808080ff, 0xa4c10),
  (0x62b1524c668c530b5060283808080808080ff, 0xa0734b004a141458b08448110082c80030cd2881008d08b4050a0412602141400b00222404062d2881000c30046845a028502093010a0a005808068020310044500409925303d2e00293040626051200c004280010c00041400106),
  (0x62b1524c668c918d5060283808080808080ff, 0x224608616020260a53a104b6412633038b08ae13040425041008cfa040cba104b245263243060160c4460022380030c4e21201309191090e12085020900588942830b1510402507c02272403ac84607090401b1094082408c4800b11371080018c05b20995424c680764508433818071240c4460100d0cd4218b08a810191c284133110914884884501c4c11e104ae00218c90e4422431118280160044700061808068020320209886262002142ae020530181c282031302004280010c00041400106),
  (0x62b1524c668c928b5060283808080808080ff, 0x44ac6e021802622003180180980a062020b1612111918200e16050211005489808300406440250201243e011223703ae004440130082c55c00860214687042980c0a9c111598188460820119f80812f104570020f44135c004e6210301062980c11c00c2e006030130082c51c044070b00288a014444040641898236086709088c8c10ae010530182380185c00c0602601058a380880e16005114028888080c80030c918918c4c10024380030c051114701101c2c11004c040340101900449002242c2430023060180980a2280503101019000618c0418e6210570082980c1950152f104570020082c4022420088a00444b2a20bde0019b880c5c4166660031302004280010c00041400106),
  (0x62b1528c664a530d5060283808080808080ff, 0x8c240063002019009024602223011100486002425f8081ad0023850800e6051200c004280010c00041400106),
  (0x62b1528c668a530b5060283808080808080ff, 0x140e28024948184c04182d18401cc200721808c1840248000c320038405142100510201a24aa04c04183818126a033c8106ec42003982000c30c05045a00c0804600a07009084048120140e0121080222801112fc040c94c0c0e6051200c004280010c00041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 36585000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x62b15294368a530d5060283808080808080ff, 0x2239000c40018643a5042ae06cd600381414aa4141fa0007b002a981b37002940c06a028950061a8180050390e845b50020230a0018c0082620403400a072940c0e942195882da8102d400808c28006300201a0104c40204c0f980cf81056012407b003814112f02496c12c0418b50024a8110104c400c6097420cd8414d40c06a060950225280325401808262350145a8080046880030c0140e0201a0050394a06074a10ccc416d40816a00404614003180100d0082620102623f006d4100200a40140e1002a0100d00281c001863a50842ea2317110fc040a1f0440f2216a080b40501203810094080490100520209884014808262010264d84151aa06cd402f9040874c0c1ac0480490b50405882120411810184080c10201a00b0300204c0292102098809024082620090c0048481b82007302004280010c00041400106),
  (0x62b15294564a530d5060283808080808080ff, 0xd1018688094a01100503805818040320081312a226c042800b14003180146c00281cf8048c38d05518400a3600398200e83140828110920460a00a0700468928084874a09cc8240b030732091a981caa4169d082572092a98181cc10074182b305d0448448c11a8185888c06884101cc1007418a04140460a280250040994a0608044a28025005039000c40884c016062940c00281c02c0c402251401280204cf904094580a501090208c08144040a0820510102825004a281050006196a040e7400c3a5071d082572092a981e3a0175420ba880468904344808040980524208144040a090092008c2400630020190a04440281c0242101204805038048420090c00484ad400807302004280010c00041400106),
  (0x62b15294568a530b5060283808080808080ff, 0x2f6003f1081b50101a80a0661320a06404131003182001888049010052008d10050387a208b5002140888104c40ce405004a00318100921001c2998c0c7a1051b8231e14102c0a0081332a2071e1410460c285048050380581404034008132d40116a04001026014508104c5000c4402480802900409805814ee001e7400f2a2076208481046040a20205040281c0242101204805038048420088a00444bf400337101fc040ccc4162e60007302004280010c00041400106),
  (0x62b15294652992995060283808080808080ff, 0x9c10),
  (0x62b15294662a530d5060283808080808080ff, 0x63050a0018802c2c4024800a070006198e841602140321800b030052420403101210802431ac402380440209a0801501008c0161601e4100e6088049003c0a01e03398086a042406430014908024240806202421008132e41017200403981448030198800cc10004280010c00041400106),
  (0x62b15294664a528d5060283808080808080ff, 0x7202),
  (0x62b15294668a518d5060283808080808080ff, 0x7302),
  (0x62b15294668a528b5060283808080808080ff, 0x7302),
  (0x62c3529465298e195060283808080808080ff, 0x9c10),
  (0x62c35294658a4c965060283808080808080ff, 0x6c10),
  (0x62c35294664a4e0d5060283808080808080ff, 0x7c10),
  (0x62c35294664b0c8d5060283808080808080ff, 0x7c10),
  (0x62c35294668a4c8e5060283808080808080ff, 0x6c10),
  (0x62c35294668a4d0d5060283808080808080ff, 0x24240120a089240207051a80cf80c04e0112b00198014408046600703582835b009521a1de0023092818014202c0c01490af001180182112501c0280805447000c100d110524804848201a29c00660060a7420ac8222bc0020402310a646c826002c0c0201a26430a103828d4067c060270019801829d082de00101bc000d6020120a000c30104c40481204131004860024245b209fd000b64826f01000dc10004280010c00041400106),
  (0x62c35294668a4e0b5060283808080808080ff, 0x7008458849a0030a00188720908802602a120100d120064c0c48016050158107008402c0a0121080483004812e6420fc42070b101b1181dc880fe040150644082620750423058ff02000a8480403428058b0b02005814024210090600222801112d8882de0202f001185900c2c20614408158400ac10004280010c00041400106),
  (0x62c35294668a8c8d5060283808080808080ff, 0x70994e01411401c8e1068748359644184940c00e0320980068308089200186202248090880030c0240a23e8052a604103829e2024e003300304024120090932c809384c20c42c380500446483a41a9530200186040e0a78808024120090932c80ab00193800cc00c11c0213f80028fc016d900ed0607e0301bc1016c904ed0416f01000bc10004280010c00041400106),
  (0x62c35294668b0c8b5060283808080808080ff, 0xdc0a0440131206855c4086760033a80000618a3902bc00460050819810aa123c0c48000c314720578008c00a100d05006244048180121100904be2103b1181dc880fe0402a8831b8140062140201a1402c520c1467500000c3147205f8100bc00460050806828031220240c0090880222801112fe000f70805bc402dc209d8882de0200198800cc10004280010c00041400106),
  (0x62c35294c5298c965060283808080808080ff, 0xac10),
  (0x62c35294c6498c8d5060283808080808080ff, 0x200308080980030c9404214d201e4503742093a904a2e40d076072c00c8a4067c8205ae403f4081c64a0cb241799082d5209f60805b0100a64056c004d408214d800a682053208004280010c00041400106),
  (0x62c35294c64a4b0d5060283808080808080ff, 0x1d48431a81495182180c8a750080ac2805606008ca0046453a105c2981145822f4801a81020101634c824e48212804460134254820040591081c8840e1880a2f480050418601310230535020580142310140080b2210380581802921012108090257a4002820c30098811829a8102c00a11880a0040591081c02c0c0149080908401218009095a8082d4009a81044ad002560412a40472420004280010c00041400106),
  (0x62c35294c6898c8b5060283808080808080ff, 0x1fc001),
  (0x62c3624c66898c965060283808080808080ff, 0x62410),
  (0x62c3624c668c8b0d5060283808080808080ff, 0x80b0104c4012180120e181048022380030c01191010190104c4012180403477800543405dc801e6420c78010626040e060004280010c00041400106),
  (0x62c3629466898c8d5060283808080808080ff, 0x60060820119f80814e904b2f003782013c004ca180650410178211400c004280010c00041400106),
  (0x62c36294668a4b0d5060283808080808080ff, 0x1189000c600090c0201a300381f0181c00c26006086410840490080467e0207990828d30366e004e80101b8203200c004280010c00041400106),
  (0x62c362a465298c965060283808080808080ff, 0xac10),
  (0x62c362a466498c8d5060283808080808080ff, 0x1013100185801822024802305300304800c22024802305006830024220090c00904bf8003f8081c64a0c7241759082b5209de0804f01027800994300ca08218d080c68211400c004280010c00041400106),
  (0x62c362a4664a4b0d5060283808080808080ff, 0x800c2080464680330928180142ad08281210804650202a201b84000c33003051a00c0462200318006e080360c00b11000c304054408c440460a01204802424800c208046008ca000619801828d0060281a0c085032028202480402308094008064fd000fe0207990803200c004280010c00041400106),
  (0x62c362a466898c8b5060283808080808080ff, 0x1013300285801420088a00444bf8003f80815e104650c03282091400c004280010c00041400106),
  (0x62c362a4668a4b0b5060283808080808080ff, 0x4e80230a2043200c004280010c00041400106),
  (0x62c362a4668c868b5060283808080808080ff, 0x3302),
  (0x64c5529435298e195060283808080808080ff, 0x9c10),
  (0x64c55294364a4e0d5060283808080808080ff, 0x7c10),
  (0x64c55294368a4c8e5060283808080808080ff, 0x6c10)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 37485000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x64c55294368a4d0d5060283808080808080ff, 0x11d2826b409b4904d648266213290142f0044089243d0081480602024c03f4010018840498a4030240510088c408262a40144022615520a30492112487a0102900c090144024a2011188104c5480482024c03f400809302e521ac904ad841060245e0088f4010520182011300806820054020d9120289000c8041b20c0490100d0ba10501212009050401480826240062020988100d01d303080c20406081c6c0224a000d24080290829241028c1929003488818c440241405426009488809300e360112500069204014841492081460c94801a4440c6220120a02a1300cac0025220462424051200190800c4080c1520120100d0052424b888a40510050c80806800630656043d00119501255092c5504e9ac014960818092454c0a00584402a220b4103f40082d04402a280161630d0404a446242802231004470018c0800c4a4b043a90812a60494092480614022600a484ea1213120c05d04d2028832114d4022525821d48400c660040347a0021d00c0414924044a0892804412870282381112aa4141fa004fc0127b00d5480caac0655303a6b002d8413d0008346838044c0c124860245e8008ca809454c082e8269014475402100a8860248301220063063e005011288f901c6c20a5e0450f82297111f40100230a0018c00806800b112e84141bc001018206b01009050006180806802c0c02098809024082620090c00484bd01000dc10004280010c00041400106),
  (0x64c55294368a4e0b5060283808080808080ff, 0x3c4415d00c0a0064052300111880a28427413028a152012015090ac161a5184b44434c89460f3082125004424800619008988044c040608100d1e80204ac081c0c09232083012248c0a0c04880a284011140088952a02015810918141809101450809084024180088a01204bd0101e80084a882254408158400ac10004280010c00041400106),
  (0x64c552946528ce195060283808080808080ff, 0x9c10),
  (0x64c55294662a4c8e5060283808080808080ff, 0x6c10),
  (0x64c55294662a4d0d5060283808080808080ff, 0x1f0080),
  (0x64c55294664a4c8d5060283808080808080ff, 0x6c10),
  (0x64c5529494c8ce195060283808080808080ff, 0x24280120c009060028440141219e08fa0203d00805360029a1014d040186080c302004280010c00041400106),
  (0x64c552949528ce165060283808080808080ff, 0x63420),
  (0x64c5529495298c965060283808080808080ff, 0xac10),
  (0x64c5529495298d155060283808080808080ff, 0x86880030c8cb0161011008099b80832024c5940880903898112cc1812e8409302240030c020260228639940299303b20147128268b41267121c218261011308018025228c981d944831928098910b381099d085354229ac10ce50063290008098084620018614580ba15036702133a10a6a845358219ca00c652079008031121e00a08c508003182304258404402026009090048281d30303416610110050c80404c00630009090024500122202026022108e6841e4080004280010c00041400106),
  (0x64c5529496298c8e5060283808080808080ff, 0x3da00fe0207e21027a421f2040616100158400ac10004280010c00041400106),
  (0x64c5529496298d0d5060283808080808080ff, 0x26930f9010080930200a40804900588800619ee0017d2009ad0869a4424f22147c8086f405752005bc0177080bb8084dc842be101fc0409e908404828012180de08d348255c20be4080004280010c00041400106),
  (0x64c5529496498c8d5060283808080808080ff, 0x1ec000),
  (0x64c55294a5294c965060283808080808080ff, 0xac10),
  (0x64c55294a6298c8d5060283808080808080ff, 0x542100d06004824080622820e79010064a080ba02c20240c1090608280a84201a0c009048100c40404caa904ff0004024314d209f2040652100158400ac10004280010c00041400106),
  (0x64c55294a6494c8d5060283808080808080ff, 0x1092008484042420090c004848f4843e8080004280010c00041400106),
  (0x64c55294a688cc8d5060283808080808080ff, 0xc2640212600d0600644408068020a2000c31210280c2640212600d0600644408068020a2000c3020129ac8413531094f04521121ac240f40200309900849803418019110201a0082880030c1820a02098804824082620090c00484bd01000bc10004280010c00041400106),
  (0x64c55294a6894c8b5060283808080808080ff, 0x14c208),
  (0x64c55294a68c468b5060283808080808080ff, 0x3302),
  (0x64c56234368a4c965060283808080808080ff, 0x6c10),
  (0x64c56234368c8c8d5060283808080808080ff, 0xc083808262012097d0015e820b692090090c01058862229a008818144080230198181018220248013051580480826201a0c00c8880484401218040347f0007e21024fc01fa04093b087d9001cc840d602002f0406060830302004280010c00041400106),
  (0x64c5624c66298c965060283808080808080ff, 0x62410),
  (0x64c5624c66494c965060283808080808080ff, 0x62410),
  (0x64c5624c66498c955060283808080808080ff, 0x62410),
  (0x64c5624c664a4b155060283808080808080ff, 0x64c10),
  (0x64c5624c664c4b0d5060283808080808080ff, 0x1188800c6030209020190080c40121804622003180c082401212020310080b3bc003ec801e7400f960079908325303b2e001930433400831302004280010c00041400106),
  (0x64c5624c668c898d5060283808080808080ff, 0x5041c00630282449ac04a0212404131378015ac20b61c0202622003180e682073110909211cc0600c2880030c6f002a78413180c121a02ce0020209880424404064ac904804860c2444040646f002a78412434059c0041888c020988022380030c01091004860100d1de001ee4007321033808031302004280010c00041400106),
  (0x64c5628c65298c965060283808080808080ff, 0xac10),
  (0x64c5628c66498c8d5060283808080808080ff, 0x62420),
  (0x64c5628c664a4b0d5060283808080808080ff, 0x1fa001),
  (0x64c5628c668c868b5060283808080808080ff, 0x3302),
  (0x64c5629455298c965060283808080808080ff, 0xac10),
  (0x64c5629456498c8d5060283808080808080ff, 0x31070102c4b41155a00efc020f99080bc10464620250c10018c053410298094409080868804342e5420ac8457080900c41c040b12d04556803a04342f8048fc020f99080bc10464620250c10018c05341029809440908080980030c29901020190c08280362001b0400d808809200360220248040a2020504530128812118105008098024120090900486358081ac004004280010c00041400106),
  (0x64c56294564a4b0d5060283808080808080ff, 0x35400915202004280010c00041400106),
  (0x64c56294568a4b0b5060283808080808080ff, 0x1fa001),
  (0x64c5629465294c965060283808080808080ff, 0xac10),
  (0x64c5629465298c955060283808080808080ff, 0xac10),
  (0x64c5629466298c8d5060283808080808080ff, 0x15084034180120902018802431c88433021202a10804824012120403101013328101940408a006250030158400ac10004280010c00041400106),
  (0x64c56294662a4b0d5060283808080808080ff, 0xc42202c0c012048100c40121825e10e2a186154c20a360024a213540cd48474d20206b010310880902401212040310080b3f4003cd801e6420c34c0e9b801b2080d90020c8030198800cc10004280010c00041400106),
  (0x64c5629466494c8d5060283808080808080ff, 0x1092008484042420090c00484b70101b8004004280010c00041400106),
  (0x64c56294664a4a8d5060283808080808080ff, 0x4450022220111100486002425fa001e6420c1cc0f70101b8004004280010c00041400106),
  (0x64c562946688cc8d5060283808080808080ff, 0xc888c08486041401a0c00447000618041420090c023120018c004142d403008068804a280111c17212a1060b201101008c961301810500223860424210492f04137000808c4800630010510104c40341801911004860100d0082620090c00904ab2413fc0018e904901243701000bc10004280010c00041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35820000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x64c5629466894c8b5060283808080808080ff, 0x1f9001f8840878c2403284172190b9818388601c8500ec0807620410a08018c02a16501a0a63a1055c2828e94163c08ae44141185004a1843c09a3850e38433152180611421cc0d0e286c3c10c20a1071c244630415619dc0040318601cc4194208c742098109084124800c401a0a4718241dc000ec408206164022004c30b11850090e000c31001881008cdc00241030900189040c2400626321272103008c18006305a9087a21221d3098a184250430c4a40035040018608068b7001194208c8044640030100d1a8060400e10201a170018621a0118c100d0516230a4bc11500701012808092008c4804034410a22085040ec4021049003180809209c40d400e105c84c542ca0c164076082d441720110801c2800640098600061904282d4022009490841244049040062280190c0848011120088a78030d001881008c0129261050af0840631021801634424f500c1f108121049101241401c0801c20460c101280841242a465400e128019004a48420922024800d05370008200a4302120201a0048240111201211023120018c008068021240090480222404242dc0406e0100c684063410004280010c00041400106),
  (0x64c56294668a498d5060283808080808080ff, 0x2820e200310022380030c046141e9084b6813900c07d010b822406460804944001863e80141bc00103825d0826e0010104c400c600b981d66026b241205818081c1200310018c1f8800a6d002e841170048604149c00633808ef201339209dc0040c8430dc842a006427a10816060022380030c04034023120c4844a006427a10816060022380030c040340149081185000c60040340084900424408262024090209880243001212fd000f360049f803cc841a6e00101243701000dc10004280010c00041400106),
  (0x64c56294668a4a8b5060283808080808080ff, 0x2011300121c0804608068a00585b800400889028188a6830051424006218109000619f10813da009e90869181008c2820248023060018c104a907885099d0448f822c5c1006720003180e68417e001b7200fc4204de80240490a440c6a018319483ac8413721089cc0c09431b8040bd004d68824c2320801c2500702e0030403454628202c0a02859004c31002c2028a1044a48022254e20230212000c30118300360c0090e01450804c300030c8016156882411831000c8d40242007084034408c188006400487000618604243020a0160500a28401114400625e9007e21027b4013d21091d04c1c8c00e422008890111882011808c4839a08028921401c008c480460c400322f40133a208dc0041b90840943000c60022310128600b0280121c028a10031820019001114080460230608094040490588c280487080940011140018608029020119b800423a098111882011808c48bd004ce8823700106e42123e088391800943000c6020248640300100d0474130723003908b201101008c04624012860018c04049028b09028920a6825b8004c80602003101189008c1820250400320100d004812008890121081185000c60040340120480445001112011117e800799083b8080004280010c00041400106),
  (0x64c56294668c468b5060283808080808080ff, 0x3302),
  (0x64c586c466464b0d5060283808080808080ff, 0x1188800c600403201104a80485402420090c00484bf4003f8801fc040fa21073400807302004280010c00041400106),
  (0x70952634568c93195060283808080808080ff, 0xf9040944889e0120a001c00a1110024a001c00234480070005088080c98dc0186e10f17002838212e040781800c08304011810288780c00c0c20606040e060004280010c00041400106),
  (0x70a32a4c668a53165060283808080808080ff, 0x2c180050380141c0460c012108160c00281c00a0e01210804099a4c009260869100a360100b00c004280010c00041400106),
  (0x70a52634368a531c5060283808080808080ff, 0x3000c80281cc50302ac825a86062ba09d5c004ae022898800446202421005060574120826205c06027020090840204c87e00c3e1069b80144c10181820c0c081384009c10004280010c00041400106),
  (0x70a52634368b13195060283808080808080ff, 0x2001c0400925020e180472744811a2422808a544c0fe010a0d608a0c410c043020305000e020a48289436390872ec005720443a10e1a5040d60806d0101a11004099198432808a5464086051141882d504004060840118f2105688825370028380404818a0e086a802154018d1102181820c0c08198800cc10004280010c00041400106),
  (0x70a52634368b14965060283808080808080ff, 0xb1104),
  (0x70a52634368c960d5060283808080808080ff, 0x51302),
  (0x70a52634564a531c5060283808080808080ff, 0x112240088c40281c0063001210802830502180460a40330354100aa304789041122404741a3020c99904fc060460700ab10555c0202e030090840204cf9800eec0069b8030fc01800707c42061f08344c10d50026201806061030302004280010c00041400106),
  (0x70a52634564b13195060283808080808080ff, 0x66408ce0620603140460a0c08326c413d102368c81b0544182225c1902689816230800409988c8000b1430460804098a041c2004962028020505000e02004928107013285018c260a0a1808708118588c205020e10024a001c00204c18106040a0840118762085500650700813224aa00c60a88304448090900204c00a090120629b80341c10d50026201806061030302004280010c00041400106),
  (0x70a52634564b14965060283808080808080ff, 0xa1080502404848c40302840306061030302004280010c00041400106),
  (0x70a52634568a531a5060283808080808080ff, 0xe0b2300c450218aa181d5050e2c287ab800dd0804ae02017018048420403400a073540412f80171882eae002898800446200630012108028280204c8f420eec0069b8030fc0187c20d130406061030302004280010c00041400106),
  (0x70a52634568a93195060283808080808080ff, 0xf2240c370267441009e086898130460b54011f01810814144a30c140c86021c2810c102308090284009280070008d095401808c188c031144888811844009280070012050040983020c081410802335a803ae4001c914e6418475413ae40003509344c0b500c0048142810901a060046858a060580920125081185008c18500160201a00282401422cca10ef80069b8038d421e2e005070406061030302004280010c00041400106),
  (0x70a52634568a94965060283808080808080ff, 0x9088048140240a00a1080502599421de800d3b0061d883ad400c6a1050b04352040b1300588822840306061030302004280010c00041400106),
  (0x70a52634568c948e5060283808080808080ff, 0x71300),
  (0x70a52634568c950d5060283808080808080ff, 0x51202),
  (0x70a52634568c960b5060283808080808080ff, 0x51302),
  (0x70a52a34568a53195060283808080808080ff, 0x5c10),
  (0x70a52a34568c948d5060283808080808080ff, 0x89a11184450080c8c04143000e00a45060419ac0048c130144448118500416256006020988070300324201421004860080c86001c0090c0201a29d8030ec41e2600711083580407130005e086101806061030302004280010c00041400106),
  (0x70a52a4c668992995060283808080808080ff, 0x301092162466381330a0a1c0850604392b8020240e586408164249e20805d01270030c0224e11022800e018833a820b23303c0032140071c220408c18ce00401013004485e1c0090e08670100028458c06070a803850400c61006302004280010c00041400106)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 39420000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x70a52a4c668a52965060283808080808080ff, 0x3808c05001c05114004c880943006848f220138140a9988324442cc80203b100140c400c608f4209d30446c605e44020460c18044bc8205990047009140038040125000e0100490402331a8423aa09f22100201a0140c41ba09e4a107930000d411801620342479040860631263030018646e0243701bc942070091140073320080b320051140288883741201322074300260700264400c6003424012863c88051b208cc80202cc2000618e05020460c02818b120c0c04140150c028188118300141cf2201180453c8204062182800e01884b66202641420342401886009431e41026880a624181226085001c00186498c0fa220a64910d98809905080d090062180250c790409a202989060489821400700061926303e88829c0c42001c02009280070080248201198d421f260003a1800d090062120403400892004485000e010049400380401241008cc6a10f930001d0c006848031090201a0090240224802421493043320409100c004280010c00041400106),
  (0x70a52a4c668a53155060283808080808080ff, 0xdc8408044b0c03206011400186008d08801282009280070301243341001008cc5a10824909364119a020cd004268033140c00d21204831012860018c008c184d006600190050398b12030089140071340500d212011a1244830006180d60204831268030088c404a1800630301053140c00281c02231012860018c0c0414c503000a070100d00204c92a81823060050380030c92981f48417362006491004614003180100d001228009110081300908524c10004280010c00041400106),
  (0x70a52a4c668c530d5060283808080808080ff, 0xc26002031004848e260031302004280010c00041400106),
  (0x70a52a4c668c928d5060283808080808080ff, 0x11240089080448401218009097130038884071110ce0101c4c006260584060004280010c00041400106),
  (0x70a53234368a53195060283808080808080ff, 0x5c10),
  (0x70a53234368c948d5060283808080808080ff, 0x82c4311140461445018b58008ac00c7020c180070104c4038180192100a10802431000e070c0c80c90805084900a280070040608801306001c0090c0201a29d8030ec41a5e006b0080e26007120805e086101806060830302004280010c00041400106),
  (0x70a53234564a53195060283808080808080ff, 0x5c10),
  (0x70a53234568c948b5060283808080808080ff, 0xd88c09002601183185520a4424180070082c4038140403400c5080508401114018a1078584a0125000e0081411002601183007520038b000a0480e24408068c721080e052918406001c0088a0101929d803f808187620eb0080e26007120803e086101806061030302004280010c00041400106),
  (0x70a5324c662a53165060283808080808080ff, 0x12cc00),
  (0x70a5324c664992995060283808080808080ff, 0x284448090380142295421b84c4142a212a143d4a104871013801800c6030b08180860044846029080660180a42001c09c304006301858400c4180224202026387046c780121c10ce0026201800c61006302004280010c00041400106),
  (0x70a5324c664a52965060283808080808080ff, 0xa46130460a024131a20280684802409140073320419900433108192840cc4040806448982008923100c09100c004280010c00041400106),
  (0x70a5324c664a53155060283808080808080ff, 0x48a3101410e84902421008133a601264a10081c254c82409084048120140e468180a0039532090460a595802ca4040030cf9800f6c007e2803e5401080467c4206cb8019b1004d8824930433400988060004280010c00041400106),
  (0x70a5324c664c530d5060283808080808080ff, 0x2400b0080c45042c9260149210b182400c12401c894930804e606023424d0120109a1200580406201026668010e260031302c4030184840c241061202004280010c00041400106),
  (0x70a5324c668991995060283808080808080ff, 0x18c06050889023060090380610ca46040330324740723303a4f00678800403280214202026100262641866141885831818430401240214204034100262001c18c0600403462c08c0c219a31020460c52302338010b6105ce00253700466607dc40007130180848180580610c010a10201a00282401422c5a10f7800793803c9421b4e004870400c60806302004280010c00041400106),
  (0x70a5324c668a51965060283808080808080ff, 0x400381003440030c3014101a111001485001c0242100850840125000e02004c0201a0a00380102cc5a10f6c007b2801c9420b6600493043320409100c004280010c00041400106),
  (0x70a5324c668a53135060283808080808080ff, 0x1000e080660003180118300a02c0583100a07040125000e02004c468180a00380281c04034040e0a001c1f0085c988202c90b340090f241001860d4c0ca50180204c879209928401185000c60040340044900224470308011a10201a0040998106200186285409428449a00c0460c02c18805038048420089101204a1f083db001a7600d3a106d980124c10004280010c00041400106),
  (0x70a5324c668c530b5060283808080808080ff, 0x660180e24206021830109008d0b140c18416048016004448080c4871430090e000c30046858a060c20b02400b0100d0040620088a008130e260031302004280010c00041400106),
  (0x70a5324c668c918d5060283808080808080ff, 0x100d05001c04131008508100d05001c02032670080e260031302c2030184840c241061202004280010c00041400106),
  (0x70a5324c668c928b5060283808080808080ff, 0x89200448471210ce0101c4c006260584060004280010c00041400106),
  (0x70a54654668a530d5060283808080808080ff, 0x230a0018c0082624d006628180046880030c0140e0160600a484048420403400a073140c0b31050292101210804098082620090c0048481b82007302004280010c00041400106),
  (0x70a54664664a530d5060283808080808080ff, 0x23090100c9c802203d80287066340c00281c480163c4063900440446230a0c500188018c0b32094d00601606134018c0122040b1300491a22299a0206028a003180a06443280c189061850484f8220711401c8a468181a2228e141400630140c88650183120c30a0909f0440e228039148d030344450046900281c72a08997041b420808c24006305001893620a0204c0102601490805038048420240900a0700908401218009096680100e60588060004280010c00041400106),
  (0x70a54664668a530b5060283808080808080ff, 0x28e0340a284080682005101210ad88059a008080462680301185000c6004034012049802440281c0242100445002225fa001fc200fb10065d803f808197420fa1086d980007302004280010c00041400106),
  (0x70a94a34358a53195060283808080808080ff, 0x5c10),
  (0x70a94a34364b148d5060283808080808080ff, 0x7810),
  (0x70a94a34368a948d5060283808080808080ff, 0x3a020240a020988024300121287e00c3b107d0101e802005e086201806060830302004280010c00041400106),
  (0x70a94a34368b148b5060283808080808080ff, 0x12120090300481801421004450050258cc00c62107a0203d004188060181820c0c08198800cc10004280010c00041400106),
  (0x70a94a4c6529919c5060283808080808080ff, 0x80070012070110840214200a0c08024b8a841d4020fa800fc5007e2103e1421946087502000c60806302004280010c00041400106),
  (0x70a94a4c654992995060283808080808080ff, 0x400382570060c01c0440a0089080284420092f4a00caf007c284369c0090e087502000c61006302004280010c00041400106),
  (0x70a94a4c654a52965060283808080808080ff, 0x88440440a0220500908402242024094bb0065d08324c1068840344081220185100c004280010c00041400106),
  (0x70a94a4c654a53155060283808080808080ff, 0x110880881402421022050090840204ce1a10f48083e6003f1401f8840f8508649821d2080004280010c00041400106),
  (0x70a94a4c662a530e5060283808080808080ff, 0x12cc00)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 39645000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x70a94a4c662a930d5060283808080808080ff, 0x20092680502400b0a0058080620090c080249a01409002c28016004848100c404814010267b10065b803e842116e08db3003a410031302004280010c00041400106),
  (0x70a94a4c664a528e5060283808080808080ff, 0x789086001a00d0900621202409008920100c80101c59980acc8246e60124c10ec0407600800e60548060004280010c00041400106),
  (0x70a94a4c664a530d5060283808080808080ff, 0x1da000),
  (0x70a94a4c664a928d5060283808080808080ff, 0x11240089080448401218009092ccc056641237300a6600531083b0101d802018981520180198800cc10004280010c00041400106),
  (0x70a94a4c664b118d5060283808080808080ff, 0xe322348c2001d8148304b000d00581202424012060e6602e541152e083c5041e22207311110461340221a00180111c0240c000c300a490313100f422803180c0a24f14107888818c44c0a49005812040320121200428801212010a12dc8056a41237300ec0407600806260548060004280010c00041400106),
  (0x70a94a4c664b128b5060283808080808080ff, 0x400381e05219e04187430d23082418451e84112f089c58403a03a614120342107e0263f0030ec41040b147a1046b82235a10006301ccc04ea4223721018988023110018c061412040320121200449001112011216780253c413be001db100adc8056c41237300ec0407600806260548060004280010c00041400106),
  (0x70a94a54652992995060283808080808080ff, 0x9c10),
  (0x70a94a54662a530d5060283808080808080ff, 0x46883001c18889028d80022380a360800700c4248c0848604141800e040e08401280281c001863c12001ac05ca4210e9818dcc03a40400c86002c0c014908100c4048420090c028d8062224310921800e400380401280281c02c0c3000b120059c206030212181050190c00524200909020188090840204ce904001cc08198800cc10004280010c00041400106),
  (0x70a94a54664a528d5060283808080808080ff, 0x7202),
  (0x70a94a54668a518d5060283808080808080ff, 0x7302),
  (0x70a94a54668a528b5060283808080808080ff, 0x7302),
  (0x70a94a8c654a530d5060283808080808080ff, 0x1108808814024090048481f02007302004280010c00041400106),
  (0x70b12634368a53165060283808080808080ff, 0xc4c10),
  (0x70b14a34368a530d5060283808080808080ff, 0x2940c06a00c0413100a0700b03005242024210048600b4200826215c06814908090840204cc6e000dcc001b82007302c06106030406060830302004280010c00041400106),
  (0x70b14a34564a530d5060283808080808080ff, 0x1c8420),
  (0x70b14a34568a530b5060283808080808080ff, 0x21d882804a0b5010601180088c4015220460c01450809085163410090e0280b002a45000e010046023061009200281c02c0a014508090840204cb88c0bc46011b82372180181c05e840005038048420088a00444bf400273301fc0409cc4146e60007302c06106030406061030302004280010c00041400106),
  (0x70b152946529918d5060283808080808080ff, 0xb302),
  (0x70c34a6465298c965060283808080808080ff, 0xac10),
  (0x70c34a6466498c8d5060283808080808080ff, 0xe22915092100d0a14312000c602024a28f040601285002ce40410300b0801498288201a0c202248018c040494060161002900482401212c0031200309001841008c020266001880484408064fe000fd0207b8200dc1045a9802d4822b800948060004280010c00041400106),
  (0x70c34a64664a4b0d5060283808080808080ff, 0x80641800e0048616641272014c0031012048024243001c01016568082b4008a5a0052c0829480a900c05200c004280010c00041400106),
  (0x70c34a6466898c8b5060283808080808080ff, 0x1fc001),
  (0x70c3529465298c8e5060283808080808080ff, 0xac10),
  (0x70c3529465298d0d5060283808080808080ff, 0x188c4020b44105a080903802414021a262310082d10416820240e00905000619ac84138044026060124841008c400610221080243174020380501c0210108c41008c4006100318011084024140202615c827ec002d53016a904a74c02e81000d302004280010c00041400106),
  (0x70c3529465498c8d5060283808080808080ff, 0x81a8200d21010d1020118800c2021a108068a800d07008440061200308201180404c380422003080868540068020260090480242401218ba00431e807051057400440d411c0210e0018c3a0241d81800c30086880404c01209000c300242408814fe000ef04057a202d53016a904af04153a60174080004280010c00041400106),
  (0x70c35294654a4b0d5060283808080808080ff, 0x11088088140440a0121080243004812390401c8080a40183200c004280010c00041400106),
  (0x70c35294664a470d5060283808080808080ff, 0x52420188a012048024240201c098c820030826320800c220054040232f0009f10810142600a1300a4845b2091d08a81e440062280481200909008070100c978080bc0104a01800661003302004280010c00041400106),
  (0x70c35294664b068b5060283808080808080ff, 0x3302),
  (0x70c54a3455298e195060283808080808080ff, 0x9c10),
  (0x70c54a34564a4e0d5060283808080808080ff, 0x7c10),
  (0x70c54a34568a4c8e5060283808080808080ff, 0x6c10),
  (0x70c54a34568a4d0d5060283808080808080ff, 0x165825d0088b014405606027820205040d602581a00af0245701be80048c130040a08104c400c6002c0c01490802430a9a094e130854c8e304c00de0002d20140c8a1d842058180090c0201a35d003ea80004131004860090259c841fd000e3b0061f8038e841f40400370406061030302004280010c00041400106),
  (0x70c54a34568a4e0b5060283808080808080ff, 0xa081c1884c3a011380089c00c0e00303a00304011810288788c0e33104764120a460022310145080908402418a1251c0324004c442381d2819101605002438011141884c5e8086b48433a809041310048700908401114024097c4206f40133a209fc0807a00104011810288788c08ec82402a4402418040347e8005e220be8080181840c0c08158400ac10004280010c00041400106),
  (0x70c5523435298e195060283808080808080ff, 0x9c10),
  (0x70c55234358a4c965060283808080808080ff, 0x6c10),
  (0x70c55234364a4e0d5060283808080808080ff, 0x7c10),
  (0x70c55234364b0c8d5060283808080808080ff, 0x7c10),
  (0x70c55234368a4c8e5060283808080808080ff, 0x6c10),
  (0x70c55234368a4d0d5060283808080808080ff, 0x10524802c4402522100460201a05701bea800d5402037800203040481206b01009050104c401218009097e80071d8030fc01800707c82071d083e808006e085201806060830302004280010c00041400106),
  (0x70c55234368a4e0b5060283808080808080ff, 0x14a420),
  (0x70c55234368a8c8d5060283808080808080ff, 0x605102008c18086240510a6605e80087400663a1061d882bc10505f0002a98006830101820120902e80803484048140090c2b0515d001894114d40306d00575008894114c003254888ca70269014429981523022918406041c5e08282f800203040ba0201a0c00c88809028024220090c0201a21f803e808005e085201806060830302004280010c00041400106),
  (0x70c55234368b0c8b5060283808080808080ff, 0x3201440806848c2112cc25f06000f30848c812462086021810182181440c0431202840111207121600193190880ea40071246a0113d000810182100467b0804dc412ec209499819b1827d88014c408066040c0430032840806812a0ee3210fd88014c408480a218107006828031220240c0090880222802412a6600531083d010148060181820c0c08198800cc10004280010c00041400106),
  (0x70c5524c64c8ce195060283808080808080ff, 0x9c104),
  (0x70c5524c64c94d195060283808080808080ff, 0x778007e8103f2081b1a10c87043b01009c3004e082260030186100c302004280010c00041400106),
  (0x70c5524c6528ce165060283808080808080ff, 0x2d0a0651308b56005a90084012451302b56000f0c0921039d10405208a704180060396a402560820105081908928c020120c4a3043a2101d1008564802b2101582045100c004280010c00041400106),
  (0x70c5524c65294d165060283808080808080ff, 0xd7400fd0207e4103ac841d56004a3043a21005100c004280010c00041400106),
  (0x70c5524c65298c965060283808080808080ff, 0xac10),
  (0x70c5524c65298d155060283808080808080ff, 0x4828940440120a25011201980288900063075c0075d00373401b5a00caf006ae04347421800707c82071d08363421d56004a3043a81009400c004280010c00041400106),
  (0x70c5524c65298e135060283808080808080ff, 0x4003804012408812d4a01654410c0d05d4004081c4000c3152a04a941201214009063ae00373401a5a10a74416519012bc01ab900d5c0868e84277201080467c4206c68425720954981ca3043a81009400c004280010c00041400106),
  (0x70c5524c66298c8e5060283808080808080ff, 0x12ac00)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 39690000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x70c5524c66298d0d5060283808080808080ff, 0x40124080620090c080248100c402414020267780075d0032bc0135e00f380869c843000e0f9040e3a106d48422bc11d5600750200626049400c004280010c00041400106),
  (0x70c5524c66298e0b5060283808080808080ff, 0x462100318002224080620120c4003804012404342001862a540ba80805002c01214020188022280404c95e008af045526076ac00b5210750200626049400c004280010c00041400106),
  (0x70c5524c66498c8d5060283808080808080ff, 0x1dc000),
  (0x70c5524c664a4b0d5060283808080808080ff, 0x1da000),
  (0x70c5525465294c965060283808080808080ff, 0xac10),
  (0x70c5525465298c955060283808080808080ff, 0xac10),
  (0x70c5525466298c8d5060283808080808080ff, 0xa84201a0c009048100c401218800707500816900894304504600209a006830a089080070080250174040a84201209004848100c40404cea040250030158400ac10004280010c00041400106),
  (0x70c55254662a4b0d5060283808080808080ff, 0x621101606009024080620090c4003804a92601a4880648000c3080545000e01004a7d02079484325c115b082f28883a4040a490406b01282111410280c42202409004848100c40202ce9040148030198800cc10004280010c00041400106),
  (0x70c5525466494c8d5060283808080808080ff, 0x4248021210109080243001212a7210ff0006d58036a421d46006a2103b010188060004280010c00041400106),
  (0x70c55254664a4a8d5060283808080808080ff, 0x2228011110088880243001212d46006a2103b010188060004280010c00041400106),
  (0x70c552546688cc8d5060283808080808080ff, 0x1980601800e28230141121000e0081c4040e08b261200c6031a88004470401280030c020a1004862001c010388081c1164c24178800a66004131004470401280030c04624003180c6a2008c4800630010510082840341801911009088024300806831e08f602001782148060004280010c00041400106),
  (0x70c5525466894c8b5060283808080808080ff, 0xd800c201510128614102808c1820054282243300c1980444a0a228620842124a1144c00322822414108830098006301012602011808c2827181823060094300e842108c1286410201192ac21fa040b70823b00118e841a461003a18004c3000c602024c282303410c146812504220c4c10006194621291e08360033000c83001cb5210fd0204b843240498504601c106339083f0880074303708231d082026180894c28230062430a08c0400620c02604212500c90c00320c0073631039c841f8440003180225300121c108490c02602011948028ec010282242001c0426902024c00986084d20404980130c3600308054404a185040a282243300c1980444a0a228620842124a1144c003228224141088300982024c0402301189000c601094c2821104212404a185040a00a18804c3000c6050448240131300c8941440894c084a614108804a1801431009860018c0a089048026260191282883110c1804c08424802438404980804640038084d2098064480260c0260421240121c50c82016c08032849806448026044a6000618404980804640038291840028620130c00318011830080680894900549020705d8020c0032282240018c0404982005404023020710a19040250903a1801d08440498080460230a004c3000c602a14ca8230009425a08601890903cc080624801524aa0499810b3000c8800c41804c0c0070421256a421fa0409708643a612404980189200549022524103820611405cc0fb0040a0890800705200a0100d0031228007040038141120a08148007028224003284a0814508a15200a0100d00f30218948030188b0c323361028b0c0098602383a04a1806031023060018c16a42113981941070626040806850c41282240809301038820054282300100d000c60057080230601d40405b025042200487060039d80201004a00d050062440111400889044a4802a4810382ec0106001914112000c602024c1002a0201181038850c820128481d0c00e8422024c040230118500261800630150a654118004a12d04300c48481e6040312400a9255024cc085980064400620c02606003821092b5210fd0204b84321d3092024c00c49002a4811292081c10308a02e607d8020504484003829005008068012090044480484408c48006300201a008490024120088901090bb010148060004280010c00041400106),
  (0x70c55254668a498d5060283808080808080ff, 0x2823014108830098ec0102822431d0820581802921012108024308e2615040a0209880b0300524202421100a8a001c0103880088e000c300424401218040347e800420119f20812d904f602001b82148060004280010c00041400106),
  (0x70c55254668a4a8b5060283808080808080ff, 0x40038042124b080cc00b1148c20a343235a10a4014012860018c19c841c7420f290846b8220a0620b981e38184b641253218028a16721040a284f11052f104e32184a461052302a4610003181e300af11052105120031020118d800c58406148c081449031212480262944094108805142c6430d39080094300806804614003180100d0022280111129440860038051420242100888809024a51021800e01450809084022220088a00444bb0101d802052c802960414a20948060004280010c00041400106),
  (0x70c55254668c468b5060283808080808080ff, 0x3302),
  (0x70c552946528ce0d5060283808080808080ff, 0xd302),
  (0x70c5529465294c8e5060283808080808080ff, 0xac10),
  (0x70c5529465294d0d5060283808080808080ff, 0xd202),
  (0x70c5529465294e0b5060283808080808080ff, 0xd302),
  (0x70c5529465298c8d5060283808080808080ff, 0xac10),
  (0x70c5529465494c8d5060283808080808080ff, 0x1f0080),
  (0x70c55294654a4a8d5060283808080808080ff, 0x1f0080),
  (0x70c5529465894c8b5060283808080808080ff, 0x1f0080),
  (0x70c55294662a470d5060283808080808080ff, 0x1f0080),
  (0x70c5623455298c965060283808080808080ff, 0xac10),
  (0x70c5623456498c8d5060283808080808080ff, 0x34e046204d1921830202640038126306b418020248040a08c083804344021a134c40cc0858e189125312b0e24710181000e002026101240205042008c01b080098a002c5003602e460072210358081ac0045a1802d04128184140c10c40302900306061030302004280010c00041400106),
  (0x70c56234564a4b0d5060283808080808080ff, 0x462240038020504808945448a8c88a0092280202c0119143098d5122b102625040e0c88a00b030052420248a0080b0046440121800909792207a910217303e4440503203d50010c2635448a85cc0f9110140c800248a008c8bd50000202c5040e0160600a484048420090c01204bf4003f2081e46007221035400940c20a06086201806061030302004280010c00041400106),
  (0x70c56234568a4b0b5060283808080808080ff, 0x1fa001)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 33660000 in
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

private def has03 (m : Nat) : Bool := (m &&& 9) == 9

private lemma filterPool_count03 {pool : List Nat} (hnd : pool.Nodup) (hlt : ∀ m ∈ pool, m < 128)
    {S : Finset (Finset (Fin 7))} (hsub : S ⊆ (pool.map ofMask).toFinset) :
    (filterPool pool S).countP has03 = (S.filter (fun t => (0 : Fin 7) ∈ t ∧ (3 : Fin 7) ∈ t)).card := by
  have hmap_nd : ((filterPool pool S).map ofMask).Nodup := by
    apply List.Nodup.map_on _ (filterPool_nodup hnd S)
    intro x hx y hy heq
    exact ofMask_lt_inj (hlt x (List.mem_of_mem_filter hx)) (hlt y (List.mem_of_mem_filter hy)) heq
  have hfilt_nd : (((filterPool pool S).filter has03).map ofMask).Nodup :=
    hmap_nd.sublist (List.Sublist.map _ List.filter_sublist)
  have hpred : ∀ m : Fin 128, has03 m.val = decide ((0 : Fin 7) ∈ ofMask m.val ∧ (3 : Fin 7) ∈ ofMask m.val) := by
    decide +kernel
  have hset : (((filterPool pool S).filter has03).map ofMask).toFinset =
      S.filter (fun t => (0 : Fin 7) ∈ t ∧ (3 : Fin 7) ∈ t) := by
    ext t
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, filterPool, decide_eq_true_eq, mem_filter]
    constructor
    · rintro ⟨m, ⟨⟨hmP, hmS⟩, h03⟩, rfl⟩
      have hp := hpred ⟨m, hlt m hmP⟩
      rw [hp, decide_eq_true_eq] at h03
      exact ⟨hmS, h03⟩
    · rintro ⟨htS, h03⟩
      obtain ⟨m, hmP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub htS))
      refine ⟨m, ⟨⟨hmP, htS⟩, ?_⟩, rfl⟩
      rw [hpred ⟨m, hlt m hmP⟩, decide_eq_true_eq]; exact h03
  rw [← hset, List.toFinset_card_of_nodup hfilt_nd, List.length_map, List.countP_eq_length_filter]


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

private def checkPair (p6 : List Nat) : Bool :=
  let c0 := countBit p6 0
  let c1 := countBit p6 1
  let c2 := countBit p6 2
  let c3 := countBit p6 3
  let c4 := countBit p6 4
  let c5 := countBit p6 5
  if !(c0 ≤ 3 && c1 ≤ 4 && c2 ≤ 4 && c3 ≤ 3 && c4 ≤ 4 && c5 ≤ 4) then true
  else
    (treeN.lookup (149283 - degKey p6)).all fun pN =>
      if !(decide (2 ≤ p6.countP has03 + pN.countP has03)) then true
      else certTree.mem (canonPack (p6 ++ pN)).2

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

private lemma base12_in_target (k : Nat) (hk : k < 8) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base12, ofMask m ∈
      (insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {3, 4}, {3, 5}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 1}, {0, 2}, {3, 4}, {3, 5}} : Finset (Finset (Fin 7))) := by decide +kernel
  have hp_inv : ∀ j : Fin 8, ∀ x ∈ pMasks,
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
private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro T
  dsimp only
  intro hTcard hT3 hdeg hsubP hex hbr
  let T6 := T.filter (fun t => (6 : Fin 7) ∈ t)
  let TN := T.filter (fun t => (6 : Fin 7) ∉ t)
  have hT_eq : T6 ∪ TN = T := by ext t; simp only [T6, TN, mem_union, mem_filter]; tauto
  have hT_disj : Disjoint T6 TN := Finset.disjoint_left.mpr fun t h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have h6_pool : T6 ⊆ (pool6.map ofMask).toFinset := by
    have hEq : (((univ : Finset (Fin 7)).powersetCard 3).filter
        (fun t => (6 : Fin 7) ∈ t ∧ (({{0, 1}, {0, 2}, {3, 4}, {3, 5}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)) =
        (pool6.map ofMask).toFinset := by decide +kernel
    rw [← hEq]
    intro t ht
    obtain ⟨htT, h6t⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT3 t htT⟩, h6t, hsubP t htT⟩
  have hN_pool : TN ⊆ (poolN.map ofMask).toFinset := by
    have hEq : (((univ : Finset (Fin 7)).powersetCard 3).filter
        (fun t => (6 : Fin 7) ∉ t ∧ (({{0, 1}, {0, 2}, {3, 4}, {3, 5}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)) =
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
  have hPdeg6 : (({{0, 1}, {0, 2}, {3, 4}, {3, 5}} : Finset (Finset (Fin 7))).filter (fun p => (6 : Fin 7) ∈ p)).card = 0 := by decide +kernel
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
  have hPdeg0 : (({{0, 1}, {0, 2}, {3, 4}, {3, 5}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg1 : (({{0, 1}, {0, 2}, {3, 4}, {3, 5}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg2 : (({{0, 1}, {0, 2}, {3, 4}, {3, 5}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg3 : (({{0, 1}, {0, 2}, {3, 4}, {3, 5}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg4 : (({{0, 1}, {0, 2}, {3, 4}, {3, 5}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg5 : (({{0, 1}, {0, 2}, {3, 4}, {3, 5}} : Finset (Finset (Fin 7))).filter (fun p => (5 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit p6 0 + countBit pN 0 = 3 := by have h1 := hdeg 0; rw [hPdeg0] at h1; have h2 : countBit p6 0 + countBit pN 0 = (T.filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0; omega
  have hd1 : countBit p6 1 + countBit pN 1 = 4 := by have h1 := hdeg 1; rw [hPdeg1] at h1; have h2 : countBit p6 1 + countBit pN 1 = (T.filter (fun t => (1 : Fin 7) ∈ t)).card := hdeg_split 1; omega
  have hd2 : countBit p6 2 + countBit pN 2 = 4 := by have h1 := hdeg 2; rw [hPdeg2] at h1; have h2 : countBit p6 2 + countBit pN 2 = (T.filter (fun t => (2 : Fin 7) ∈ t)).card := hdeg_split 2; omega
  have hd3 : countBit p6 3 + countBit pN 3 = 3 := by have h1 := hdeg 3; rw [hPdeg3] at h1; have h2 : countBit p6 3 + countBit pN 3 = (T.filter (fun t => (3 : Fin 7) ∈ t)).card := hdeg_split 3; omega
  have hd4 : countBit p6 4 + countBit pN 4 = 4 := by have h1 := hdeg 4; rw [hPdeg4] at h1; have h2 : countBit p6 4 + countBit pN 4 = (T.filter (fun t => (4 : Fin 7) ∈ t)).card := hdeg_split 4; omega
  have hd5 : countBit p6 5 + countBit pN 5 = 4 := by have h1 := hdeg 5; rw [hPdeg5] at h1; have h2 : countBit p6 5 + countBit pN 5 = (T.filter (fun t => (5 : Fin 7) ∈ t)).card := hdeg_split 5; omega
  have hc03 : p6.countP has03 + pN.countP has03 = (T.filter (fun t => (0 : Fin 7) ∈ t ∧ (3 : Fin 7) ∈ t)).card := by
    rw [filterPool_count03 hnd6 hlt6 h6_pool, filterPool_count03 hndN hltN hN_pool,
        ← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hT_disj),
        ← filter_union, hT_eq]
  have hfilt : decide (2 ≤ p6.countP has03 + pN.countP has03) = true := by
    simp only [decide_eq_true_eq]; omega
  have hp6_ok := List.all_eq_true.mp checkAll_ok p6 (mem_chooseList (filterPool_sublist pool6 T6) hl6)
  unfold checkPair at hp6_ok
  dsimp only at hp6_ok
  have hle : (countBit p6 0 ≤ 3 && countBit p6 1 ≤ 4 && countBit p6 2 ≤ 4 && countBit p6 3 ≤ 3 && countBit p6 4 ≤ 4 && countBit p6 5 ≤ 4) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle, Bool.not_true, Bool.false_eq_true, ite_false] at hp6_ok
  have hdk : degKey pN = 149283 - degKey p6 := by rw [degKey_eq pN, degKey_eq p6]; omega
  have hpN_mem : pN ∈ treeN.lookup (149283 - degKey p6) := hdk ▸ mem_treeN (filterPool_sublist poolN TN) hlN
  have hmem_cert := List.all_eq_true.mp hp6_ok pN hpN_mem
  simp only [hfilt, Bool.not_true, Bool.false_eq_true, ite_false] at hmem_cert
  have himp : Impossible (canonPack (p6 ++ pN)).2 := SetTree.mem_all certTree_all hmem_cert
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

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 :=
  R38Unit21Proof.solve_all
