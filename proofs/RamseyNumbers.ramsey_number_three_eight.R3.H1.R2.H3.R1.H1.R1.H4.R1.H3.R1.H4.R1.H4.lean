import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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

private def pMasks : List Nat := [65, 66, 68, 72, 80, 96]
private def base13 : List Nat := [127, 1, 2, 4, 8, 16, 32] ++ pMasks
private def pool6 : List Nat := [67, 69, 73, 81, 97, 70, 74, 82, 98, 76, 84, 100, 88, 104, 112]
private def poolN : List Nat := [7, 11, 19, 35, 13, 21, 37, 25, 41, 49, 14, 22, 38, 26, 42, 50, 28, 44, 52, 56]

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
  | 12 => ![1, 0, 2, 3, 4, 5, 6]
  | 13 => ![1, 0, 2, 3, 5, 4, 6]
  | 14 => ![1, 0, 3, 2, 4, 5, 6]
  | 15 => ![1, 0, 3, 2, 5, 4, 6]
  | 16 => ![1, 2, 0, 3, 4, 5, 6]
  | 17 => ![1, 2, 0, 3, 5, 4, 6]
  | 18 => ![1, 2, 3, 0, 4, 5, 6]
  | 19 => ![1, 2, 3, 0, 5, 4, 6]
  | 20 => ![1, 3, 0, 2, 4, 5, 6]
  | 21 => ![1, 3, 0, 2, 5, 4, 6]
  | 22 => ![1, 3, 2, 0, 4, 5, 6]
  | 23 => ![1, 3, 2, 0, 5, 4, 6]
  | 24 => ![2, 0, 1, 3, 4, 5, 6]
  | 25 => ![2, 0, 1, 3, 5, 4, 6]
  | 26 => ![2, 0, 3, 1, 4, 5, 6]
  | 27 => ![2, 0, 3, 1, 5, 4, 6]
  | 28 => ![2, 1, 0, 3, 4, 5, 6]
  | 29 => ![2, 1, 0, 3, 5, 4, 6]
  | 30 => ![2, 1, 3, 0, 4, 5, 6]
  | 31 => ![2, 1, 3, 0, 5, 4, 6]
  | 32 => ![2, 3, 0, 1, 4, 5, 6]
  | 33 => ![2, 3, 0, 1, 5, 4, 6]
  | 34 => ![2, 3, 1, 0, 4, 5, 6]
  | 35 => ![2, 3, 1, 0, 5, 4, 6]
  | 36 => ![3, 0, 1, 2, 4, 5, 6]
  | 37 => ![3, 0, 1, 2, 5, 4, 6]
  | 38 => ![3, 0, 2, 1, 4, 5, 6]
  | 39 => ![3, 0, 2, 1, 5, 4, 6]
  | 40 => ![3, 1, 0, 2, 4, 5, 6]
  | 41 => ![3, 1, 0, 2, 5, 4, 6]
  | 42 => ![3, 1, 2, 0, 4, 5, 6]
  | 43 => ![3, 1, 2, 0, 5, 4, 6]
  | 44 => ![3, 2, 0, 1, 4, 5, 6]
  | 45 => ![3, 2, 0, 1, 5, 4, 6]
  | 46 => ![3, 2, 1, 0, 4, 5, 6]
  | 47 => ![3, 2, 1, 0, 5, 4, 6]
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
  | 12 => ![1, 0, 2, 3, 4, 5, 6]
  | 13 => ![1, 0, 2, 3, 5, 4, 6]
  | 14 => ![1, 0, 3, 2, 4, 5, 6]
  | 15 => ![1, 0, 3, 2, 5, 4, 6]
  | 16 => ![2, 0, 1, 3, 4, 5, 6]
  | 17 => ![2, 0, 1, 3, 5, 4, 6]
  | 18 => ![3, 0, 1, 2, 4, 5, 6]
  | 19 => ![3, 0, 1, 2, 5, 4, 6]
  | 20 => ![2, 0, 3, 1, 4, 5, 6]
  | 21 => ![2, 0, 3, 1, 5, 4, 6]
  | 22 => ![3, 0, 2, 1, 4, 5, 6]
  | 23 => ![3, 0, 2, 1, 5, 4, 6]
  | 24 => ![1, 2, 0, 3, 4, 5, 6]
  | 25 => ![1, 2, 0, 3, 5, 4, 6]
  | 26 => ![1, 3, 0, 2, 4, 5, 6]
  | 27 => ![1, 3, 0, 2, 5, 4, 6]
  | 28 => ![2, 1, 0, 3, 4, 5, 6]
  | 29 => ![2, 1, 0, 3, 5, 4, 6]
  | 30 => ![3, 1, 0, 2, 4, 5, 6]
  | 31 => ![3, 1, 0, 2, 5, 4, 6]
  | 32 => ![2, 3, 0, 1, 4, 5, 6]
  | 33 => ![2, 3, 0, 1, 5, 4, 6]
  | 34 => ![3, 2, 0, 1, 4, 5, 6]
  | 35 => ![3, 2, 0, 1, 5, 4, 6]
  | 36 => ![1, 2, 3, 0, 4, 5, 6]
  | 37 => ![1, 2, 3, 0, 5, 4, 6]
  | 38 => ![1, 3, 2, 0, 4, 5, 6]
  | 39 => ![1, 3, 2, 0, 5, 4, 6]
  | 40 => ![2, 1, 3, 0, 4, 5, 6]
  | 41 => ![2, 1, 3, 0, 5, 4, 6]
  | 42 => ![3, 1, 2, 0, 4, 5, 6]
  | 43 => ![3, 1, 2, 0, 5, 4, 6]
  | 44 => ![2, 3, 1, 0, 4, 5, 6]
  | 45 => ![2, 3, 1, 0, 5, 4, 6]
  | 46 => ![3, 2, 1, 0, 4, 5, 6]
  | 47 => ![3, 2, 1, 0, 5, 4, 6]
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
  | 16 => ⟨symFun 16, symInvFun 16, by decide, by decide⟩
  | 17 => ⟨symFun 17, symInvFun 17, by decide, by decide⟩
  | 18 => ⟨symFun 18, symInvFun 18, by decide, by decide⟩
  | 19 => ⟨symFun 19, symInvFun 19, by decide, by decide⟩
  | 20 => ⟨symFun 20, symInvFun 20, by decide, by decide⟩
  | 21 => ⟨symFun 21, symInvFun 21, by decide, by decide⟩
  | 22 => ⟨symFun 22, symInvFun 22, by decide, by decide⟩
  | 23 => ⟨symFun 23, symInvFun 23, by decide, by decide⟩
  | 24 => ⟨symFun 24, symInvFun 24, by decide, by decide⟩
  | 25 => ⟨symFun 25, symInvFun 25, by decide, by decide⟩
  | 26 => ⟨symFun 26, symInvFun 26, by decide, by decide⟩
  | 27 => ⟨symFun 27, symInvFun 27, by decide, by decide⟩
  | 28 => ⟨symFun 28, symInvFun 28, by decide, by decide⟩
  | 29 => ⟨symFun 29, symInvFun 29, by decide, by decide⟩
  | 30 => ⟨symFun 30, symInvFun 30, by decide, by decide⟩
  | 31 => ⟨symFun 31, symInvFun 31, by decide, by decide⟩
  | 32 => ⟨symFun 32, symInvFun 32, by decide, by decide⟩
  | 33 => ⟨symFun 33, symInvFun 33, by decide, by decide⟩
  | 34 => ⟨symFun 34, symInvFun 34, by decide, by decide⟩
  | 35 => ⟨symFun 35, symInvFun 35, by decide, by decide⟩
  | 36 => ⟨symFun 36, symInvFun 36, by decide, by decide⟩
  | 37 => ⟨symFun 37, symInvFun 37, by decide, by decide⟩
  | 38 => ⟨symFun 38, symInvFun 38, by decide, by decide⟩
  | 39 => ⟨symFun 39, symInvFun 39, by decide, by decide⟩
  | 40 => ⟨symFun 40, symInvFun 40, by decide, by decide⟩
  | 41 => ⟨symFun 41, symInvFun 41, by decide, by decide⟩
  | 42 => ⟨symFun 42, symInvFun 42, by decide, by decide⟩
  | 43 => ⟨symFun 43, symInvFun 43, by decide, by decide⟩
  | 44 => ⟨symFun 44, symInvFun 44, by decide, by decide⟩
  | 45 => ⟨symFun 45, symInvFun 45, by decide, by decide⟩
  | 46 => ⟨symFun 46, symInvFun 46, by decide, by decide⟩
  | 47 => ⟨symFun 47, symInvFun 47, by decide, by decide⟩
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

private lemma permMaskFast_eq (k : Nat) (hk : k < 48) (m : Nat) :
    permMaskFast (symFun k) m = permMask (symPerm k) m := by
  have hfn : ∀ a : Fin 7, symFun k a = symPerm k a := by
    have h : ∀ j : Fin 48, ∀ a : Fin 7, symFun j.val a = symPerm j.val a := by decide +kernel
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
  | 12, m => ((m &&& 2) >>> 1) ||| (m &&& 124) ||| ((m &&& 1) <<< 1)
  | 13, m => ((m &&& 34) >>> 1) ||| (m &&& 76) ||| ((m &&& 17) <<< 1)
  | 14, m => ((m &&& 10) >>> 1) ||| (m &&& 112) ||| ((m &&& 5) <<< 1)
  | 15, m => ((m &&& 42) >>> 1) ||| (m &&& 64) ||| ((m &&& 21) <<< 1)
  | 16, m => ((m &&& 4) >>> 2) ||| (m &&& 120) ||| ((m &&& 3) <<< 1)
  | 17, m => ((m &&& 4) >>> 2) ||| ((m &&& 32) >>> 1) ||| (m &&& 72) ||| ((m &&& 19) <<< 1)
  | 18, m => ((m &&& 8) >>> 3) ||| (m &&& 112) ||| ((m &&& 7) <<< 1)
  | 19, m => ((m &&& 8) >>> 3) ||| ((m &&& 32) >>> 1) ||| (m &&& 64) ||| ((m &&& 23) <<< 1)
  | 20, m => ((m &&& 4) >>> 2) ||| ((m &&& 8) >>> 1) ||| (m &&& 112) ||| ((m &&& 1) <<< 1) ||| ((m &&& 2) <<< 2)
  | 21, m => ((m &&& 4) >>> 2) ||| ((m &&& 40) >>> 1) ||| (m &&& 64) ||| ((m &&& 17) <<< 1) ||| ((m &&& 2) <<< 2)
  | 22, m => ((m &&& 8) >>> 3) ||| (m &&& 116) ||| ((m &&& 1) <<< 1) ||| ((m &&& 2) <<< 2)
  | 23, m => ((m &&& 8) >>> 3) ||| ((m &&& 32) >>> 1) ||| (m &&& 68) ||| ((m &&& 17) <<< 1) ||| ((m &&& 2) <<< 2)
  | 24, m => ((m &&& 6) >>> 1) ||| (m &&& 120) ||| ((m &&& 1) <<< 2)
  | 25, m => ((m &&& 38) >>> 1) ||| (m &&& 72) ||| ((m &&& 16) <<< 1) ||| ((m &&& 1) <<< 2)
  | 26, m => ((m &&& 8) >>> 2) ||| ((m &&& 2) >>> 1) ||| (m &&& 112) ||| ((m &&& 4) <<< 1) ||| ((m &&& 1) <<< 2)
  | 27, m => ((m &&& 8) >>> 2) ||| ((m &&& 34) >>> 1) ||| (m &&& 64) ||| ((m &&& 20) <<< 1) ||| ((m &&& 1) <<< 2)
  | 28, m => ((m &&& 4) >>> 2) ||| (m &&& 122) ||| ((m &&& 1) <<< 2)
  | 29, m => ((m &&& 4) >>> 2) ||| ((m &&& 32) >>> 1) ||| (m &&& 74) ||| ((m &&& 16) <<< 1) ||| ((m &&& 1) <<< 2)
  | 30, m => ((m &&& 8) >>> 3) ||| (m &&& 114) ||| ((m &&& 4) <<< 1) ||| ((m &&& 1) <<< 2)
  | 31, m => ((m &&& 8) >>> 3) ||| ((m &&& 32) >>> 1) ||| (m &&& 66) ||| ((m &&& 20) <<< 1) ||| ((m &&& 1) <<< 2)
  | 32, m => ((m &&& 12) >>> 2) ||| (m &&& 112) ||| ((m &&& 3) <<< 2)
  | 33, m => ((m &&& 12) >>> 2) ||| ((m &&& 32) >>> 1) ||| (m &&& 64) ||| ((m &&& 16) <<< 1) ||| ((m &&& 3) <<< 2)
  | 34, m => ((m &&& 8) >>> 3) ||| ((m &&& 4) >>> 1) ||| (m &&& 112) ||| ((m &&& 3) <<< 2)
  | 35, m => ((m &&& 8) >>> 3) ||| ((m &&& 36) >>> 1) ||| (m &&& 64) ||| ((m &&& 16) <<< 1) ||| ((m &&& 3) <<< 2)
  | 36, m => ((m &&& 14) >>> 1) ||| (m &&& 112) ||| ((m &&& 1) <<< 3)
  | 37, m => ((m &&& 46) >>> 1) ||| (m &&& 64) ||| ((m &&& 16) <<< 1) ||| ((m &&& 1) <<< 3)
  | 38, m => ((m &&& 8) >>> 2) ||| ((m &&& 2) >>> 1) ||| (m &&& 116) ||| ((m &&& 1) <<< 3)
  | 39, m => ((m &&& 8) >>> 2) ||| ((m &&& 34) >>> 1) ||| (m &&& 68) ||| ((m &&& 16) <<< 1) ||| ((m &&& 1) <<< 3)
  | 40, m => ((m &&& 4) >>> 2) ||| ((m &&& 8) >>> 1) ||| (m &&& 114) ||| ((m &&& 1) <<< 3)
  | 41, m => ((m &&& 4) >>> 2) ||| ((m &&& 40) >>> 1) ||| (m &&& 66) ||| ((m &&& 16) <<< 1) ||| ((m &&& 1) <<< 3)
  | 42, m => ((m &&& 8) >>> 3) ||| (m &&& 118) ||| ((m &&& 1) <<< 3)
  | 43, m => ((m &&& 8) >>> 3) ||| ((m &&& 32) >>> 1) ||| (m &&& 70) ||| ((m &&& 16) <<< 1) ||| ((m &&& 1) <<< 3)
  | 44, m => ((m &&& 12) >>> 2) ||| (m &&& 112) ||| ((m &&& 2) <<< 1) ||| ((m &&& 1) <<< 3)
  | 45, m => ((m &&& 12) >>> 2) ||| ((m &&& 32) >>> 1) ||| (m &&& 64) ||| ((m &&& 18) <<< 1) ||| ((m &&& 1) <<< 3)
  | 46, m => ((m &&& 8) >>> 3) ||| ((m &&& 4) >>> 1) ||| (m &&& 112) ||| ((m &&& 2) <<< 1) ||| ((m &&& 1) <<< 3)
  | 47, m => ((m &&& 8) >>> 3) ||| ((m &&& 36) >>> 1) ||| (m &&& 64) ||| ((m &&& 18) <<< 1) ||| ((m &&& 1) <<< 3)
  | _, m => m

private lemma permMaskBit_eq (k : Nat) (hk : k < 48) (m : Nat) (hm : m < 128) :
    permMaskBit k m = permMaskFast (symFun k) m := by
  have h : ∀ j : Fin 48, ∀ x : Fin 128, permMaskBit j.val x.val = permMaskFast (symFun j.val) x.val := by
    decide +kernel
  exact h ⟨k, hk⟩ ⟨m, hm⟩

private def permMasks (k : Nat) (ts : List Nat) : List Nat :=
  sortNat (ts.map (permMaskBit k))

private def base13Val : Nat := 0x60a122242828080808080ff

private lemma base13Val_eq : base13Val = pack21 base13 := by decide +kernel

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

private lemma pack21_base13_append (ms : List Nat) :
    pack21 (base13 ++ ms) = base13Val ||| (pack21 ms <<< 91) := by
  rw [base13Val_eq, pack21, pack21, pack21, pack21Aux_append]
  have hlen : 7 * base13.length = 91 := by decide
  rw [hlen, Nat.zero_add, ← pack21Aux_shift 0 91 ms, Nat.zero_add]

private def canonLoop (ts : List Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, bk, bv => (bk, bv)
  | k + 1, bk, bv =>
    let v := pack21 (permMasks k ts)
    if v < bv then canonLoop ts k k v else canonLoop ts k bk bv

private def canonPack (ts : List Nat) : Nat × Nat :=
  let r := canonLoop ts 47 47 (pack21 (permMasks 47 ts))
  (r.1, base13Val ||| (r.2 <<< 91))

private lemma canonPack_spec (ts : List Nat) :
    ∃ k < 48, (canonPack ts).1 = k ∧ (canonPack ts).2 = pack21 (base13 ++ permMasks k ts) := by
  have hloop : ∀ (n bk bv : Nat), n ≤ 48 → bk < 48 → bv = pack21 (permMasks bk ts) →
      ∃ k < 48, (canonLoop ts n bk bv).1 = k ∧ (canonLoop ts n bk bv).2 = pack21 (permMasks k ts) := by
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
  obtain ⟨k, hk, h1, h2⟩ := hloop 47 47 (pack21 (permMasks 47 ts)) (by omega) (by omega) rfl
  refine ⟨k, hk, h1, ?_⟩
  simp only [canonPack, h2, pack21_base13_append]

-- Certified Unit21 proofs
private def b0 : List (Nat × Nat) := [
  (0x294c9519c3464b60a122242828080808080ff, 0x102610211c002650104a20030c009d40209440132804238041aa0108e0043880056400030c2f4108680a0030c00202c0030c0680c000c3004c9000a280200d0bd0422e92133450b4c825a2c12aa1250d49000ac81026104128801192000c3023c81014c000c30100b2005640211c000c30104a200994081308108e001328082510018607002400618004059f1041400260061800994001860010167a410752282a994104ea03845010268041288108e0001860340600061802648005140100686c8a1154d0b4c825a2c12aa1250d4900326808251008d20015900080b023c8008d200092400ac800405801860f8820a001305aa8056829550a2aa15140145009d40708a0204d0042380018604002617a0840405855c200028a0100ca3a822d2a09a8015000a2aca10600a2812ec041720019b015402801016023480200701a92000924200132280b0e1140aa00c5100a8040581a920aa00500061ac890651e80a0b40001450200701a92000924200132280b0e1140aa00c02344019b004128890ac004382021c1008d200159000618000514e0042001450132080114420046dc820e65105a541252a89550a2843820030c00186010023000a2aca10705c80066c05500a0056400202cf4820ea4505c22808134020944084701c009041288108e000618000c301a0300030c013240028a0080342f41099a285a6412d160955092904a20030c1518c0000c310012ac910705c8090ac0550121026808004c1f4108ba48482510211c000c303801203524010e080469000ac803405002b086951080ac8000c300202c02650001249a3c02d2a0941d80745107a2882211c010023671045a3c0204c8210cd000618004059d1441e8824d47100006188004c04ea04b001aca903d1049b2241d47103c2881215400018620013021c10e0048408a4000a2be208241282409a0084701c00840186004ea00801187d04259c2133411d9808800925014908e218cb0050825052c006a8e1015708031e001ac20aa01104388011a4004ca00401a0100c83524154012046880132080030c41f8128f40006180aac812c01470920380120028a001860409a0104b01000981aa20409840234400564000618944c238012002490e1140aa00c3488a5a2c121aa20066c00680a102610412880030c023440012480202c0101600186021c200803401016043820030c151460a002c380120030c0412c04002647308435841014902094400ac2011a4004ca00030c04382000c300202c08708099c46180c80a71041032205c4242a21014c0100e2006183c00a0a138006452013282a806061380709204b0092aa82101490004920438401006810e2001582505a0011a0800618108e074412639822089300d01800186009920014500401a34c8243524002b20409840438200994041288e8824c856008251010e0801584380120024900202c08f200132808258002b080018600ac20014500202c04ea0384500354408134002650084700056400186000c300061800405808d0408f20104a20056102e905aa021061c2014e1008d0470024006180011441a0289600359420c82484813080264100ac2080094e00422092100061ba2482e1240409a0104b0005609f104170022086680030c004032ec8209c6307320a39c0500024901320ac818610e109600a4b001aa3180558c0309c0384302a80a1014c020960084701a648281340001452001320298004c900024914ea05a641283b002b45081328005640568a10401a59820ca75030149004ea000618100098568a12b414956280006180202c10cd04b00525800d1cc818e24895a0a4ab1401e8a0064d0000c3004058412880d01400a4a000c305e82108708023480056401a03010023400149c228154012108c101324000a2811f8128f40006180a91c01402a00c3000ac8004059650c17086001320a029808130801584084700005144128800145200130825058838392032280e081930482064015c102149009940018600f011405302a808418f000578006a8825808954882008a2104a08099042004600c30542a825800c1aa20026500680a00114401860015900080b1c24802118201584204d000051418f00060130028a0352400cd80aa005348924a55132158070920000a284230410e087002400ac20022888004c40026000a288250404c821002320013082510412c040982104b035208b014c0100236a44155620b74083960035512084008ce12400c78002bc024804c1aa2096003104a0883f0354c8040982147a02180a8e12400014506a882580492c0144098400ac8010068006180870406a8800051441288004920200d000c3010e08010165512084008d0c064709204b009021c415448296003080119c248018f0005780490098354412c006209410200d0354410c054709204b005021c2002b04a0b40023413320a20c02600c3000ac80030c008034301c155014000a291cc119600a180e0aa80a010e100028a0132400092411f81b886088460809905640c3aa860384302029808130401582104b0042380e00440a7400846100051408d202b414d9420c42284e004200145013208011442004669504b845010268041288108e00438200561056829066c0104a2021c1002b080d0140028a100098029280018600a4a0024908004c10cd0384900352408034402650104b008354081340026500847000564001860000c30846080030c04032108c2106a810261002b08d4882d500c0c0710211840d014006180028a0e00489600a4730448251010a300264800ac20200701a03008518001450ad4421aa200871000ac81026085e82140982104b004238004ca0108c2006181c008866823000c3013208098442004620fc08fa084b9843014909002a0132423886354c20a0b4038011040388018600d6100846100560810e200469001328011a081a024)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 36270000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x2a529929a3258ae0a122242828080808080ff, 0x2492a80189a8a1414f09b8827c228089c800574022238302381089e0aa006104830012481e9200c4d02a8029029804130810960023280055402128800c30080b08030c02128200145204248421140402c086120018600944808c900801a205208055402128210944004510021840028a0201600aa808268001860008a20100b0030c02128208682000a280960800186025900080a8824182120a040190424c00030c088b0025820400d08261002aa010944084a08028a001248001450200c805540814c000c300051401006401860109440434400051408c900030c080b20030c0212880014502328001861980122b51090b9855c107e144022d8001ae00894c141640827306600490212400c300f610053880cc01481482209a0084b000964002aa010941006180040542004a20982084a080405404928000c3043410080590151040a60084b00119400061801550205240030c00124810025080b08030c021282000c30128900030c0402c40a41012c80014502128240a600018604009400a2810960004308030c002aa004019104c10425040202a0249400061821a080402c80a8802328000c308149040a410080a800c300145004650004920425800186040268006181029200049201550000618094480018602016205208826800124810960012c800145002aa01094100618010064800522090600618000a280030c8002a0400d000c3008ca040a60001862000a84004c00c30104c1000a2808ca0001860100b04250410d10040190018610298001860086880200c800c3008ca001015084a08030c02004a084982001484009401860109410424c01006400618046500424c1000a400618402610045104009401860109410434800405404b08000c32013084009401860109410080a80961000186086820100b0119400061840261080128030c021282086880080a80961000186086820100b1009842004a00c30084a08212600202a025840030c00030c10d040201602328000c301003402582043440100640061804251012c20040550154020982084a080960801860209a000061821a20080320030c021288096100202a80aa0084a08030c041340086820018600960900054000c3100130012480402c025062001480030c0018620026012c2040094212c0603436600c280e086138030143481a1b30060a068233014104c104250410d2002582012c800030c10930400290018610098401144024940124a0400940186002494080128030c0212c0109410434800964010d040030c012c100124810034000c30100b00941800186000c30100b00961000a280101500aa801192002a8800186550091c451282399cc28808ea0142d00a0298c02c8480e62a804810c2400186198c20c0710aa02240a48084a2021a4008c900154402328000c30088920030c02320801144804c2042510100b0824180186002506084b008009881482015440232081194000514002490100b00551010d100030c0014500805800618046410022880960800186025840080a8806902004a0461100514021a2000186101640430900960810c24200260434800551008ca00464100514001860008a21002500aa21029200061800a280018601194008c9000451084b00030c008ca00030c023240011442128800924780108ad41213a1957041e650422382014f00035c00528620b431e004240261004920ce41045a080f01120520821a2008c900258400aa201190400618010150200c8119040202a021940006188260810d040201640550102920212880464800618005510814c00030c0030c010064088920030c0232080941800186000c30100b10290404b08005140232090292001860040190028a011920004920030c00aa204009408c8201015010ca00030c41304086820100b202a802128800c30205301029040202a00c300051404251010d100061802324000c30814c00030c2052400218402a88025060006180030c0402c40a410434400186008c90025840028a00551008c820030c080129000a48109204019001860119040202a02590000618826080402c1094400618102124080320030c0232080405404b20000c3104c10080588109204019001860119040202a025900049200030c4130402016084a20030c04004c08612001862000a84004c00c30084a21029200186000249400150200680061808682002490080584134004641080128030c0814900030c100d204009401860109440434800405408c820030c0200c88069040348400290200c800c3008c821002500618042510403484002900618102124413080028a0200c800c3008c8201015012c800030c04b04000c3000c300805804a24400290006182006804b20201a4080128030c02108a001860414c0096400202a80a8802320800c3010d10209820061800061804b048002a000618806902004a00c3008422820a6004b200101540544021a0808c820258200186021a20001860801a0200c81192000186025120006180805804b200051426a20fc009111d000c6c06a420fc0090898820f014104c201190404b0820982006180096080030c200260006192310de004888c8202ba0031b001888684c43780121131041e028209840434101190404b0402584000618080580202a01544084b000554002a82)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32895000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x2a529929c32589e0a122242828080808080ff, 0x1f204000861084228030c041308014d0084228030c02004aba104ea820eec011ba002aa0064fa00408058020261f4108061803c0441e00620906084828280381801a0028a00124a000a8800520030c001452000a80402c014d000a68020070006180464820530082610212c01094478c107e40810150408710012c808260802026f9020078088800980202600c3078c104425100030c2002600061882680212c01094108012800a2810e100401951941602a0808ca0014d00438800404c41f81d504180061b74005417000a780205208425040600e22d80180038053400028a100250200c805340100380030c40544102980212c040a4878c107e40813e801dd0012e004be4081011140801c0028a0096404130400c304001520222810038020160028a00030c04b20109410061800404c8005208710043820080580028a0259000a6800404c81f81b308280061aec008a16800c740405410826080a01644e40404450096404130400c30405050028a0018608002a7c8101000a5b8411b3082ee8042ec008b80129f4008200c80404d1e821c000b0400e000a2808ca0014d00028a02007004b2000c300438404258000a2802016010c9042580018608002a0400e000a2808ca0020160028a00964021282010130418a0030c010e0880aa0104d02000a81003802590000a288268001860100250400e00051404b20040190030c011941015040801c000a2809640029a0010130006181192004b08802a20438200145004b08402611001304251081482087040028a0096102004a802a200618202a0808ca0014d040550021c100114402584201308800980402c109440438200961000a281002540550021c40413404026104388009640212c0014d00061800961000a280051408012a02a800186040a410438800964021282010132052080404c0186008704084a20080580202600514012c2040095f3001dd040c055008268011f81f8820ae820c030c04004c00c300801288261004b083b1048280581006410a30001450222c0096101003840a480014503c04804b0810025084a2008059f3001dd04080618202a8041340008a2047e07e208281482010132e820c3c0490150485023401510880c801860209a0047e061c20e45b00f00217c41041584891e8080a82084a0821c40a1680c500347a086cc20a613809f0106e82040404cba0830f0120232821408d00544220320061808268011f8187083916c03c0085f104105612405412cc20a6138000492247a004250410e2050b4062801a3d0433e020dd040808099741061e024014d0012c1202a080402c00c30780108e9413aa083dd001043820096113e801010130fa0843dc00814c0035c07c8102a80883ca090049200a6800961001860802a2006180014513e02010d50023280053400402c04fc0a27200800980114480a82023280030c0029a0030070100b03c0511e82100145012c22a802808c908002a6e1047c28802c689a3482a85a000051410e0880a82100133e208241340f902001ae02a8088212c0025824e380411920004921096060005830034011440030c40015243c8208c90c000b00451000925000541096008012b74803b84111e304a85a000051410e0880a82104c12a801800514c50090428c000a280028a046480400e013f03417003a1148f08a43d44089c808f402d1a4140145004b041f410cf8082a8019015040465000a6803c048aa0a3014d00100b23d043aa083c0ac05500304251156105bb002063a000530808c908002a00a61011940202c208708021288009248005210941012c100530808c820101340154021c404134000c30405410009240298408708104c100404c0051480a880061800218500054f8820904c1021c40005140144300809aac20a14f00108450400e0030c0006180258408012882681f2040209a000430aec4031c611ba104ae820e82e01ba0020a38807808811904008a208708084a0a02a200803202192000c3040590018602002678c104425104120c00c30518515029804130810960084a23c6083f204080a82043880096404130400c30100130080580432400186080b20030c04004cf1820dd0826ec0115400c9f400884a20080583e82133006100130030c10150410941043880096400028a80fc0ea820c080591e8219f400dd8012a801841304a30a2dd81004251001860001450100b07d0426600c209a07801208260801860200260028a203f02020268f410ea820fc00902128200145104d00119042004a0870408012a02a8004b08c5011600118c008df104120982006183c008421282010135584843d24176101ab082ee80085450e89c80a0b80018e13140442604644031780110030c04130430023669085c45062aa833154101aa088c08de0042300230061800404df3001ab09087a482ec202814c010960047e07e208356105f98009d082cc27006600aaa014000a294052410038cd208b88a0d82f00a1680c12927c4026e24123ca0938d048d682602a0810c280201619801aac20a1e9203a105984e00cc0155402800145104c203c04401860f002262808a82e00660062098200809aac20a1e0221094102320aa80481e022109414054101190402026b3082984e00096411e8219f010605602cc20ab802280a82084a0821c4004b2080fc0e056003c044020268f41087b800826800ad80f90202e0108119200186010161006180018613e02080e90012c801006405f8122d802001480218410038109440061800061804b08ba104884a0a800380061820984000c30096102004af8820a05303e40800ad805c021405500421141003800c3000430800c302004a90f20812c20c001c0030c10025405500030c0814c08002a5d880638c2374209a0b8000145021c20212825c009000a28cc01810c280028a000a28096101003802fc0a85a03308631c4310f610116c007d006aa883006184f808203a40b801210941012c803c04546125040190fa086cc20a613805c00940544011904ba083dd001053c00096400028a802a2043820030c04034410025010c90006184130404641012c10425040030c00145008098425100028a0101300249021c110150420982084a200805802984014d000a60b7c0017e000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 38565000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x314c9519c3464760a122242828080808080ff, 0x1d1841e8c208847004008d9c82168f00b4984404e2000a280100e01324001144d1e0169304a0dc000990409d4096003596207a209364883a8e20786102432800030c40026085640028a00201ce8c20f44126a38800030c40026043821c009081148001457c41048250481340108e0380108028a009d40100230f9044b382266413b300900228a031411c83196012104a0a5800d51c102ae08063c00358215401208708023440099200803402019069442a804408d200264100061883f0251e800100e005140ab4812c02470920380120030c001450409a0104b01000981a6104098402348004e2000a28942c238012002490e1140aa014348865a34121a610066c006806102610412880051402348000a280201c0100e0028a000a2810e200401a043820028a151850a0034380120028a0412c04002647304435821018a020944009c2011a2004c9000514043820014500201c0871009ac86180a80ab204102a206c8243241018c0100e2005143c00c0a13800624a013242a806061380709204b0052ab041018a00028a0438801006810e1001382506a0102610211c002648104a20028a009d40209440132404238041690108e004384004e200030c2f208868060028a00201c005140680c00145004ca000c300200d0bc8222e51133248b4c825a3412aa1150d288009c4102610412880118a000c3023c81018c000a28100b2004e20211c000a28104a200992081308108e001324082510014507002400514004039f1041400260b6500ac832aa145544a280186013a80e1140409a0084700028a08004c2f20880807001248040328ec109750443e8221dc1169304d4006800515650830030c0976020b9000cd80aa00c00807011a21d120914ec0159066835001a5100138855006083f021a510000c305006ac910651e80a0d4015906400c300201c309c04b014031e0012f008a02c004921c2280006180100e55006011a200cd8020944486600028a004c9000a28008073d2083a914154aa0827501c22808134020944084700014501a03000514013280030c008034362488a9645a6412d1a095508a86944018b204128804688009c400403811e400468800492004e200201c00a287c41050009810e080870402344004e2001450001453801080051404c820024908011b720839984169304949a255428a10e0800a280051404008c0028ab2841c1720019b015401801388008073d2083a9141708a0204d0082510211c070024104a204238001450005140680c00145004ca000c300200d0bc8226649169904b468255422a4128800a285453000030c4004ab2241c172024330154048409a02001307c8222e51120944084700028a0e00480d28804382011a20027100d00c009c2011a0800a28108e074412639842085300d0180028a009940018600401a34c82434a2002710409840438200992041288e8824c866008251010e0801384380120024900201c08f20013240825800270800186009c2000c300201c04ea038450034c20813400264808470004e200145000a280051400403808d0408f20104a2004e102e505aa021062c201561008d0470024005140009241a0189600359420c824848130802641009c2080094e00422092100061ba2482e1240409a0104b0004e09f104170022104b035208b018c0100236a44155620b74083960035522084008ce12400c78002bc024802c1a61096003104a0883f0354c8040982147a02180c8e124000145069842580292c02440984009c401006800a280870406984000514412880401a0028a000a2810e080100e5522084008d0c054709204b005021c215488296003080119c248018f000578049005834c212c006209410200d034c210c064709204b009021c4002704a0d40085640028a004032ec8209c5307320c39c0600045101320ac818610e20960124b001aa2980554c0309c0384302a80c1018c020960084701a648281340001452001320318004ca00045114da05a6412837002b24881324004e20564910401a59820ca6d03018a004ea000514100098564912b20c955240006180201c10ac84b00925800d1cc818e450959064aa9201e490062c8000c3004038412880d00c009460014505e4110871002344004e201a03010023400189c228154022108c10132800124811f8128f40005140a89a01401a00a28009c4004039650c17086001320a03180813080138408470000514412880014520013082505883839202a280e0818b0482054013c102245009920014500f009406302a808418f00057800698425808954482008a2104a08099042004600a28541a425800c1a61002648068060009240145001388008071c24802118201384204d000051418f000600b00186034a200cd80aa005348924a4d132198070920000a284230410e0870024009c20022888004c40026000a288250404c821002320013082510412c040982023413320c20c01600a28009c40028a008034301c1550180012491cc2196012180e0aa80c010e20004920132800114411f81b886088460809905640c3aa860384302031808130401382104b0042380e00440a740084610cc82600186026410130484008c41f811f2089730460314120064026504720c6a982141a8070022080710028a01ac10108c2009c1021c2008d1002648000a2811a2056419b2841884509c00840028a026410012484008cd2609708a0204d0082510211c008704009c20ac8320cd802094404382004e101a0180030c20013004a300030c0128c0049210009821590709200694410068804c9020960105a410268004c90108e0009c40028a1a9105aa018180e20423081a01800a28006181c00912c0248e610904a2020c6004ca0013840846080030c001860201908461082d2081308013840400e034060106300049215984434c2010e1001388204c10bc8228130420960084700099202118400a2838011011a081a014)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 36585000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x31529519c3458760a122242828080808080ff, 0x100b2031405628900a28000a2902920814900100e0100b203140572090092400124902920814900100e104a23e210211f81100230080700805810038a00340100b3a00914088a7100904382011a200271001384764105720a2e608323047d9002a3b04299071f1041a6d047320a22e1852b144c8019008059a80449044338804811a0810e1001388009c1372082d90517304189823ec800d1d8214c838f8820d36823990512b1448b8614040380402c00c30008070028a00028a80c50023440096080270400186100128040380028a01388005141000a4814900401a0400e0c001c0402c7100548660011a20027100028a009c23aa0827504975041a2825f500251d8218a8349541a45c30a9a491f104195c8264110ce200a0258204382004e11200640401a59011004e09750416a824ba820c5412fa80068ec10c541a4aa0d29a491f104195c8245c30a0201c0401a00618000925018a00801c18013008058e2044a0d4004384004e2000618013823cc107260a293059e8028472287581070c0a71605395c827d01069b411170c2e0720021c10027080030c28015010068e2044013823cc106a609253059e8024472286d81070c0a716053a6d047c810657209170c28080701006801450004510400e2031408149040a480100b2031402e18500a2820524004039e908104fc080492203140008a2170c2801450040380231800a2800124be208210e821002302341000619e80830b184012c2004e100124820025104a200030d018a000c300bc41400a280201c0118c001248028a1f008308f2008011811a080030cf4820858c2009610027080014520524008059018a017882801249029200201cf4840827e042007008034300070100b1c400d41a8008708009c4000c3002704d68209b4115e41069209be80094760861a0ca2d0652b144a69247c41062f105c0e4004382004e10006185000b0200d1c400c02704b6820ab4115e41065209be80054760861a0ca2d0654d248958a27c41062f1050100e0400e0030c00049280c500200d0c00980402c7102448660011a20027100028a009c21d60838b0514582aea014239143d40838a0559502ac5e20bf00834da08958a2643088e20480258204382004e11200260401a59001804e08eb041958228ac157500891c8a1ba041c502aca81569b4112b144f9020c5e20a0201c0801c005140011440803480c50205240005144004a04688012c1004e080030c20025008070024900271000249008070080594002a0201674002a83090e20500870402344004e200270873820d1c1248e09b640488e450a602cd34923d8083cc0498bc417e010657209900130100b35000d218447102802341021c20027100138239c1064e08a2704db2022472285301669a491dc041e6024cae413e80831788280807020070012480045100124808059018a040029008071029204128802016406280ac5120145000145205241029200201c02016406280ae4120124800249205241029200201c209447c420423f0220046008a2084613c2183e10830f0100780403c0101e004)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x31529919c3258760a122242828080808080ff, 0x23209000a4005140460920014821c200490c0014500492004e10012480100e00145102921d10c1d8860c0630004e08814c0108e0104d0004e100028a209a00049212351000924502c1388121c4088027820b504009c1021c100124800145104c20800998848280c6002320823c8004b0801384104d00005144134000924246a2001248a05827102438811004f0416a080138204382222d1000514904c1590122c808804b820b304012c1021c1008c8200924000a28826104004c40a60000a2902d1010c28013846201802c05001248001450100b311104814c0087100232801190401860c4011000a2a0351010c18025846201402c030012480014500807310905018c0087080232401190401450c400908011823f0218e8008f2002324102980027100028a205300028a00270400a280014510292002710400297c4104dc20b880421002364612140aa16400cc0e206222082d41010e0804648280058009240028a40029008c508261010e080100e6200480de01640063100b746107c22836610544e4060710311104a001690ca0205240119218801200249008c50028a1f104133182812c1004e088149000a28008073e20826630502582009c10006184004c04019006180ac09164006c0e206222094002c6630522d80012c10028a002704025900200c800a292c0874da08eb020d029205720821b80021288030c188482046414568842007155209d5041e22208119040186080c5015c8208b600014502002624d84410064018600464100514102920aa0930444900249004e08006180801c406280119040186069904808071ac41204b20f08a0c8660004e204114855049c84580028a008892013884560a4028a008c900801c6a820f1110408ca004641012c80030c18802296051a84540030c0084a202590620089268338802200c3002328020071ac083c4241023240119040271000a2862004b22891209607100660710310905200263318285982004c19880222002600249001145018a008704012c8004e1008ca00b01464612140aa16400cc0e206222094002c663050b504012833100244004c0028a0012490292010e0801388012c201192016018208a4000a284008c11e4004648009c4000a28027040028a0051410292002710400297c4104dc20b8804210023104d0042380001860118a343145c4029e10430464840610902884014500138820014be20822e30540a60012c1004e0808d8480c41009c1102904010c2100231b841413f03018a040a41043820119040270804650000a28109600402c00c30012830800980051440a480438200961008c90046090124a000924027080b01420014800515562090801c0222c004038014500130610013001249018a008704009c20119410188240a480438201190404b08046480400e01184400c300128c6200882c031000620801c000a28100651ca2101382080118028a1018820464110d060880c8166080b0140028a004a30005140100e010a99029050006200a284062801194004b20c401100228804c18014502002600807001249018a008704012c8004a3008ca00801c6b020c2c03008c9004641012c2004a30160180014562004bc210764024900320a0a5c04c289a611c0e406242094002d0188204258002490100648149000c30023240009240270400a28008070006184004c004924062094002c0092401382008073100449a611087080018610290401860046410012481006400618046500400e02c0304114804641012c20009240270800145784505000a408032025904866031002402710f882088470031d0011e4004650406300096400092408f20001451000a501842046500030c10290411e40046500061820318004b0400c300024900964100062f88209b8415000a40051401382205208021842004640029009c40826808149000a28008073e20826630502582009c10006184004c2b904006181c40a0e2014087040232400462810e080100e116c0000c300201c0118a6200480092401450f8820998c1409608027046920c8236103003412f00037803080682d4104205404449012c8001248080326a904812c115410f1d821d5041e2220b100250188204641006182031405720822d8028d840096400092450ac04b028cae4118848221b806200890290408c8200a284062801194010e0804650012c80012481003840a4810013082290088b000a28008073e2082663050b304009830800980092480c500438200964002708046500580a01096001860020167c4104cc60a16a080250610013000a288149008704009c400961008c900b00c023208096100270800145104d004238188042108c10479000961002708001860ab055c40a0e201433086843840092180250c0028a205241021a00201ce88609b8416031800270440a60100133e208211f810801c000a2b10044e00581748281bc002c610106302102c012c20030c0100380049202324004e20006180028a200149029800231800492001860840a80186040a600801182c0509a4910464800124804e101003800249043880030c004b20040196200490298000514400290043084008c21106008610801184220c0028a338828080720314045b000b00c0428c1000a40051440261080118030c021182046410438800964010e1002584009c20028a002710040190043084008c21106c40090580a00805808032001450428c1000a40051440261080118030c02110604641043880096401063080031002492011842004600a280844181190410e10013880200c8021842004610883000a28040391c8a1a815490c4502cc11018a0013840100b01194000514025900580a001450804c20028a2001484008c01860108c102320821c4004b2004019558827100252418ab20244866002c6104004c80c60084608118258801240029043840096100270800a28009c400218480052108c1620048005141601840a481b8414826081801a0c00d00514370106211060014502320800514200463708290491023c801630840a60104c20096100270800924104d00826800270800145010ca000a28440640b00c4722850292010e100401919c41486e001602800c30043840100649a4913388290dc002c050018600465010491004e1001248209a028d84020070027100b01448009a03510018600259000249140b04e204871022009e082d4100270408704012c20024900028a2002662120a0318008c8280c50006180030c008032f4820a6904cce20b09c4044e20116c002c0301801a0028a00807004630160180c00d001248028a1b8083209220479002c6104130802584009c20826800028a2098400492021c20080328e450eb020f1090408c8200a28205240ce20a437000b014008c6001248006182102a0580a13492210e200401919c4148b60001450087100200c8028a008c90c444102320821c2004b0801384009c40028a01003804019205240ce20a437000b014006182031412418ab20244866002c61010e1002584009c202cc116404408704009c4004e1000514c4241023208028a0814900b00c388060119200049282dc0590c22ca20909c4044e2011641243300160180c00d005142ca208014500118c05806000a29b808308f20058c208261004b0801384004920824884134051b080400e004e201602890013406a2310904018600259000249140b04e204871022009e082d41002704087044968802007004b200b00c28005902d118888200a28009c4000a2920982b2024590110097041660802582043820119044130800924000a2880098814c000145205a202185002708c40300580a0024900028a020166222090298010e2004650023208030c18802200145406a202183004b08c4028058060024900028a0100e62120a0318010e1004648023208028a18801200145104520005144004cdc041847e048268001144108e008460b1008418e80108c208011b10905640444504d82224b100240114404019000a2842309914488e411c272031110501822c4011480098119040018610023009e08423058804204641400188030c1018a03201362120a4330164028b201210dc00118240028a001450200c81192000c300801c0418a020c50004920014520014811905800700061802324020071aa083c40300061820314021182c40112856010298010038013880580a020c50009240b304012c1021c1002708108c100061821c1008c900028a0400e01006402710f08a0a8560310045c18493100b0a905f0390089c8021b80288068030c18888280c4128005bc2283219800028a02328020070080320028a0438402d41010e0800492309640011440186021b04480190840a9542290831402324020071562090b30404382000a2802710f08a0a856031004404b20c42415901110290408c900464151482ac800c45b000464840620902904014500b30404382000a2802710c400938804821c200061882dc059420aca28045b0090ca005341025a09880120c00d001452ca280810920464806006800c3002710c400900514011b098908280c412052084230400186100e25520a68804d2002680d44621208880c84370000492281609c4090e2044c40110061800145008ca0013c105a8220318010e086920cb080594002c81688c44411081508b60000514904c1590122c80898801200a280018601192004b820b30420530021c1008c82108c10006180051404b2000492002490100647610590cc005341025a09880120c00d005141000a5640444084904384004e21880120c00d00186000a2808d84c4841406209029042118200145080118005140028a10023104d0042380012486910c9168210292008c900138824c865c400ce201496441c7208f1110481490108c10230882143000186013880200c9ac4138802210023784125c64106128890013406a231090421182046116200880030c0028a0b50402328021c1004b20004920580a2a84524360880c50023280096401602840b4438801ac8048aa4834d209e2120a0314021182046090418a02c05000186025900200caac4138801210023784126ca410612885000b205a231110421182046096200480030c0028a0b30402324021c10027100028a0580608261020046046416a060801248e2014408686201081190410e1040029486602ca208810d004648009c402c030006180028a78430603180814c00092434906584034106280b0140028a004a30420540028a009c402d410420545000b002493111040186040a6002324000925018a00871002320809640018600401919c4148b60016018aa414d100a82c03000618024941101900124804b200b3041101914002d200260028a621208109440145004019059820880c8084a2013840014500964001450005140200c821c206710521b800580a2031400803200a2802328009610009240259000618203181018a0087100200cb581072c883c444119841c0bf026710522d80058060028a0814c004641205241c403008c9000249416e02c86116510484e202271008b209219800b00c060068028a16510400a28008c602c0300051408f20058c21029804130802584009c2002490200460028a009c41000a5e10c137082c063010298188042009240043084008c211820028a0428c1000a5e10c137082e2120a021c0804c2c40210049204008c01860108c102320821c4004b20c401100249020c6100062f08609b841711105008c240868620108024902004600a280846081190410e10013886200488268001248132838051408b41164006b2022406a2310904a05827102438811004f0416a0880c60043821a4832c20165000b205a23111044205422d800014524130564048b2022620048028a00061804648012e082cc10814c0087040232084922f64048b2022058050097041660840a60005140118240889208704009c4310024005140b00c0049204008c4130804641012c2004e10211820014508461004e081600c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 73935000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x31529919c3454760a122242828080808080ff, 0x80c6002341004e08814c0108e074414623d0180c8205780590110840a808d1001388001451bc020de0100138800124ba21826e1057700265430009505018c0108e06b020fd8005ec04008f20009c208268004a8800145100d100249004a8200924000a28dc20ade00840b443b801004e1008d0402544100131029802004608fc0853a0000a28027100028a20014a031804134004682009c1011a40009240448a104d00095048005200c3000124a03140413400254100228a000c408d2000c300200d0095100028a04ea06b020c21c101a0180030c000a2804e100201c02541104d01000a40145040a4804790011a20027100028a205240028a00051401388200148826800270440a600224c0028a00201c0130610013021c1008d20021510024900051441308208a40100a8085440186002541104d004238020046000c3008070028a04004cf48209b8415dc0091d8210801c4062813682208d040d00c008070423800270400a28000c30800980201c00145012a0882680211c04002902344020071018a04da08eb020c340300201c025440122a0040380092480c5004384011a4002710025500680c10292093419ee01010d820358208149004498009830012480803480c500680c009540089300100e1001300249041340209a020014800514089300030c043820028a008034013820801180491c02710400290200d04008c4134002544000a281126004a8801388000a28200701a03040a480400e000514027100d01800124a031408148202015012828009240402a08704012a2011a20027100d00c0100a811a4041308108c106b040840a8800520d28865010ac8088413040468208011b48187640420460a1081503582010e10013840234400249004a8882164590110824880270804682004920095100201c6d208b7804123d019488270928603209400a82e9031528384bc00840a808d040130a1b8415bc020810d008708009c4000925e10c1d2061eb020fd800404a8882164590110824880270804682108160340300124802544008071b4822de010f0860fb000811b040049240029247a032910580c824520b84bc0015e001ac102102a02341004e086e1056f008784307d800408d820024920014811a201a6100254106b04004f048149008708108151000a41a510ca021590112c808408d0402541104c104008dac08380c6020014834a21940421002369030ec80842118240a41104c1021c400270402541572087b804164060800314722872808564042100236b020c42381e5041f6020358825dc0084130401384023410022884004cf4820c86603080b0006180d288650122c80916404437082bb801011a084004c20026000a280950404a8200145004920800984134020026000a2804e0881482108c108011823f020114420984023050800980145040a48104c2021c2002708046880680608009804a8840a60053a00423084134040029009c4004e084004cf4820900d100051480052100e20061808009810c180030c0234400124808d20201a2012a08030c02004640a0904384011a2000924046900100a88009808d040870800186004e2002704209840438400061808d10025440680600218420046100e200514011a0804a8201388009c110282421182000c3205241009a04004cf48209ac414340300061800492023480200701a0180030c104c2034c2008d0408708009c408260881490108c2068053bc000fe000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x31529919c34586e0a122242828080808080ff, 0x1018c00468220530042381d106148f4060320819e00e2044220320234800964000924af01057808009640008a2e88609b8416dc009930c00134120530042381aa083f50017a810023c8004b08209a0009a20005144034400924009a08024900028a37082d78022035116e0040258402341004d104004c80c6008011823f0212e800448a022450028a08005240a60104d0011a0804b04209a0009a0811a208005200a28002289029204134001341001249000a408d1000a280200d004d100028a04ea06a820c21c101c02800514000a28096100402c01341104d02000c40186080c5004790011a20026900028a02341000a280145040a48023441000a4413400258240630010a6001860020160128308009810e0804688008a4800a280028a20984104520040340229200a28009a0882680211c01002300061a000c44034808710012c200061808d2001344406280826810006202590012c10030c00402c37082db8013b60024004cf4820806182000c4413402002607308021c4004b080018602348004d11018a00e0144560a7b402045a080e61040628010a6004a0c0028a0200d1029201c030013480214c0080584004c00924104d008268100062001450214c00145010e0804298009a2000514018600401a012c104008c04b20800310122381006820046209a0009a2000514100380e018406280200700028a025900700c0011448149080c4100806804c14008a20030c00806821c100268804690012c80380500201a04688104c204230410e0804690012c800228804b080e0146462208260956209e9044a8560324090e2048af004012c2004d104004cf1820fa810303900e2044c8541104c120310420046d5041fa810303900e204408f20012c20826800268800145100d10024900268200924000a2abc01101a8802584009a20800990188210023047e0402289018c037082db801223d0010e08008a2012c208009911e80008a2388113039000268820026406302bc4035620937082db801021c100268820026009a084008daa08340a6078c107d40804130800c30012c2011a4010e2002016009a2004d104004c80c600234100960812e80108c2104d02000c404b2002582100133d208240344001454001884038801450200260430a00145008d200028a023440806880268200a2808011a0304410e200469000145011a200201a2002602341021c4000a2802590012c108261010e200018602348004d101c02800861080118403880186080c110234110290421182000c3406282011c04004cf48209b44143805000a280028a023440200701c02800514104c203944008d0408710012c8082609018a0108c2070093bc0017e000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x31549919c32586e0a122242828080808080ff, 0x30c0028a00201a0461140018821c400490c0134400249000515018a0808700100b0092180124802582406300423800248a0124500492080099018c0209a002320804d0411e4001344000a2804d040028a00924104c2004d104004c80c6040630009608026882002600492000a284130880c60012c10006184004c0134400492004034413080092400806809609018c04002a00514102a2008c8240aa008011ba20a251f006038202ba02c808408c9084029009a40009259e010cf00802324000a29d114197041eb8009aa28004b04209a0084701cc20be6004f302004790011941018c002590002492011840186002582006180012492e083cf0102074835c00408ca001341012c82000c48154040aa0009a0882680211c010023047e0429e000018604019005142000c5e304197041eb8008ae412100382098426d04404d041a030040190847001190401450004514001881006400924025824063004238080054013480400e0826109b411730828680c01006404b20021940200c8005144130808708009a201192004b080d00c20544004530201c280461002492000c401450108e020015034c208151004611009a4010064004920401902308804d040028a0114c0030c021c4004b200114c002490028a00201a046410801181192080054042930080684008d018c002590002490200701a01804648012c10045301a0180028a104c2102a080402c025120014500805810e2004648012c8004d201a03002016009a22031402118480c41104c1021c1008c8202582558827ac0116404820026158c25a80896404410023398414096100030c02584000c30040359a411cf008247c01a8609a1850603822801485c50a2a4870c74002304a100a40268297041e78041022a010e1004648001453c2282e414573082f980100961004b080018600806b348239e010f08a0f9801004f08005144002a247c01a8608c07044520b863a0015d001a6100464142014804d052e083cf008784507cc008027840028a20015004d201ac100d308420149000a81a4906a02259010a031040268210023390516c808804b040d30802361102a2010e108402920015034920d4044b202259010804d0404b0480c41080119cc20a413404002a069241a808820046720a2d9011042308211c0f2820f9810339043ae00280c4102328004d04010c28003178c104c2700c407000618069241a80c164060b20214b820f5c00402682800314001880124804b0402582002490030c10006280c6020541004d0441304108c208011823f02010c280c5000984a000c40145040a8840628021c2008ca0013480680c2000c404b2040aa0053c004230410e100464120015004d20026828003178c10420c61000620464101243004d2000c30001450100b00249004b040049240630102a08211c080c60012c1004d04200462098400492102a084004c02016009a220314010e1000451009a40096401a03008708000a281192004b080d00c0045104008c201c200a2820505004d0441304108c200061902a21010a2402a840018bc60832b08302590104c2034061010a20860c023280200701a01802584000a283582002682087080232420310481510108c106804bbc001be000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x31549929a32586e0a122242828080808080ff, 0x8012800618001864002a75041421a210188200a28008a60040359a41184e404001880030c08ca000c30010ca00805810d04eb002043410006199e801d4c20e72086cc41291d00f3004427102540140028a80c60104c2009611018c0025060049208009804b0804648009a4042510022920014500492102a2004b0808688005140425808005401348084a08028a00201a80c4120511021a0800186100252055000030cd4024cc03059018021a4000a280465040018a3d0420ae800258440630040585018c0000c3104830096084004cea0a0f8450482681d61010c6c0350033a820be60082098408012bca083e604060b8059010b390431c82360b8019882d23a002004a71024072c0ba40a045a08cf0084a80481112401450013480051400403409f8117105ca8a0831b01aa0c1f0860b05c00cc4162004a71024012c23c6083e6040086904001880030c0402c80c502054108260803f818f410b5841411940008a2046500022880805881444000c34a810815d00413081002500061821a0804b04097c0063601a80896404420026358417cc0816404880c60104c20400940018608682012c1009611d41050c6c0350112c80884004c6b082f98102c8090212c040aa0012c80014511c82384e400636003c00c1600e6a1824aa208c001c4130402506798807ac203d410580c41012c2103f036400a73104b05c00425052e083d700140018882488049281002500061801248413040201640628002490008a210960012c82031804004c2098440628001145018a040a82043410011440402c80c412051100114410d04000c340018902a810006200618023241000a82004a0030c009a41000a804b04cf200a790440960810d10000c30200c80186008c90025822001535410690070086900030c000c30080320100d4b820c4250401450800310200cb54106c1700cc030084a08028a100062040196a820f300c004b200c6c00500e004d208154080c410028a0425040145002fc0c730853c82210d208003108012a5c107018c00134800061840094014500801a012c20014500402c00c304063008260804b046a022406208014502128200a28017e06398429e41108690400188400952e083313422051100030c0402c20fc0f85107390430182200c3067808182e002368040aa040018821a4004b20ea082812c200145010d042002600061902a8010d20000c340018902a810188210025104c200030c10d0402582012c23a820bd6004020164801a0c2700440681096002328029e0002688040190014500030c0402cea082904c220310400a280124c00806acc41321a80209a04001880030c212c04002a104c13ac00804a240028a79c007ca0832d821cd208916c033c02121a209500900124a0314081510086884062810282821288001860430501182400c300801a04344004d1008c90012450012480186004b08005140232800805802688046410028a00403501882209820232801190404a24000c30200c80964100062408a80200c80030c011444002a2045401006400186025820400d203180010c20061802328102a81018a040a880434401190408ca00028a40628102a0810d04046410014501194010034006180400d01194008c820251200061a000c404b2040aa0009a200061804b08001860801288260804b04084980200ca0314001450046500022880964000924025904001888268101842209820232080960800186209a04001881006410d2004650104d02000c4008a204019012c8008058815101094401243004d100061808682012c10118242004a201a4043410800980145010944012c2004d100030c02582000c3000c300268804641012c200403410d1080c41104c1021a2008c1202582000619000a8212c001348009a0bbc001be000),
  (0x31549929c32585e0a122242828080808080ff, 0x1be000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x31549929c34545e0a122242828080808080ff, 0x20150100a8030c00028a80c6000061be2083360830a3447680108248800186046820024908009924882012c1104d00030c0212c000145104d0004b0410e2002541006180080542004a80c5000124ab904366083301c47680402146000492046880400e24a1040258208710012a80425040402a00249572086cc10660388ed0080428c00092408d1000a280400e24a10402582087100100a8030c00028a80c60104d0004b0410e20109410100a8030c1018c010025406282031055e8010870800186203f03f104180c5047a085800399a411c568040f60015b01f204040aa00234108009876209f9020051a2248085018420014578450502a8041340109440234802007008034ae410b6005030038413040870800186203f03f1041cd208fc810102a800258420026406303b4203ca1052098420550080099f104120982000c3203f02d80146000e5720879420b5e0200469057208580038048a83b104f2841716a0103d8041ac057808011a408151080c50012a8004b2076209af010180e2248045018220014547308409511018a02098404388011a401003820982104c100061802016bb100a6944502a20413080468800964203f0321a8082d40490a0821c21da401cd20884382001248001862002640230902a812402208314012a8020c510006292021402308024912488220984084a220310404a8208704005140009241003880851023482480844034810960100d22000c524022808510028a24a10410e08025444062084250441308012c149002bbc0017e000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x32629519c34386e0a122242828080808080ff, 0x108e074418438a20818a000a2802344008e20014500401a7c4107a288200924c8e20998110cc00cd14c008fc0b8c30523d01a10c00974040648103180412c0108c10024900030c211c0108e074418438a200145004688009a40028a008034f8820f451050310400924c8e20c0019023f0391c4148f4068610025d00818a0108c1002492000c80018680ca02063000114420046cc610c2740023c8101940004514001908258002688001452672064004d9982184e8026924404d209a4910200e3a820d339024128800514206280100689a4912094404790203280412c0009240051413c82210e0804688011c40380300268800186047e0523d0012e80322a8198049a40442e5119608a871440112280092408710009a43a20c26138008710023480100680201a2b124a4d90103920436400300b015d00398200891401348005143e2082026900e018018e11a4045d1061309c004388011a4100064d003002348001145a114080ca00847000030c620160e608048a880cf0066044330032062800124808d20d0011206282000c9f1041e8c20e4710423c8011f8148f4068610025d0021182000c34065010318081882d0021406480423800049201348206280028a0089300049200061a03280818a00134800228800924412c02096000430800924200464f2088700c0028a008034108e0744187a288391c414f208e4688613a001c51004688406480009240269040c500200d011228009240045140650004d2000492000c3104b008258004710108e0001249000c5a00600401a005143e2083000644003159490503140008a202fc0c065000030d00064b2920805140100681c51009740348181a404481882004924065000030d00064d08a03080c838a20001860974020620a03280d2060690110234800cf00818a096182f84901000c461380aad00908148009241cc100658219810842284009241002340650023f03e5041b2920a47a0025d015524140c5000228b400c10006400a2820628021c200092404690011c4001144026900e018104b0021c404128800924004920040340201a2b124a4d90103920436400300b015d00398200891401348001248028a1f1041d08a000061804d201c030031c234808ba20c3a1140309a004388011a4000186800320024900030d000640871000228823c8008d2000451206282000c9f104108fc0a47a0025d000018680ca00234810314100064f8820f4610423c8011f8148f4068610025d0000186108c14065010310411f8108f2068610025d002118204690000618012490194040c5000228b400c0412c0d0021009a08028a0d125060034680180028a0412c08003215984438c20818a02094402348008e2002690005140438800145008034087040aac248c0a80cb088402a406c2082580201c400a2878012243300613080324a009a41a4030a1980d0c20198051a6410412880028a043820080380145049d2019803343081a00600092400514203280412c0800320730420324004708046880028a1433006600c21b40184e01a405198831c8d108730400cf001c03080c9020628001450047080028a0200d01006800a280028a0438200803808034087100438433182208d10005140200d004d200028ac8f00e6308613a01d1241e89208847004008d56209c8f00809a0842b20014500401a744907a20c2d1640004924001900ae806600671940f44185c4506d1640f0920184d00012490006408710680182022c0008a2f8820a0620a03280211c0d00210051400ae80200461f208a5584554826ea01200145104a20ac4326600c40c41198019a2c20936100a780071841a402410e1002388009a40080380201a0e28834802808e1002682000c3207e0523d0008d0460d40011c10028a0014500401a011c1023c80818a0046901880583982004704d0030005140009241c0303300338c20d030850192001341023481000c5a004240c2100061ba3083a184080ca020630001450211c0e883095982408a301c01800514009a20024900401cccc1087144011a210192008710009a4103141d1061309c020628021c4008d20d00300061801006808d20004920234800186008034d08a0015d00398200891408f20104b008258004710108e0009a40028a008d04f8820e8011042b20014500100d7541056298355049ab024000a2804d04e20c308704198030cc00cd14c049a6028660342180d204840c60104b00423819984180ca000228a000c8412c001344000a29339039982184e8026924404d209a4910200e3a820d339024128802ba0005142000c89a4914d218a4d240012480803410ac8198030cc00c566814d218958a25269201e490032c800249010068818a00e0180214c0014509e4110870402344008e201c0181002310012b42280d200a108c1009a200061811f8148f40005141249a01203200a28009a4010068e30c1d086040648004d04412c00469008470001144818a00045140019103105449833102a482608c248908054046c1019608086280269000a2807804882580d20420a780033c00398206604469241004511031040268210023005141a1920660060e6080700c0009240145004688009a4010069a1840108c102348203280008a20a780018058018601c510033c034808b310c298ca1d0c20184e0001144211820871068018011a40011448003240019001144818820134108011a000c8818a040c60406410080381cc1023026686100cc018d22880200e1980508c099a1840309c0073040cc02901920046880100700145010e201720a8100700145000514087100200d021c20d22883300604382082581650452096008011aca20b2d10579041998019a450420046d0c20053c0019e00620160e6081980190310481f816934040641123d0008d0460d40011c12aa0920601600a28009a40028a00401c504c1348120006185660933006282609a409010e0800186009a200051411f817886088460804d04e20c36986068430203208818c002382104b0042381a00440974008461001144047104d218b8c20c42285a004200451009a080092420046cc610e8450203280818a0108e004388011a409a431033c020628021c4008d200e0180030c2000c808530004920214c0030c10006410ac868610038a210094440e48104b008258004710100e2009a40028a000186108c1000618040342118440e4840648011a41651056900c282680423081c03000a28004923400c06600c2b304a062802183002688046900400e03803010c180018626b0443982010e10046884064113c8230190440c60104b004238002690108c200514340088aa413000c3009a0804c242004640fc08f90452cc224128830026009a20ac432d261060d4068011040388014500e30808461011a0810e1002388009a4008e081c014)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 42120000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x32629929a32386e0a122242828080808080ff, 0x1452a80189a491412e89b8827c228089c800574022134302381085d0aa00610483000a281e5100c2c82a802903180413081096002324004d202128800a28080b08028a02128200145204288421140401c0860a0028a008c2808ca00801a20620804d202128210944004510021840028a0200e009a408268001450008a2010070028a02128208682000a2808e0800186023880080684241408032082980006181096004704209060400d0826100269010944084a08030c001248001450200c804d20818c000a280061801006401450109440434800051408ca000514080b20028a0212880014502324001861980222b30890b9455c107e1840a0d20115c000cf0044650827286600890214400c300f608053840cc01481882209a0084b0008e200269010941005140040342004a20982084a080403404518000c3043410080390192040c60084b001192000a2801348206280028a00124810025080b08028a021282000c30118500030c0401c40c41011c4000c302128240c600028a0400940061810960004308028a00269004019104c10425040201a0228c00061821a080401c80c9002324001450818a040c4100806801450018600464800492042580014504047000514103140008a20134800061808c28001860200e206208826800124810960011c4000c300269010941005140100648006220906005140012480030c800320400d00145008c9040c600028a2000c84004c00a28104c100124808c900018601007021a4021282040190028a10318001450086900200c80145008c900100d084a08028a02004a082980414c1000c42004a00a28084a081006400a28046480414c1000c400a28404610045104009401450109410434400403404708000c320230840094014501094100806808e1000186086820100701192000a2840461080128028a0212820869000806808e100018608682010071011842004a00a28084a0820a600201a023840030c00030c10d040200e0232400145010034023820434801006400a2804449011c20040350194020982084a0808e0801450209a000061821a40080320051402224808e100201a80ca0084a08028a041340086820028a000a28047048003200061880098005140200e011831000c400186000c310013008e102004a10960302a1b3006140b0411b40184e00c050d20a86cc018282a08cc030413041094104344008e0804710000c30414c1000c400a284046100451008a30045181002500514008a302004a00a28084b004250410d100238804341001450047040028a0400d00030c0401c023060006180030c0401c02384001860040340269004650009a20006195401471144a08ea731240a1a8011b40280aa301341203a8aa00a0430500061866308301c42a804903140212880868802328004d1008c90005140212880145008c8200249202308111240401c2090600514008c18212c02002620620804d1008c820464800249001144004920200e009a2021a4000a28004920100700145008c8200249011c100030c047080100d100d204009408c1200c300434800030c202c80860a011c10218284004c08688009a201192008c8200c300030c0009242004a013442062800145001860100250028a01192000492109600051401096000a28046480012484251001248f002115982426c52ae083ccc1044708029e00067800a3144158a3c0084808c20092419c8208ac101e01240c41043480119400470801344023208014500201a040190232080403404318000c3104c1021a080401c80ca02062804251008ca000a28009a210318000a28006180200c81094400a28046410118300030c001860200e20620808e100061804641206280028a0080320030c0232800114400a2801344080128119040201a0218c0006188260810d040200e406500425100145040c60206208040340145000c30084a2021a4000c30046500028a10318000a2840c5000430804d100460c000c30006180803881882086900030c011940047080030c009a201190400a28100252001890214408032005140232080403404710000c3104c10080382128800a282042881006400a280464100806808e200018620982010071021440803200514023208040340471000924000618826080401c109440051408009810c1400514001452000c84004c00a28084a210314001450004514001902006800a2808682001450080384134004641080128028a0818a000514100d204009401450109440434400403408c82005140200c88069040348400310200c80145008c82100250051404251040348400310051410214441308004920200c80145008c820100d011c400030c04704201a4080128028a02108a08498011c4004035019200868202320808e0800a2808690000618806902004a00a2808422800618109300238800806a0324008c8200514043480826080145000186011c12000c8001860801a000c300803804614400310006180030c10034023880200c811940001860230a00061808038047100030c26920fc009111d000c6c06a420fc0090894820f00c104c2011904047082098200514008e080030c200260006192290de004888a8202ba0031b001848684a43780121129041e01820984043410119040470402384000618080380201a01344084b0004d2002682)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 33075000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x32629929c32385e0a122242828080808080ff, 0x7c8100021842108a00a28104c2004b202108a00a2808012ae8413aa083bb0046e800aa80193e4010200e0080587c822014500f009078018824182120a0a0160600a801248008a28003220018801450009248003201007004b20025900801c0028a011940818c020984084b0042511e3041f902040641021c20047102098200805be40801e01220026008058028a1e304110944000c308009800186209a0084b00425042004a00492043880100654690580c8202324004b2010e100100b107e075410600186dd001506c0029e0081882109410180388ae006000e012c8000a284009408032012c80400e0014510192040c60084b0103141e3041f90204f900774004b8022f9020404490200700061802388104c10028a100064808920400e00803800618000c3011c4042504014500100b20018821c2010e080200e000a2808e20025900100b207e06cc20a00186bb002286a0031d010190420982028099139010112402388104c10028a10182400c30005142000c9f2040400316e2086cc20bba020bb0022e008a7c802080320100b4790470004c100380049202324004b20006180801c011c40028a010e2010960001860080380431410960005142000c81003800492023240080380061802388084a080402c10a1800a280438220328041340800320400e008e200028a209a0005140400941003800145011c401006400c3004648406410200700028a023880096400402c0018604650011c220128810e080030c011c21011844004c1094420620821c10006180238408012a012880145080c8202324004b21019400870400451008e10808c2200260100704251010e0802384001860400950194008708104d010118410e1002388084b0004b20014500238400186000c302004a80ca00051410310410e1002388084a080402c818820100b00514021c10212880200e00805800c3004708100257cc0077410301940209a0047e07e2082ba0833b1048280981006410630001450212c008e1001450200260051404009441308023840400e103140009240f00a011c2040094212880200e7cc007741020145080ca0104d000228811f81f8820a062080402cba0830f00a4064121408d009442202a0051408268011f8187083915c03c0085f10410560a247a02032082128208708286a031400d1e411b3082984e027c021ba0810100b2e820c3c02808c9085023402510880a801450209a0047e061c20e45700f00217c41041582901904b3082984e0000a2891e8010941043841435018a0068f208cf804374102020165d04187805004b200470480c82010070028a1e00423a304ea820f7400410e08023844f90040402c3e4110f7002063000cf01f2040aa0220f182400a28025900238400514201288014500030c4f804042d2008c90012c801007013f0289c80200260045120320808c9000a280096400c01c0401c0f00c47904400514047080464800805a8c20e0ad801c5240801283c0311e411f0c200b2a268ca0aa1a8000145043822032084004cf8820904d03e408006780aa022084b0008e0938e010465000228842581800260c015004510014510006490f208232830004c0114400451400190425802004add400ee208479412a1a80001450438220320841304aa006002493140441063000492000a28119401003804fc0d06c00e84323c2190f3082272023c80b465050030c011c107c8233e010aa00640641011920025900f00a2a824c04b200401c8f208ea820f033015400c10944558416ec00818e80012c2023282000c80258404648080b0821c4008892004512001884250404704012c20232080402d0096008708104d00028a1019040045100961021c40413040100b002492032400145000861400193e208241304087080024900490c02016ab082853c00421141003800a280028a008e102004a209a07c810082680010c2bb100c72886e8412ba083a0d806e8008296401e0120464100124821c402128280c900200c8086280030c1016400514080099e304110944104830028a14614540c60104c204258021288f1820fc81020320810e1002388104c10028a04004c0200e010c5000618202c800a28100133c608374209bb0045500327c802212880200e0f9044cc0193e401bb0025500308260946145bb020084a20028a00028a0200e0f9044cc01810e080465000228811940008a20801c084a08119040028a10025080128826802004a80ca0011c203dc0041340056c07c81017008408ca000a28080b08028a000c309f00840744008e200803202fc0915c01000c4010c20801c084a20028a00030c023845d0824425054002c00514104c200061804708100257c410503181f2040056c02e010a032802108a0801c0051400218400a281002548790408e106000e0018608012a032800145040c60400192ec4031ca21ba104d06c000124810e20109412e0088cc01810c1800492000a2808e100028a0801c017e0543501988318e41887b0408ae003e403552418030c27c02101d105c011084a0808e201e012a308a8200c87c82366105309c02e008a03241661055c0094064104250410e1002388407e07033001e0120100b47904411904ba083dd001053c0008e200028a804a2043820028a04034410025010c50006184130404641011c10425040030c00145008058425100028a0100b00145021c110190420982084a200803802584012c800960b7c0017e000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 33615000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x3262a529a2c386e0a122242828080808080ff, 0x100581c504c401518920b500512c10d040160030c00061810d10c401518920838a09a800c01348011c101005800c3008688010073a30400802cd4006043413a3041a802808690307200040340201a00a28000a288298128a880e00a01803800a281c304e802815904caaa22a1a80312410051404258010d1031009011c40005140018668a826a012038a0810d040e00a0045100030c047040200e189208425800471001341005140040342004a20a4822d9074001c2364003007015d020320808a0c000c347011103105d00420c780033c0038a09a800ae88a040650000514414c020a480051400030d511068802a0700500030c047040200e78420cc61050194040c41011c4004d202128200a28008068829802004a20a41022c20100581c504c401518920b500512c10d80c8204341010059d8821961848b8c2750051d18200869074620008e1051d8060e40200188c4505d0060aa882822c1008e095510504016794104aab025648301341005140040348188200c30155604ac9220678040c50084e135005199901ccc10d504563a20951184849820018600803808b82000c300806aaa20b54115a88c200186008038414900e00a010c50018615c10508690022c1008e081c024109c200061810058da083388c1a6828f340440186080ca078410f5009010d20d4014544609a2304616803184174008903104414821094108012842580818a0005141476001161011f810134426828e1009800186023820006181005861640e80110028a331243a8028d4011185903a0044810a208690022c80030c011f8178841c0650042581e1043e884118c209031040470801344105208425046200a88e800100700803800c3000186043481526106201203007001248c4505d00302b20a94b246136001c50420a480030c0116401c01401348000c300030d50c82d401418920882904620120045100061804d040201a0e282022c8004d2004704006180100701005810d1092710e2003819c400600e01750206208424140018671011406413a00486168011b4018920b50019d08a040c50000c3021a4010d1000618000619a110cc00323100900061804d040201acc482872411031410190402388009a401160800c300200e0434801005810d0480032070c13a00c0d288310941009a09a51062004acd41094b604aca0a047040061801007203208818c000c3014b604aca220678080ca0022e0b50091a8028f0c40f86105a4126e2882684c1282a0800c300201a109c200061808038d288369049b4260800c300201a08688188048045240145079041905300425040268231021022e080030c2004a9e082962616c828be404400c302062833104a414c0d40246a00a2a1308d09840c780072413a00890190408682022c101005808b2040c6000492083f0251d800238430720083f021c30400924440153c3083545112a2c8949644a3b00c1c80aa08a801451a492229b80aa08ab072003860804704e800a010070c2d01a80060c780053c032002c004923114100145008039d001404582426c0251505541152b08a8b882c55416622820028a022e084250402682000c300806ab820a0401c005140400d33114256511ac0c2c706163130a0051490dc0426c0303301d00140200e022c1082920a1a80000c30430500030c0401c75041aa8a0c5470662282045c1105240425040268240c500700900186008b20004510030c01005856491b488294b2445a60a2e20d84982070c108292008b040238201007021b0408b040134100124808e080401c000c33c820c0403410d1008688022c1008e080018640461188108028a0212c0008a200514040094565115d041a6a20caaa222e20b086880006180145010034cc450c706163130b2a28384d80606603a0028047040200e3a820d545066228220a48084a0804d046201220a48084a0804d040018640c500700900186008b20004510030c01005856491ae082d94414a59222e20d20a480006180030c0802c006186624855860ad2183708c1a86a0303301d00120134100806a7820b2c30520a48084a0804d040018631009070c1021a2008b040238207005021a2008b0402382009a0808e2000186086c1022c1004d0404704086c1022c1008e08026820030c3c820cc4024001860100d202308c40840145010960004510028a02004a2b288ae820d3510655511551418b882cc450410d1001341011c4004c140061820ac24064100030c04710000c3011c1000c302128208688022c1008e08026820238800061838028001860100d57041408038026900458468013038a0808b0831009000618022881c014d402478430503180404c202388009a400030c001860200e022c2021b040471001348100148c4084404c20092434920cc4904414820134134824d435004149008688009a40c4024004921094134824f31242818a00e0120030c011640008a2006180200b0ac9221c30420a480434401160804704013480100700452400514011490018600803862282045c10714104250410d040230604360811608047040134100061808e10f208331005084a202122954115d400310524042414109140130507005008e200201a20fc0cf0416b120a818a050015022c833104bd090460e4018802804c14001860e48240641008e100268808682022c131005462482109440700500030c008a2310096a00a331242818a008292011c4004d2000186000c3008068425104158402388009a40200681c024082920028a2a8a0a1c50408682011c12a822b09b0020a4804344004d201c0140028a022c12a822be10c140461188108028a0212c0008a20051404009456511311411052404250410d1001341011c4004034415841094104341008e080269000249009a4000c300201a109c2189208386084148204582011c1004d040018601344570414829042128808682011c1004d0402688000c3188028116101c00c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 36630000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def b15 : List (Nat × Nat) := [
  (0x3262a529c2c385e0a122242828080808080ff, 0x5d900404b040018608fc0e6a08421c2076411c00233c820de290031e8030b406e808103140414c0800321052400402d56411e102110811a0328002582000c3047e0735042f2083dd010206280425812e105dd010018e103805010c280018666608603240818a00458240019021c41f3001f882081007203240212880459000964008e1000c30009240b48343803002590109c25d0142280e10e305031c27c8102012c00124820a60005142000c81c608109444064800186008b20001860100700803800c30001860438801005810e10040164064804251004710012c8022c20018600028a161468700a203240213845d0110680ca1c60af20832b209c24c13e4004414120014500960801144020160e504084a200186004710012c8000c30100580802c00618000c3021c200401c08710043822032092e105bb008424c103803010c180018615924408e0810e1080c8210524004b20202c20045120018a0324004314970829980188408c08b040238260011be208210e20dc410d59045e310031e8050d405d8040829208188240c50400191000c59a82180ca000451023f03c2042c00237c4106ac8237601020a48084a0821c20020163300900964008e20020169f080b8c20e032088188220a41084a0823f0218f000a780070c2004b05f208179041809610028a0012488003220628020c501c0180030c00964004328100380e0140418a0012481c608109444064101160810e0802384002288005140201620a480700a20224810a1804590404490200701c0180850c001450394100470408704022c220320821288012c20700337c0017e000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok15 : ∀ p ∈ b15.map Prod.fst, Impossible p :=
  of_valid b15 (by decide +kernel)

private def b16 : List (Nat × Nat) := [
  (0x3262a53192c386e0a122242828080808080ff, 0x2062082006400a2840c110400ca032402120c0450600061808e0800514040160028a021941524912b2489052401161010c9001348022c1008e2000186023880014520ab0a0c034045c14a44104aa084368069005198028cc030008a2808924a009011640415840458440641000a280018602382010071a11044149040c414074404260808b0400186011c1008e20001860238800145222b0801248095410780503c03008b8294882022c220320940d840051410ca08cc02866018109c14a2410426110190440c410014500030c047040200e0432400030c10d8480c22011c11a00a1280440028a00061808038d108280ca004324103104414c000a283401080030c4158480c12011c11a0061280240028a00061808038d088280c901052410310410ca0006183400880403501f81c0cc040744103140d0022004510432802192008b20005140432400186008b08006180028a02194008b20080195590455c412d00120100d40744103140d0022004510432801164000a28045840028a00186010ca0045900400caac822ae2096800900806aa282812a3033006147041a21052910480c8220628024054008a2000c30400c8106500470480c820200b1a004429b00330050380aaaa8225661137104a47200a3820d10820901510d8410314010ca0680110022881065000c30ab2088b8c244261008b0800618043280100595641117184884c20116100030c0200e463485000c40145010984022c2134146810a20865000492011610009240045140019082980014508e2828100727820a213402b30890da01000c4014509600a198028a3820d1082090150b8c244ae002130800618022c22c2a8300064b2282b6820da21048188200a2810530258a0825700109a020018801450e208bcc610bc820c219412c50406780202308028a0d088240c410030c00803808b200230a26828c84ca0810a208650022c82c8a0a08b200051401185021941000646d041b4420903104414c0109a0005141a0084e20c30931820230882980213406802147141442680012480230a340108829810006479041b422090310410ca0045900030c1a0045554110f00601803886c21544158a60aca2410112180401c80c8220630042680012480230a34010802184414c094022553044cc0180600e097085510568a82b291041088601007203208818a0045900028a008c28d0022004510432825004804614000c300806808e2002690001450400ca03a20818c020a60105240426800124880e880028a0200644141200c300432090318010c8220a60005140829202130800a280049204268040052ab208ab88242006400a2804584043208009240201a04590020ca22b0621e0282b209a062808282410c1200618022c80200655641117184884c202192008b0840d441052081161010c82002490080695c41281f814003100061a500880e02aaaa08959844a3900d0482404700480a88290401248400310051410314010ca000451022c20018600802c00186010070018600802c04584105208240540124804584010071a00859892180c9000249021904800620049220630002490414c0800324a009008c280030c0200e0118500030c5661108019084d0086d00d0022408700200b0018600890c0200e406411031800124802382105301031404148208641011c100145010ca080032000c300803804614680214a0090800a500064000c32043801005800c300448601007203208818c00092401185082980808e010026005140422180401c80c82206280014500461408650400190006180401c0230a00061820065e1141322831980284ae000201a1098440609008e0928024040162062808290410c820051428870c24c6010c822002920630001860414c0109a0340108021840890c006180200b0080390190440c60084d00024900470420a60400191e41072802408650000c30100580470494012000619a004408b20ab208809a43033000471000618043280100595641117184884c20116100030c0200e4b1410028a01e0300f014406411031400832880c820200b0012480802c041943400880114400c30ab2088b8c244261008b0880032204288180712c01484d8047041c42610d10820f00307802903104d002220a41005140829812c50433003190118480b008b083202509812a58a08d0882404613401080218410c820061810530203208818c020a60084d0002491000640865001007035a40213400092404ba01c4186808c26802110530238a0ad004200924005140426810006479041b422090310410c82006180432804ae0063540045900028a086d009a0a312b80204289a004410ca0b2282b400880145000c3004590400191b4106d108240c41105208028a0414c00678001185001860810e0040165590445c613289040448601007203208818c0109a000492008c28414c094022005141011c02004cab2088b8c26522082110c0200e4064110314008b200051401185021941280240018601007008c280018602388009a41a0024026820825822e0a43c0601e02817106c064804241808a0c005140432801005856491571049052401161010c9080e88084c102192008b0400186010072ac82301f8180032000619a008416034559048b98245360128304804b00300d04260801450800320049210314008b20004920028a02006410c90109820300d0028a010c900100d4a011331142818a000451022c12000c8008a280ca000514042680800626801104324001450100320024900806804c14004920100d0098280030c2e609040161053004ae0128024808b00400c801450108920100d20620a032800145001341084d02032402130404582009a080186008b2040031001248040340260a680114a01104009880062000c34045802006400a2808449008069031050194000a28009828426810096020029004920821240201a40c41406480018600260a04590200188009240201a0130500061810059e10c13114319805086d000401c20a4820608804d04d0022080194064804260808b040061851071418c5008b04100262063008298000a28109a04a01100228810892005140400c8040348188280ca0105300028a002682109a020018ad820ad00220459000124820064026826801100061a5004810ca057104811c230004d800260061874820c04c14001860860900061804034ae2090228c407442506082130408648022c1008e080051402388022c1008e200018604582090153c218210ca080c902001885cc120cf00940220051420324080062cc4508b982419e012804400a2820630008a3008b040028a011c424a30a0c034045c14a44104aa084368069005198028cc030008a2808924a009011640415840458440641008e0800514000c3010071a11044149040c41105300028a00145040031359047310462e60960e082470404ae0128024c00130028a01005808324940126000980114400c30e904181146203a212830410982022c1008e0804710000c3011c1000a290192040031784305e4106d088240c410030c0219402e609067804a0110c450c08b04045900030c2000c880062086500b982419e01280440d0134a441019e001e0220f018095c000186101940400310030c103140d108240c4100514082980622863300a4064804260808b04944821980520320808b20045820028a1a1104818820061804328250049d088460e40147200c408cd08822102c4025125008821340804a22062088298128044109a0005141000c56c105944824064101160800a280459010da03a210891c8028e40068099a21041203821b404044925004808b20808922062082194128024045900030c1000c53c105948824064104260801248109a004ba003c048818a000451185e00cc6086660860e082470404ac104368094012600098018606660800618020c925004800a28e9041c07442506082130404582011c1000a28045180238806b482000c808b209402210812882b08d088200a28084d000249012a820f00a078060117052910404584406410c6a8100064109a04a00902405410d84688410030c01164000a2821941198050cc0302138294482084c220320881882023820014500030c0401c0864800061821b0901844023823401425008800514000c3010071a2105019400864820620882980014506802100061882b0901824023823400c25004800514000c3010071a11050192020a482062082194000c306801100061808c28001860200e74820e03f02047100030c009a4004d04d0012c0cc0009a22000c80201a684411980604c094d088221b40198110cc0900028a0100d022e09a00248188201341159054c408c1e01471821b07201a2104d004221025206208829044005200a2810530019e0081822000c3000619000c4818a000c3040019201289009440045100061820064818822803800618103141000646d041b40140028a0414c00134134010825d0010c90045904a0112012880124894482084c220320808b0401341000a2ac828b0094440c50400192d820b2890480c820028a0116405661109740340108c8a0c10c82086500028a2000c8800620459015984425d00d00420e01334420825d001e0240f01410da0001450818c080032200188014510192094882406410024902134032283198029031404148208641342208cc0148188208650043208018612890480c820028a011640d0022b2822a06a23400958004690d800a6c00c808d289041202c202309a0084414c080c82202309a008401450109a0004922000c8f2083684412062082190400c3008650095c004ae00818a008251070098acc232e20990d0442682086c20d0022c001304128801860009240051415920d03510d048220a4104320804d040028a8e412a06a23100558002684d800a6c003804d291040601c095c0102144d00220865040641102144d002200618022c8001451000646d041b44209031040028a20a41005140829800cf000114c155054c80944204a20ac2342208480a80cf000092404aa083c0281e018008a2202309a0084414c0045c14a441203208414902a60a8700a82405410d84688410300d04ae0000a2821941198050cc0300092440851340088219402138294482406410219208188201341000a280030c2134000924004921000c52e20990d0442682086d00d0022c00130030c0200646601880c9004128811640d0022c00130024900145081a88682411052082190402682000c30080680030c001860100d011c4004d20005140028a011c4000a280201a9e082b4010804034564150f28201961084094415846844120610804d04d00420014500061a52208818c080c82084d0002491280440028a011c4000a280201ab6082b400880403456415332820196102405410d846884120608804d04d00220014500061a51208818a080c82022c80014512802402382348a08024901e02840c414064802096081882080191998202096008b209401200249001450ae20940c41340048ac9224149008648001451341461e0300f011204288028a010c9000451105302032808188220a60084d00028a08006217304895c0250048e20c3330281981090118400c3080c902001885cc120cf009402220018801860818c00601c4a0110829802130400924084d00028a04149020a60406501000c4f2083688410b882c43f022e60912b804a00900186010c9040c410432803c048818a000451185e00ccc10c1c1048e080958225004980026006181998200186008324940120028a05c60b01d1094182084c102192008b0402382001450040341caa020a6000514019e0164145804a24a011042680108920100d20608a000c8008a2804a21053025008801450109a020018ad820b2890480c82022c100145008b2021b40194b002194000c3012b8047049486d010112494012022c80821240201a40c214001900218501124086504a00900186008b20400314f04165220901904109820049204268012e8000514022c8020064564915710490524021920d00120028a001248040340268200514404580200645649157104b4220821124d00120028a008069031050194020a6000514004d042134068021004922012c0400522b248ab8825a21044109268009001450040348188280c9004328001860026820459034008804034047100028a0aa82c01860255043300519806082b08d0882095410780503c03008b82948824064108292054c150e0150480a821b08d10820601a095c0001450432823300a19806001248810a268011043280427052890480c82043241031042322b3300a4a00a04270528904086480030c103044810a280c82022c81a004400a2894012001450040340470408641022c1008e0802682000c3009a20116112800c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 78975000 in
private theorem ok16 : ∀ p ∈ b16.map Prod.fst, Impossible p :=
  of_valid b16 (by decide +kernel)

private def b17 : List (Nat × Nat) := [
  (0x3262a531a2a386e0a122242828080808080ff, 0x1005400c3035045998061031040431800618009a4004035f1041ccc109b8826238407e00860e407620859401408a880014520628042610818a010906011c104241810034045050028a0426104149001348022a2021a2000a28023880030c0115401003401348022a08018600201a08612022a080051404704000c30200a821a408006202382011c2010054001860868208013103180010c200514022a80426800124820029022a080145010d101098410524004d2041490008a2004308400980470400186009a400803810c2404541011c100030c8006208690011c20100550192000514009a40030c0818a0023840200a80114480062086900061802006810d1004541011460080380471002384008068426800124810982022a0804034045180200e10524021a202134000924009a40028a008a820100d011460080384149008688009a4000a2810d100454100145008e2040052109a000492008e0810d040454100492008e080018620a48084c2004d2000514023880014500403410d0402382402581000c40124840c5000228821a4008aa000492043480100540470808682022a0808e08001861002610530004d10400520092416824c3c030818820228c00492004d100201af0c20ee2084bc82321a403f008226a03d2082ca01220a480012490318010d10006180400d0115400186004015105048028a010d1004544009a20829202130800a28011c2002490414c010026009a2082904012480100d105208424880049202382000618800a42134040031011c1008e2040052000c3084c1020068818a000a280022888298010d20006180200a882904014501098404344011510026880454400249001144100340238200145004d100401c20a4108491008e080018640031084d01000c400a2804544080130800a4006180134408013021a087e2011f10484341001860800620801a0200a801450001860454404341008e082004c20a41004920800a40201a75041c86c00cc0a0414820092410014804034ea083330280434400cf00ea0831202c011c40014500061804015008069b41061403801344084d01d4106240580030c084c200249011f812b3088f882408e20800622002936820c8298008a8840c41100148024900401c086900030c0200690190400a2810530021a093404440c410030c082904006181098400492023f02566111f104811c41000c4400526d041884d0008e204005280c900434100030c04704086905d0416f800974105086900030c008e0900064000c3084d0008e2000186200290400d011510012480100d407e07c24827641120a09005140fc02121b0044d40084d0021a2040052023883001c3033011007040c60022a80bc822414c00238800061a6802804710200297c4107f008121b00e8021022a204009802688023881001480030c08a880200e4d4410bc806ca4823f200df0406032082130404fc09790467820a08aa000451022a8001144100341092200061994084764112b209895c000114480062d4030198060111140124800618009a20024900802a01fc0a6a08d951040678075060f8430643601988230045120018b500c010d20f4820fe010015d0006016200291881509cd030184410982027e07e2083819808802a17904419f00067809a0224f041415d01f804040c60018058800a46205427340c061104260809f81c0cc0440150bc8220cf80057407a4205e40a00471084dc0226a0303301100540f009100148028a17c101f8820819e02680893c105fc0201053004268008aa00061866208d1350181980e800354005a68a08ca8820860a01805808e087e401be080cf04143c0248188208688087e04ec8222570020a4136820df400414f0001348009a0afc000fe000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok17 : ∀ p ∈ b17.map Prod.fst, Impossible p :=
  of_valid b17 (by decide +kernel)

private def b18 : List (Nat × Nat) := [
  (0x3262a531c26386e0a122242828080808080ff, 0x809a00186000618020099030844005280ca00848301130801248000c3105300400982120c0028a084c20829200269004443011c1000a280401c20a4820620808e2008982109840226100803800a280028a011c10426100401c044c2011c1000a2808026ec408a048a9839007e0081098407806011b218982080c902042880145010e200061820620a03a2021304044c2000c3008e0800186044c20226080030c00514023820100708292010e100100d5510c60be00899800a58419804903140c0032044d000228bf0041f802040c500418c0014505661175041be800a68c202130802388009a407c4127e0083f00840744103180010c220a601052404268001248208490051404261001450009243a820ff008011e407d00110530011304213402002904384021c200898202388009a400403501f8190d80000a29000c4089a0044c10030c020070400522f2088f8827100c0800622f2089001480403408982023846201800186080062044d020620801860800622002900492042610414900801c2001880186010e10044c110014808e2021340101a220018a0324008984000c32062804260804704c401204388010348022922084900492000a284005200618009a40200718892040c21043880113408006200451200189030840898200924011c100030c081a400c3040650042680081a4009240030c01004c818820100d2062802007080a4a0401300806882920213400092440019310048818a010984043880103498802400514011c1021c102004c005140801301004c008a208710084d00113418806010026022610829800268820a41084c2000a2800492023845b0416f8009340183300a198060080380201a1f104cb0c16d820a66018330090226080030c2130820a41001450080380201a1f104cb0c150318034070c4450019e02680a06605040c60084d00800a4ea0837d001053c00cc024818c0109a010014811304089840200e5b0414cc03021308023880400e311141340180100d0d8864cc03002688013481d9044fc02040052f8820be80090318041482044c1001248800a45e4111a03862228029e00067809a028198140cc024ea0837d001022608800a44005200924084c20426100124800a281001488292010e08044c1011c2004d100201a80fc08012488298008922200292063000186010e2020a60022683100c02134008708486c0004d043e2090801c02268008e200898220029179046012c04005240c410848301134001860000c308013000a28213080092410524021c100269020a48084c2004d20089820100d011c1000a2810e080200e08013011308414c080c900043081134021340c40304064800030c818a010982011c1310048006180100d008a480186010c28044c1011c2004d100028a087100428c0800a45e41165241e20180030c002690002490428c0800a58806000c30105303130400898280c902062808290410e200134162008afc000fe000),
  (0x3262a531c2a385e0a122242828080808080ff, 0x17e000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok18 : ∀ p ∈ b18.map Prod.fst, Impossible p :=
  of_valid b18 (by decide +kernel)

private def b19 : List (Nat × Nat) := [
  (0x3262a531c2c345e0a122242828080808080ff, 0x1052404261008b0802348009642a482b41d8014d8010c609a80301801c10982022c1000619ba004dd002022c1004928001862b248af08257c011c249040c4110524008d20e60837b0013d804203a20818a0005140438801164010e100045104286001860818820061800228978413ba020016d02f802042610818a0087100400e004b200401a80fc0e066000061808b0400186008058829202130808708022c2203a20213040458200061804b080030c04582000c3000a28025840100b0438410310410e10008611001484268001450109a0004920424188188208708008058028a00018620a6008013042e20e608380c904a009001248008a2045900418c0011440802c40c410438400402c00514012c2022c2004b20212440028a0200b0112501003880c9020230842680012480045104388020c6080062404610051410310410e1002348010068005140802c10026084d02000c80030c40031406480030c0818a0109a020018800514a504b3300330710150094a800e0c6903d800a50609809a040c214a0090424180468200145200188024910194010906002490400990192010984080d11000c40028a10026006181031402130404582000c3010058414c008710002491000c42134000924022c1103180025900028a15904c8290410e20023414a94157c0102004cdd00235820dec00418f00012c8000c30100582004c0028a009640800a421340cd410c89515cc10618f007b0014a2412012882130804512000a28014500802c08710084d0002288008a204590206281000c408b2010982004511031410006420a60011a4004b20005140100b4a241203208010c2109a000492011608818c020a604a011008d20025900028a00805a5220901904005140438800114408b20109822062825004802584012c14a441030038020169418210d601a8031c20121098404382008034c60936a009022c8103140100382b248bd8008427040401aa14c208013002490404d0f0821d076024360109b009418270a2417c010f6002218c1084e09a80300401a10984022c81840692830422b403500c384060818a0045900400e178412be00821ac0350060116108188294882022e0a03208025840c00e00805a50608435806a00c35004b840242130840c4104382008034e608320a484a44101170501904012c20600700402d2830421ac0350061a8025c20121098420620821c10006180200d39820c08d208188210984022c2008034c60930c78035004804b04d64117b00866a0857c01008b201098404382000c30100383b208b080d2506084568021ac03500c384060d40185e104af802042610100380801c0022890310481882004510030c02007010e100801c0022881161004682012c101006a03f0200618087100844302007000514012c20438801164021304940120400e10314002590c0cc0011a2004328100383b2088f18265004800924010ca00186004328100389401200249021c4128904109844064101160810e08023440438400402c08b04045840400e0ec82210038109844064100124808b043b208b9820e0324081882004920400e00114410e100214c00960804a0c0401a045840438820320800a281098220628250048004920200d010a6004b200051420a41084c201160808b08023410094180051404688012c24a00337c000fe000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok19 : ∀ p ∈ b19.map Prod.fst, Impossible p :=
  of_valid b19 (by decide +kernel)

private def b20 : List (Nat × Nat) := [
  (0x3262b119c26386e0a122242828080808080ff, 0x80261002340019000618089a0006180200984008c44054100235500508a4181e02880c8220628011340089841f1048b083ccc019e1441c823897882731843564116b208f410c5545072c30521029080119a40244320a0f01420620a03240089a0044c10f88245441e6600af0a20e411c4bc41398c21ab208b59047a08632c30555141820098028a000c3080032000c3020070416400871020018a000c880062030070801183c0184368040c5002268001144089844f104a608ada4051e1441ab2089d9046c08ab2445555141e62884bc4132c505219050780304230501904044c2108149000c466012044c127882514456d200af0a20d59046c08ab24455cc5109d9044bc4132c50555141820098028a000a2820b2020018a000c806016100230780488ae0101920044d0002490113051e4118c21ad500c3c2482d62093b104b8092d444972c505cc6109790455450651e0080c82022610012481203240031078048113051e4118621ad50053c2482d620970125a8892f318425e4113b104cb14155450608026009240030c2000c841640087100438804008c41640551418030c021c40080266b300a07e0400a2841640009242a8a0c0114408026040d20030c0014515641180d8400806903104001866b104ca061042308089840028a01007008e082004620b204b0c14018600030c087100438801004c2004620b204b14140145000514087100438801004c04704ab300c07e04040340028a8003220018a000c80600e100230780288ae0101920044d0002490113051e2098c116d500a3c2882d64113b208b8114d448a72c305cc5109788255490651e0080c82022610012481202a40031078028113051e20986116d50033c2882d641170229a8914f31442764112f104cb0c15549060802600a280028a082c8100064400310180584008c1e01421b4020628011340008a2044c227904530866d2030f0920d58824ec4136024d92126aa920f318425e4119618290d0483c0282118280c820226108409480062330050226093c8228a43369009784906ac4136024d92126e63084bc8227620996182aa920c1004c012480061820018882c8010e200871008011882c80aa483005140438801004cd660140fc0800c3082c8001450552418022881004c081a4005140030c2ac41301d100100d2062080030cd6411940c2084610113080030c0200e40019000a28089a0005140200984008c4404c100235500308a8281e03080c8220628011340089841f2088b105ccc029e12412f208e409a731443562096b104f408a5549072c50521025080119a4014434120f01820620a03240089a0044c10f90445482e66012f0920979047204d398a21ab104b58827a04532c505552418200980249000a2880032001450200702004620b2002009821c4004704100231059025860a00c300018604388021c40080261002310590258a0a00a280028a04388021c40080260238255980603f020201a00249009a08acc2256609d40206a008350009a8002)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok20 : ∀ p ∈ b20.map Prod.fst, Impossible p :=
  of_valid b20 (by decide +kernel)

private def b21 : List (Nat × Nat) := [
  (0x3262b119c2a385e0a122242828080808080ff, 0x87100200ab3504208a8800145407e043c0301801aae104cb8416dc0080470420b0840641021c400802acd410822a200051501f810f00c06006ab84132e105b7002011c1021c20ea083b7002224a0b400890094400861499414423050190404541011c1004b0802016108c219805004b0802016f504095984482c2010e1004541011c4203f038198090cc068430004b215e401ab2089059001154002584108e000249002490e1243d002200961082d056c00c940162ac20c469055e0080445400492008e100030c0401568450001248818a020b20022a8002184200461002300249203240800621002340641082c8008aa0012c22063004008c0092480c90005141c2887a006004550105a0ba40618203455841a24a0abc0200431400a280096400186002016d0c2010590004b08010c210023002492032408006200a284b8417d2083564119308aaac20d125055e0100218a00514004b2002016d0c20105900423080258440c6008011a03209019400238200805a5c20a1e0180300d022a2004b200049280fc0e6a086ac823da02008710105821d4107da02011a41680182012c0010c2cc510a0620821c4008aa0040155b840404b200049280fc0e6a084300355641180c82598416a8e0141f0022b8076808021c400470804015406482bc4035c209045410096081054400c3000a2800805a0308804704d00300061801154100064d00224061100030da1840108c14065010318008a8220b2000921800618012480401540458021c41a0044008a2009612000c9a0060808b000228b422808188220b20022a0a03280211c0012c168010bbc0017e000),
  (0x3262b129c342c3e0a122242828080808080ff, 0x1de000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok21 : ∀ p ∈ b21.map Prod.fst, Impossible p :=
  of_valid b21 (by decide +kernel)

private def b22 : List (Nat × Nat) := [
  (0x3464c519c1c345e0a122242828080808080ff, 0x103208418c0108e0011a4004b202118400a282074408318008710012c808470103a20418c0108e0021c4004b20001864f208838050028a002016001860430601c0300030c02344004920080349e411696089592455620aa9305330498392410320802590108c20086480030c0974080d200051404038801450108c200061808d208190420c6008470008d2002590108c2005141c0088014500100b7a41044008c014500418a0051400402de5041b2860995305c2180056c040c82106300423800030c0860c038060006180468800924010069a982246c9155882aa4c14cc12614c900724820641008d20025900100b025d0008d2001144012c8008058028a1e904110023154b013482a660c332161b8430000a28056c020c60084700028a0200464f20880805932c200028a0400e47482554a0a0051428f4044780029d01980140100b011a40100380e490008a208011a30098e10c0cc0066400d00402c0e490cc01200228ba144289f00c0d80000a28100380e490008a208011a30098e10c0cc006011a2029d0081904a0d40021c1010e0804690012c800514001248e0060004920438800186040062b6820cb490554a0a8ad0533061821c10028a099610001450200723a41311e000a74066005004b2002016f2820d94305c21808190420c60084701c00888190420c60084700028a00030c0860c0380600061804688009240100693c822d2c1155882aa4c14cc1268190400a28005140080340030c8e304c478028350198044108e0080118bc8225649140c8210630042380014507002203924010e0804690012c803805004b08aa511012c8000c300402c10e10005142a5c0554a0a23580d492090630042381a9241200314f082552e0210e2020e480051400402da9241d4822e259000030c2004602b6055008aa8015d1a01e8510ea411712c81e1240a09600006184008c087047002208431001249e904140c9010630042380e006002b60005140800c45e41146b08b490c7a406000a2880d044708650324154022aa00562584132c200c780073086600c021c200871002348010068200700e490cc014011a2021c40008a240fc0a27c00028a099340aa00538450103280e00440092400514042380200460728808461008d100259000186513209c008822052008a238430330018aa11554982853a001ca20819040700a0846100061804688002490080580402c0030c043840100680402c0870400a2862494300098e004400a280847004008d1c611073084068204230810e10012c2011a4000618087040018600805810e10523898a029018e20440a4213880a6094069008118401450f002404384330030c198030cc0384502a80259920880d0400124810e100401a0438800960b0360004682001861063035208b1c6090860c0380600061804688009240100695620a0e49040c82021c1008d2002590108c26a4116835008190404382009611c0088011440100b025d0008d20211c0012c200061804b08005140100b3843000ad800e51020c60021c40423800259000a28005140028a00201602341025d0042308025842b241e60180187080638402341380110028a000c300700a55008ba304281160108c204388004b08800647003020458001145a9141708a02065004238002582f4820b8010956282211c00049208011a0348010e080051422f4055620a235804d608811a4004b209ac110200d74a08517a0301a0802b600051404008c9ac114d20aa670400030c0201620e4855002a39c031ca094d20aa670403d82014c90000c3008059032080e0140124a000c313c82208708023480096401c03041c9000a2801006b5a082c9c4196824cf01200145010e20e8430d5008810e115400ac4e2026710183300e1840cc02440690103280418c0200314001a1c21819802820c500438200051409f8144f8000514311a215402207288021c401c02800c3000a280096400402ce114020c5000961042380009242a94103805000a280e490cc0122a851515a0b41a80708a00024908314008704700220096100218420046100230024910324010e202003108011903208014504c6280600d01c02801450012c800805ba3082e184008710406900423080258420c600024910320800924100232064824934350052304d0053280440a402da008708010a48028a01e03080d2066018018f00067800728855010b31840010c240c90043880800c481940108c159410e034808194020031762086ca10667083aa011662880800c4e1140063c0019e02a00640e510aa01120648103f0398e00108c1227c0228094e11400728855004842308025900200d000c3010e08564130200d000c3010e0802016cc50401006aa802408710cc504550028080340e5108a025384502a801408708012c1606c0008d052d0490a01900514004b20014500200d302683300900028a8e304d50029813419804808704021c2008d1000a2804fc0f261048314010e20e8430e66101c308101a40108c100960903280418c070021063c00831040092402348269057a3042410e07003000249021c4000c30200312a9415c21808190420c6008470010e08025844d20a853a010320808704012c203805000a28200460124a000618049280114410023107241c22800e49040ca0011a404038481d1020c60021c40423800259000a2800228883140008a20801c10620903a2021184012c259420f30030c0984304c21062081c0280145000924380112a80151c609108c204382010a30025840400e03806010a300028a4d28883944010e2002590108c12790450328041882108e0021c4004b202118200a283801093482b5405040c8210230840384086140700a00961010c282004640fc097904538c2301a08a0025011a223843398610c0d8038010840384014500730808460821c200258204388011a4008d040e012)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 36270000 in
private theorem ok22 : ∀ p ∈ b22.map Prod.fst, Impossible p :=
  of_valid b22 (by decide +kernel)

private def b23 : List (Nat × Nat) := [
  (0x3464c549a1c343e0a122242828080808080ff, 0x42cc24046140124810268021c2008d2000492011c4043442034110b309011c10049200803476083bb0016ec004400a5e30410860a004920022882005207006043050046140870401007038c2010e100469000249008e2021a2101a080700c20641020068ba105b202870e20010e2083b8060cc0660181e00c0900703b041dd800ba7002214c00869000514007f0240062f1820801861e0048600321290c038c22034100461207006001860047100200e0045126a4140030c8190408682021c40012481003480d1022ec056002c02382b3041f0e2020770141a80dd002063c0103208008a220c500400d004709f2801e94108100680030c023848650c8580984ac21f202080f085d800831c20418a0005140434800114400a280801a038a220341010d04000c3021c1000c3101a0808682021c1008d10001860200d02007008034023820400e00061804704760838f10499830c31c21f2040204610049204298001144009240801481c610001860234100186021a0808708000c3020072034100401a0400e008e100471010d100028a0028a0011441003440c8203803000a280238401007038a200051501a0808688021c4008d10023880700c08524311c4021482008a2106281000c840062e94108006193520bf2040c0d803c010812e800469010a6004344001860204c200a28043480028a000c309f00840784010e200469010029406880800c409f8100861021c4004710010c20234803806313420214829e208b06603300a0f00509f008021c4008d2020052f8820fc810303600f004280d201d820eec0042149000924011a4004710087080200d04344021a20200520869010018ba50429a90504388043440400a481940f8820fc8102034807600a071840045120341101a0801007027e07c6082e20c333061e6640282580c004608682021c1213e00214c0008613c010903280f004220c606e8407352039a1053b041e06c02ec00404682011c1063c008310408708023414001a004710023821002978c104106302005202341008e2000c30001860801a4068808318001144086900030c042980214c008690008e08800c481904008a2406881000c810034011c208524010e1000492011c40434401c03008708000c3011a2021a080e00c00c30100188811840124880914008e0903240418a0004514068220149020052f182099c20c1c03000618011c2000618100380e0180030c0852401cc100238204384011a204290501a0820c4103802b7c0017e000)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok23 : ∀ p ∈ b23.map Prod.fst, Impossible p :=
  of_valid b23 (by decide +kernel)

private def b24 : List (Nat × Nat) := [
  (0x3868c988e1a2c3e0a122242828080808080ff, 0x80380802d400540200b74011281848e202808382021a200471002384ec820b9a085720934682523413d900923a822990594d904e641245d106569059002901005b5008520c2271014021a0820e1002388011c16e4105cd042d90499341189a09ec80451d4114c82ca6c8273209256905174418080380802c0145001007004920200380092480e08021a2008b0402382000c31001900401c00924011c4004921000d081a080400d1800980802ce202490e40021a20047100028a011c2754105d50438a8293a822a2a0af500511d4118a82a9541545d1069aa092b882c83089c40480458208382008e12400a40801ab2021008e0aea082ea8216a822caa08c55057a80228ea08c54154aa0aa9aa092b8828ba20c0401c0801a00a280400700145101c1030023010059c408541d0008384008e20006180238279820eb2087260929304d36411f40122398230c8331641995c415364122e883c0f00041c10047080030c50025020069c40840238279820db2086a608a5304d56411f40112398230c83316419a6c824ae20a2e88301007020068024901001c006180400720382081a0840d0401005a038202e883009242068200401de980104fc08045120382000c3017441800a280401c0218c009240028a3e208210f2010031021a080030de88210b0c20116100470801144200321064100802d01c102b4828049200124881a0840d040080380802d01c102b8828045100145081a0840d0400803883209f180108fc0880188011441001c30013010059c404541d0008384008e200061802382d6820bca087250529282d36821f400a23a8230d0531682995a415354122f083c0f00041c10047080030c50015020069c404402382b6820bca086a504a5282d56821f400923a8230d05316829a6a824ad20a2f08301007040070028a00801a00514407040c008c040167102248720010d100238800145008e11d6083d4821c58249d209516097a80488e608c520d4a906a2f0834d90495a41642884e2044022c1041c1004709200320400d59008804704eb041ba410b52096560862b04bd40214730462906a548354d90495a4145e1060200e0800e0049201003400c300400d4070410341081a080200b4070405e10600a2840d0400803bd300209f8100492407040028a02f083001450080380431800a28009247c208422e80200620434100061bd208216184022c2008e100124840064a001a01005ba00494144471024041c1010d1002388011c239c107b1042b8829a382291c11ec80891cc114c41ca6a827310522f0832b882c800c80802da802290a2138812010d0410708011c4008e09ce083b88216c414c9c10c4e08f640428e608a620e535413988292b8828bc20c0401c1001c008a2010058018600200e0051401005a0382008688022c1008e080030c40064010070045100471000a284003400803903410419040200b407040ad20a0124800492206821034100200e0200b407040ae20a0114400514206821034100200e20c827c600423f02200620086108620bc3083e18210f0080780203c0081e002)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
private theorem ok24 : ∀ p ∈ b24.map Prod.fst, Impossible p :=
  of_valid b24 (by decide +kernel)

private def allReps : List Nat := List.flatten [b0.map Prod.fst, b1.map Prod.fst, b2.map Prod.fst, b3.map Prod.fst, b4.map Prod.fst, b5.map Prod.fst, b6.map Prod.fst, b7.map Prod.fst, b8.map Prod.fst, b9.map Prod.fst, b10.map Prod.fst, b11.map Prod.fst, b12.map Prod.fst, b13.map Prod.fst, b14.map Prod.fst, b15.map Prod.fst, b16.map Prod.fst, b17.map Prod.fst, b18.map Prod.fst, b19.map Prod.fst, b20.map Prod.fst, b21.map Prod.fst, b22.map Prod.fst, b23.map Prod.fst, b24.map Prod.fst]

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
  exact nomatch hl

set_option maxRecDepth 65536 in
private def certTree : SetTree := buildTreeAux 20 allReps

set_option maxRecDepth 65536 in
private theorem certTree_all : certTree.All Impossible :=
  buildTreeAux_all 20 allReps allReps_impossible

-- Fast O(log N) precomputed DegTree + bit-0 poolN split (C(10,k) <= 252!)
private def poolNA : List Nat := [7, 11, 19, 35, 13, 21, 37, 25, 41, 49]
private def poolNB : List Nat := [14, 22, 38, 26, 42, 50, 28, 44, 52, 56]

private lemma poolN_eq_append : poolN = poolNA ++ poolNB := rfl

private lemma filterPool_append (l1 l2 : List Nat) (S : Finset (Finset (Fin 7))) :
    filterPool (l1 ++ l2) S = filterPool l1 S ++ filterPool l2 S :=
  List.filter_append l1 l2

private lemma countBit_le_length (l : List Nat) (b : Nat) : countBit l b ≤ l.length := by
  induction l with
  | nil => simp [countBit]
  | cons m ms ih =>
    simp only [countBit_cons, List.length_cons]
    split_ifs <;> omega

private lemma countBit_eq_length_of_all (l : List Nat) (b : Nat)
    (h : ∀ m ∈ l, m.testBit b = true) : countBit l b = l.length := by
  induction l with
  | nil => simp [countBit]
  | cons m ms ih =>
    simp only [countBit_cons, List.length_cons, h m (List.mem_cons_self ..), ite_true]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

private lemma countBit_eq_zero_of_all (l : List Nat) (b : Nat)
    (h : ∀ m ∈ l, m.testBit b = false) : countBit l b = 0 := by
  induction l with
  | nil => simp [countBit]
  | cons m ms ih =>
    simp only [countBit_cons, h m (List.mem_cons_self ..), Bool.false_eq_true, ite_false, Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma poolNA_bit0 : ∀ m ∈ poolNA, m.testBit 0 = true := by decide +kernel
private lemma poolNB_bit0 : ∀ m ∈ poolNB, m.testBit 0 = false := by decide +kernel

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

private def treeNB4 : DegTree := buildDegTreeAux (chooseList poolNB 4) .empty

private lemma mem_treeNB4 {pNB : List Nat} (hsub : pNB.Sublist poolNB) (hlen : pNB.length = 4) :
    pNB ∈ treeNB4.lookup (degKey pNB) :=
  (mem_buildDegTreeAux (chooseList poolNB 4) .empty pNB (degKey pNB)).1
    ⟨mem_chooseList hsub hlen, rfl⟩

private def checkPairNA (pNA : List Nat) : Bool :=
  let k := degKey pNA
  if 149796 < k then true
  else
    (treeNB4.lookup (149796 - k)).all fun pNB =>
      certTree.mem (canonPack (pNA ++ pNB)).2

private def checkAllModNA (n rem : Nat) : Bool :=
  (chooseList poolNA 4).zipIdx.all fun x =>
    if x.2 % n == rem then checkPairNA x.1 else true

private theorem all_of_mod_na {α : Type} (l : List α) (f : α → Bool) (n : Nat) (hn : 0 < n)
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
private theorem checkAll_0 : checkAllModNA 15 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_1 : checkAllModNA 15 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_2 : checkAllModNA 15 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_3 : checkAllModNA 15 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_4 : checkAllModNA 15 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_5 : checkAllModNA 15 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_6 : checkAllModNA 15 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_7 : checkAllModNA 15 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_8 : checkAllModNA 15 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_9 : checkAllModNA 15 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_10 : checkAllModNA 15 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_11 : checkAllModNA 15 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_12 : checkAllModNA 15 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_13 : checkAllModNA 15 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem checkAll_14 : checkAllModNA 15 14 = true := by decide +kernel

private theorem checkAll_ok : (chooseList poolNA 4).all checkPairNA = true := by
  refine all_of_mod_na _ _ 15 (by omega) fun r hr => ?_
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

private lemma base13_in_target (k : Nat) (hk : k < 48) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base13, ofMask m ∈
      (insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}} : Finset (Finset (Fin 7))) := by decide +kernel
  have hp_inv : ∀ j : Fin 48, ∀ x ∈ pMasks,
      permMaskFast (symInvFun j.val) x ∈ pMasks ∧
      permMaskFast (symFun j.val) (permMaskFast (symInvFun j.val) x) = x := by decide +kernel
  have hsing : ∀ x ∈ ([1, 2, 4, 8, 16, 32] : List Nat), ∃ a : Fin 7, a ≠ 6 ∧ ofMask x = {a} := by decide +kernel
  have hfix6 : ∀ j : Fin 48, symPerm j.val 6 = 6 := by decide +kernel
  have huniv : ofMask 127 = (univ : Finset (Fin 7)) := by decide +kernel
  intro m hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_cons.mp h1 with rfl | h1'
    · refine mem_image.mpr ⟨univ, mem_insert_self _ _, ?_⟩
      ext x; simp [huniv]
    · obtain ⟨a, ha6, ha⟩ := hsing m h1'
      have hsym6 : (symPerm k).symm a ≠ 6 := by
        intro heq
        have := congrArg (symPerm k) heq
        rw [Equiv.apply_symm_apply, hfix6 ⟨k, hk⟩] at this
        exact ha6 this
      refine mem_image.mpr ⟨{(symPerm k).symm a}, ?_, ?_⟩
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(symPerm k).symm a, mem_erase.mpr ⟨hsym6, mem_univ _⟩, rfl⟩)))
      · rw [ha]; simp
  · have hpi := hp_inv ⟨k, hk⟩ m h2
    refine mem_image.mpr ⟨ofMask (permMaskFast (symInvFun k) m), ?_, ?_⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (hp_mem _ hpi.1)))
    · rw [← ofMask_permMask, ← permMaskFast_eq k hk, hpi.2]

private lemma base13_card_ne_three : ∀ m ∈ base13, (ofMask m).card ≠ 3 := by decide +kernel
private lemma base13_nodup : base13.Nodup := by decide +kernel
private lemma base13_lt : ∀ m ∈ base13, m < 128 := by decide +kernel
private lemma pools_card_three : ∀ m ∈ pool6 ++ poolN, (ofMask m).card = 3 ∧ m < 128 := by decide +kernel
private lemma pools_nodup : (pool6 ++ poolN).Nodup := by decide +kernel

set_option maxRecDepth 65536 in
private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro T
  dsimp only
  intro hTcard hT3 hdeg hex
  let T6 := T.filter (fun t => (6 : Fin 7) ∈ t)
  let TN := T.filter (fun t => (6 : Fin 7) ∉ t)
  have hT_eq : T6 ∪ TN = T := by ext t; simp only [T6, TN, mem_union, mem_filter]; tauto
  have hT_disj : Disjoint T6 TN := Finset.disjoint_left.mpr fun t h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have h6_pool : T6 ⊆ (pool6.map ofMask).toFinset := by
    have hEq : (((univ : Finset (Fin 7)).powersetCard 3).filter (fun t => (6 : Fin 7) ∈ t)) =
        (pool6.map ofMask).toFinset := by decide +kernel
    rw [← hEq]
    intro t ht
    obtain ⟨htT, h6t⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT3 t htT⟩, h6t⟩
  have hN_pool : TN ⊆ (poolN.map ofMask).toFinset := by
    have hEq : (((univ : Finset (Fin 7)).powersetCard 3).filter (fun t => (6 : Fin 7) ∉ t)) =
        (poolN.map ofMask).toFinset := by decide +kernel
    rw [← hEq]
    intro t ht
    obtain ⟨htT, h6t⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT3 t htT⟩, h6t⟩
  have hnd6 : pool6.Nodup := by decide +kernel
  have hndN : poolN.Nodup := by decide +kernel
  have hlt6 : ∀ m ∈ pool6, m < 128 := by decide +kernel
  have hltN : ∀ m ∈ poolN, m < 128 := by decide +kernel
  let p6 := filterPool pool6 T6
  let pN := filterPool poolN TN
  have hPdeg6 : (({{0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}} : Finset (Finset (Fin 7))).filter (fun p => (6 : Fin 7) ∈ p)).card = 6 := by decide +kernel
  have hT6card : T6.card = 0 := by have h := hdeg 6; simp only [ite_true] at h; rw [hPdeg6] at h; dsimp only [T6]; omega
  have hTNcard : TN.card = 8 := by
    have hsum : T6.card + TN.card = T.card := by rw [← card_union_of_disjoint hT_disj, hT_eq]
    omega
  have hl6 : p6.length = 0 := (filterPool_length hnd6 hlt6 h6_pool).trans hT6card
  have hlN : pN.length = 8 := (filterPool_length hndN hltN hN_pool).trans hTNcard
  have hdeg_split (a : Fin 7) :
      countBit p6 a.val + countBit pN a.val = (T.filter (fun t => a ∈ t)).card := by
    rw [filterPool_countBit hnd6 hlt6 h6_pool a, filterPool_countBit hndN hltN hN_pool a,
        ← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hT_disj),
        ← filter_union, hT_eq]
  have hPdeg0 : (({{0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg1 : (({{0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg2 : (({{0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg3 : (({{0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg4 : (({{0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg5 : (({{0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}} : Finset (Finset (Fin 7))).filter (fun p => (5 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit p6 0 + countBit pN 0 = 4 := by have h1 := hdeg 0; simp at h1; rw [hPdeg0] at h1; have h2 : countBit p6 0 + countBit pN 0 = (T.filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0; omega
  have hd1 : countBit p6 1 + countBit pN 1 = 4 := by have h1 := hdeg 1; simp at h1; rw [hPdeg1] at h1; have h2 : countBit p6 1 + countBit pN 1 = (T.filter (fun t => (1 : Fin 7) ∈ t)).card := hdeg_split 1; omega
  have hd2 : countBit p6 2 + countBit pN 2 = 4 := by have h1 := hdeg 2; simp at h1; rw [hPdeg2] at h1; have h2 : countBit p6 2 + countBit pN 2 = (T.filter (fun t => (2 : Fin 7) ∈ t)).card := hdeg_split 2; omega
  have hd3 : countBit p6 3 + countBit pN 3 = 4 := by have h1 := hdeg 3; simp at h1; rw [hPdeg3] at h1; have h2 : countBit p6 3 + countBit pN 3 = (T.filter (fun t => (3 : Fin 7) ∈ t)).card := hdeg_split 3; omega
  have hd4 : countBit p6 4 + countBit pN 4 = 4 := by have h1 := hdeg 4; simp at h1; rw [hPdeg4] at h1; have h2 : countBit p6 4 + countBit pN 4 = (T.filter (fun t => (4 : Fin 7) ∈ t)).card := hdeg_split 4; omega
  have hd5 : countBit p6 5 + countBit pN 5 = 4 := by have h1 := hdeg 5; simp at h1; rw [hPdeg5] at h1; have h2 : countBit p6 5 + countBit pN 5 = (T.filter (fun t => (5 : Fin 7) ∈ t)).card := hdeg_split 5; omega
  have hp6_nil : p6 = [] := List.eq_nil_of_length_eq_zero hl6
  let pNA := filterPool poolNA TN
  let pNB := filterPool poolNB TN
  have hpN_eq : pN = pNA ++ pNB := by
    show filterPool poolN TN = filterPool poolNA TN ++ filterPool poolNB TN
    rw [poolN_eq_append, filterPool_append]
  have hsubA : pNA.Sublist poolNA := filterPool_sublist poolNA TN
  have hsubB : pNB.Sublist poolNB := filterPool_sublist poolNB TN
  have hcA0 : countBit pNA 0 = pNA.length :=
    countBit_eq_length_of_all pNA 0 (fun m hm => poolNA_bit0 m (hsubA.subset hm))
  have hcB0 : countBit pNB 0 = 0 :=
    countBit_eq_zero_of_all pNB 0 (fun m hm => poolNB_bit0 m (hsubB.subset hm))
  have hlenA : pNA.length = 4 := by
    have h0 := hd0
    rw [hp6_nil, countBit_nil, hpN_eq, countBit_append, hcA0, hcB0] at h0
    omega
  have hlenB : pNB.length = 4 := by
    have hl := hlN
    rw [hpN_eq, List.length_append] at hl
    omega
  have hkey : degKey pNA + degKey pNB = 149796 := by
    have hb : ∀ b, countBit pNA b + countBit pNB b = countBit pN b := fun b => by
      rw [hpN_eq, countBit_append]
    rw [degKey_eq pNA, degKey_eq pNB]
    have h0 := hd0; have h1 := hd1; have h2 := hd2; have h3 := hd3; have h4 := hd4; have h5 := hd5
    rw [hp6_nil, countBit_nil] at h0 h1 h2 h3 h4 h5
    have e0 := hb 0; have e1 := hb 1; have e2 := hb 2; have e3 := hb 3; have e4 := hb 4; have e5 := hb 5
    omega
  have hpA_ok := List.all_eq_true.mp checkAll_ok pNA (mem_chooseList hsubA hlenA)
  unfold checkPairNA at hpA_ok
  dsimp only at hpA_ok
  have hnotgt : ¬ (149796 < degKey pNA) := by omega
  simp only [hnotgt, ite_false] at hpA_ok
  have hsub_key : 149796 - degKey pNA = degKey pNB := by omega
  rw [hsub_key] at hpA_ok
  have hmemB : pNB ∈ treeNB4.lookup (degKey pNB) := mem_treeNB4 hsubB hlenB
  have hcert : certTree.mem (canonPack (p6 ++ pN)).2 = true := by
    rw [hp6_nil, List.nil_append, hpN_eq]
    exact List.all_eq_true.mp hpA_ok pNB hmemB
  have himp : Impossible (canonPack (p6 ++ pN)).2 := SetTree.mem_all certTree_all hcert
  obtain ⟨k, hk, _, hpack⟩ := canonPack_spec (p6 ++ pN)
  rw [hpack] at himp
  let ts := p6 ++ pN
  have hts_sub : ts.Sublist (pool6 ++ poolN) := (filterPool_sublist pool6 T6).append (filterPool_sublist poolN TN)
  have hts_nd : ts.Nodup := pools_nodup.sublist hts_sub
  have hts_len : ts.length = 8 := by simp only [ts, List.length_append, hl6, hlN]
  let ms := base13 ++ permMasks k ts
  have hms_len : ms.length = 21 := by
    simp only [ms, List.length_append, permMasks, length_sortNat, List.length_map, hts_len]
    have hb13 : base13.length = 13 := by decide
    omega
  have hms_lt : ∀ m ∈ ms, m < 128 := by
    intro m hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact base13_lt m h1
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
    refine ⟨base13_nodup, nodup_sortNat ?_, ?_⟩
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
      exact base13_card_ne_three _ ha hc
  obtain ⟨G, L, tri, apart, hall, hcov⟩ := hex
  apply transport_impossible tri apart hall hcov (symPerm k) (p := pack21 ms)
  · intro i
    rw [rows_pack21 hms_len hms_lt i]
    have hmem_ms := List.getElem_mem (l := ms) (n := i.val) (by omega)
    rcases List.mem_append.mp hmem_ms with h1 | h2
    · exact base13_in_target k hk T _ h1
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

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 :=
  R38Unit21Proof.solve_all
