import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-
# Proof of `RamseyNumbers.ramsey_number_three_eight...H4.R1.H3`

Quotient the 470 valid `(D, Y, Z)` triple families for `A = {{1,5,6}, {2,5,6}, {3,5,6}}`
by the two label symmetries `2 <-> 3` and `5 <-> 6` to 124 canonical orbits, and discharge
every orbit via a compact 3-constructor (`C`/`U`/`B`) bitmask refutation tree checked in
the Lean kernel by `decide`.

Credit: @megasnappyjay
-/

namespace R38H3Proof

open Finset SimpleGraph

private abbrev U7 : Finset (Fin 7) := {0, 1, 2, 3, 4}
private abbrev P7 : Finset (Finset (Fin 7)) := {{0, 1}, {0, 2}, {0, 3}, {1, 4}}
private abbrev A7 : Finset (Finset (Fin 7)) := {{1, 5, 6}, {2, 5, 6}, {3, 5, 6}}

private def ofMask7 (b : Nat) : Finset (Fin 7) :=
  univ.filter fun x => b.testBit x.val

private def toMask7 (s : Finset (Fin 7)) : Nat :=
  (if (0 : Fin 7) ∈ s then 2 ^ 0 else 0) |||
  (if (1 : Fin 7) ∈ s then 2 ^ 1 else 0) |||
  (if (2 : Fin 7) ∈ s then 2 ^ 2 else 0) |||
  (if (3 : Fin 7) ∈ s then 2 ^ 3 else 0) |||
  (if (4 : Fin 7) ∈ s then 2 ^ 4 else 0) |||
  (if (5 : Fin 7) ∈ s then 2 ^ 5 else 0) |||
  (if (6 : Fin 7) ∈ s then 2 ^ 6 else 0)

private def ofMask21 (m : Nat) : Finset (Fin 21) :=
  univ.filter fun x => m.testBit x.val

private def popAux (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => popAux m k + if m.testBit k then 1 else 0

private def pop7 (b : Nat) : Nat := popAux b 7
private def pop21 (m : Nat) : Nat := popAux m 21

private def DCands : List Nat := [14, 21, 22, 25, 26, 28]
private def P2Cands : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]

private def baseRow : Nat → Nat
  | 0 => 127
  | 1 => 1   | 2 => 2   | 3 => 4   | 4 => 8   | 5 => 16  | 6 => 32  | 7 => 64
  | 8 => 3   | 9 => 5   | 10 => 9  | 11 => 18
  | 12 => 98 | 13 => 100 | 14 => 104
  | _ => 0

private def cfgRow (d0 d1 y0 y1 z0 z1 : Nat) : Nat → Nat
  | 15 => d0 | 16 => d1
  | 17 => y0 ||| 32 | 18 => y1 ||| 32
  | 19 => z0 ||| 64 | 20 => z1 ||| 64
  | k => baseRow k

private lemma cfgRow_15 (d0 d1 y0 y1 z0 z1 : Nat) : cfgRow d0 d1 y0 y1 z0 z1 15 = d0 := rfl
private lemma cfgRow_16 (d0 d1 y0 y1 z0 z1 : Nat) : cfgRow d0 d1 y0 y1 z0 z1 16 = d1 := rfl
private lemma cfgRow_17 (d0 d1 y0 y1 z0 z1 : Nat) : cfgRow d0 d1 y0 y1 z0 z1 17 = (y0 ||| 32) := rfl
private lemma cfgRow_18 (d0 d1 y0 y1 z0 z1 : Nat) : cfgRow d0 d1 y0 y1 z0 z1 18 = (y1 ||| 32) := rfl
private lemma cfgRow_19 (d0 d1 y0 y1 z0 z1 : Nat) : cfgRow d0 d1 y0 y1 z0 z1 19 = (z0 ||| 64) := rfl
private lemma cfgRow_20 (d0 d1 y0 y1 z0 z1 : Nat) : cfgRow d0 d1 y0 y1 z0 z1 20 = (z1 ||| 64) := rfl

private def cfgLabel (d0 d1 y0 y1 z0 z1 : Nat) (i : Fin 21) : Finset (Fin 7) :=
  ofMask7 (cfgRow d0 d1 y0 y1 z0 z1 i.val)

private def packCfg (d0 d1 y0 y1 z0 z1 : Nat) : Nat :=
  d0 + 32 * (d1 + 32 * (y0 + 32 * (y1 + 32 * (z0 + 32 * z1))))

private def swap23Mask (m : Nat) : Nat :=
  (m &&& 115) ||| (if m.testBit 2 then 8 else 0) ||| (if m.testBit 3 then 4 else 0)

private def swap56Mask (m : Nat) : Nat :=
  (m &&& 31) ||| (if m.testBit 5 then 64 else 0) ||| (if m.testBit 6 then 32 else 0)

private def swap23Perm : Equiv.Perm (Fin 7) := Equiv.swap (2 : Fin 7) (3 : Fin 7)
private def swap56Perm : Equiv.Perm (Fin 7) := Equiv.swap (5 : Fin 7) (6 : Fin 7)

private def bitAt (m a : Nat) : Nat := if m.testBit a then 1 else 0

private def degOk (d0 d1 y0 y1 z0 z1 : Nat) : Bool :=
  bitAt d0 0 + bitAt d1 0 + bitAt y0 0 + bitAt y1 0 + bitAt z0 0 + bitAt z1 0 == 2 &&
  bitAt d0 1 + bitAt d1 1 + bitAt y0 1 + bitAt y1 1 + bitAt z0 1 + bitAt z1 1 == 2 &&
  bitAt d0 2 + bitAt d1 2 + bitAt y0 2 + bitAt y1 2 + bitAt z0 2 + bitAt z1 2 == 3 &&
  bitAt d0 3 + bitAt d1 3 + bitAt y0 3 + bitAt y1 3 + bitAt z0 3 + bitAt z1 3 == 3 &&
  bitAt d0 4 + bitAt d1 4 + bitAt y0 4 + bitAt y1 4 + bitAt z0 4 + bitAt z1 4 == 4

private def setSym (m u v : Nat) : Nat :=
  m ||| (1 <<< (21 * u + v)) ||| (1 <<< (21 * v + u))

private def row21 (m i : Nat) : Nat :=
  (m >>> (21 * i)) &&& 2097151

private def unionMaskAux (row : Nat → Nat) (I : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => unionMaskAux row I k ||| if I.testBit k then row k else 0

private def initForbRow (row : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    let r := initForbRow row i j
    if i == j || (row i &&& row j) != 0 then r ||| (1 <<< j) else r

private def initForbAux (row : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => initForbAux row i ||| (initForbRow row i 21 <<< (21 * i))

private def addTriAux (nu nv forb u v : Nat) : Nat → Nat
  | 0 => forb
  | w + 1 =>
    let f1 := addTriAux nu nv forb u v w
    let f2 := if nu.testBit w then setSym f1 v w else f1
    if nv.testBit w then setSym f2 u w else f2

private def allForbAux (I forb u v : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    allForbAux I forb u v i &&
    if I.testBit i then
      let r := row21 forb i
      let r' := if i == u then r ||| (1 <<< v) else if i == v then r ||| (1 <<< u) else r
      (I &&& r') == I
    else true

private inductive ProofTree where
  | C (I : Nat) : ProofTree
  | U (I u v : Nat) (next : ProofTree) : ProofTree
  | B (u v : Nat) (yes no : ProofTree) : ProofTree

open ProofTree

private def checkTree (row : Nat → Nat) (adj forb : Nat) : ProofTree → Bool
  | C I =>
    pop7 (unionMaskAux row I 21) < pop21 I && allForbAux I forb 21 21 21
  | U I u v next =>
    u < 21 && v < 21 &&
    pop7 (unionMaskAux row I 21) < pop21 I &&
    allForbAux I forb u v 21 &&
    checkTree row (setSym adj u v) (addTriAux (row21 adj u) (row21 adj v) forb u v 21) next
  | B u v yes no =>
    u < 21 && v < 21 &&
    checkTree row (setSym adj u v) (addTriAux (row21 adj u) (row21 adj v) forb u v 21) yes &&
    checkTree row adj (setSym forb u v) no

private def checkEntry (e : (Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) : Bool :=
  let (d0, d1, y0, y1, z0, z1) := e.1
  let row := cfgRow d0 d1 y0 y1 z0 z1
  checkTree row 0 (initForbAux row 21) e.2

/- ### Bitmask and soundness lemmas -/

private lemma popAux_eq_sum (m n : Nat) :
    popAux m n = ∑ i ∈ Finset.range n, if m.testBit i then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [popAux, Finset.sum_range_succ, ih]

private lemma pop7_eq_card (b : Nat) : pop7 b = (ofMask7 b).card := by
  rw [pop7, popAux_eq_sum, ofMask7, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if b.testBit i = true then 1 else 0)]

private lemma pop21_eq_card (m : Nat) : pop21 m = (ofMask21 m).card := by
  rw [pop21, popAux_eq_sum, ofMask21, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if m.testBit i = true then 1 else 0)]

private lemma testBit_unionMaskAux (row : Nat → Nat) (I k j : Nat) :
    (unionMaskAux row I k).testBit j = true ↔
      ∃ i < k, I.testBit i = true ∧ (row i).testBit j = true := by
  induction k with
  | zero => simp [unionMaskAux]
  | succ k ih =>
    simp only [unionMaskAux, Nat.testBit_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hI, hr⟩ | hk)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hI, hr⟩
      · by_cases hIk : I.testBit k = true
        · rw [if_pos hIk] at hk
          exact ⟨k, Nat.lt_succ_self k, hIk, hk⟩
        · rw [if_neg hIk] at hk
          simp at hk
    · rintro ⟨i, hi, hI, hr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hI, hr⟩
      · exact Or.inr (by rw [if_pos hI]; exact hr)

private lemma ofMask7_unionMask (row : Nat → Nat) (I : Nat) :
    ofMask7 (unionMaskAux row I 21) = (ofMask21 I).biUnion (fun i => ofMask7 (row i.val)) := by
  ext x
  simp only [ofMask7, ofMask21, mem_filter, mem_univ, true_and, mem_biUnion, testBit_unionMaskAux]
  constructor
  · rintro ⟨i, hi, hI, hr⟩
    exact ⟨⟨i, hi⟩, hI, hr⟩
  · rintro ⟨i, hI, hr⟩
    exact ⟨i.val, i.isLt, hI, hr⟩

private lemma mask21_testBit_lt (j : Nat) (hj : j < 21) : (2097151 : Nat).testBit j = true := by
  revert j; decide

private lemma testBit_row21 (m i j : Nat) (hj : j < 21) :
    (row21 m i).testBit j = m.testBit (21 * i + j) := by
  simp only [row21, Nat.testBit_and, Nat.testBit_shiftRight, mask21_testBit_lt j hj, Bool.and_true]

private lemma testBit_setSym {m u v i j : Nat} (hu : u < 21) (hv : v < 21)
    (_hi : i < 21) (hj : j < 21) :
    (setSym m u v).testBit (21 * i + j) = true ↔
      m.testBit (21 * i + j) = true ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  simp only [setSym, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
    Nat.testBit_one_eq_true_iff_self_eq_zero, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((hm | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl hm
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (hm | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl hm)
    · exact Or.inl (Or.inr ⟨le_rfl, by omega⟩)
    · exact Or.inr ⟨le_rfl, by omega⟩

private def Witness (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)) : Prop :=
  G.CliqueFree 3 ∧
  (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
  (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)

private def ValidState (G : SimpleGraph (Fin 21)) (adj forb : Nat) : Prop :=
  (∀ i j : Fin 21, adj.testBit (21 * i.val + j.val) = true → G.Adj i j) ∧
  (∀ i j : Fin 21, forb.testBit (21 * i.val + j.val) = true → ¬ G.Adj i j)

private lemma no_tri {G : SimpleGraph (Fin 21)} (htf : G.CliqueFree 3)
    {a b c : Fin 21} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c := by
  intro hbc
  have hab' : a ≠ b := hab.ne
  have hac' : a ≠ c := hac.ne
  have hbc' : b ≠ c := hbc.ne
  have hcl : G.IsNClique 3 {a, b, c} := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
    · simp [hab', hac', hbc']
  exact htf {a, b, c} hcl

private lemma validForb_setSym {G : SimpleGraph (Fin 21)} {forb : Nat}
    (hf : ∀ i j : Fin 21, forb.testBit (21 * i.val + j.val) = true → ¬ G.Adj i j)
    {u v : Nat} (hu : u < 21) (hv : v < 21) (huv : ¬ G.Adj ⟨u, hu⟩ ⟨v, hv⟩) :
    ∀ i j : Fin 21, (setSym forb u v).testBit (21 * i.val + j.val) = true → ¬ G.Adj i j := by
  intro i j hbit
  rcases (testBit_setSym hu hv i.isLt j.isLt).mp hbit with hm | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact hf i j hm
  · have hi' : i = ⟨u, hu⟩ := Fin.ext hi
    have hj' : j = ⟨v, hv⟩ := Fin.ext hj
    subst hi'; subst hj'; exact huv
  · have hi' : i = ⟨v, hv⟩ := Fin.ext hi
    have hj' : j = ⟨u, hu⟩ := Fin.ext hj
    subst hi'; subst hj'; exact fun h => huv h.symm

private lemma validAdj_setSym {G : SimpleGraph (Fin 21)} {adj : Nat}
    (ha : ∀ i j : Fin 21, adj.testBit (21 * i.val + j.val) = true → G.Adj i j)
    {u v : Nat} (hu : u < 21) (hv : v < 21) (huv : G.Adj ⟨u, hu⟩ ⟨v, hv⟩) :
    ∀ i j : Fin 21, (setSym adj u v).testBit (21 * i.val + j.val) = true → G.Adj i j := by
  intro i j hbit
  rcases (testBit_setSym hu hv i.isLt j.isLt).mp hbit with hm | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact ha i j hm
  · have hi' : i = ⟨u, hu⟩ := Fin.ext hi
    have hj' : j = ⟨v, hv⟩ := Fin.ext hj
    subst hi'; subst hj'; exact huv
  · have hi' : i = ⟨v, hv⟩ := Fin.ext hi
    have hj' : j = ⟨u, hu⟩ := Fin.ext hj
    subst hi'; subst hj'; exact huv.symm

private lemma validForb_addTriAux {G : SimpleGraph (Fin 21)} (htf : G.CliqueFree 3)
    {adj forb : Nat} (hv : ValidState G adj forb)
    {u v : Nat} (hu : u < 21) (hvv : v < 21) (huv : G.Adj ⟨u, hu⟩ ⟨v, hvv⟩) :
    ∀ k ≤ 21, ∀ i j : Fin 21,
      (addTriAux (row21 adj u) (row21 adj v) forb u v k).testBit
        (21 * i.val + j.val) = true → ¬ G.Adj i j := by
  intro k hk
  induction k with
  | zero => exact hv.2
  | succ w ih =>
    have hw : w < 21 := by omega
    have hf1 := ih (by omega)
    dsimp only [addTriAux]
    set f2 := if (row21 adj u).testBit w then
        setSym (addTriAux (row21 adj u) (row21 adj v) forb u v w) v w
      else addTriAux (row21 adj u) (row21 adj v) forb u v w
    have hf2 : ∀ i j : Fin 21, f2.testBit (21 * i.val + j.val) = true → ¬ G.Adj i j := by
      dsimp only [f2]
      by_cases hbit : (row21 adj u).testBit w = true
      · rw [if_pos hbit]
        rw [testBit_row21 adj u w hw] at hbit
        exact validForb_setSym hf1 hvv hw (no_tri htf huv (hv.1 ⟨u, hu⟩ ⟨w, hw⟩ hbit))
      · rw [if_neg hbit]
        exact hf1
    by_cases hbit : (row21 adj v).testBit w = true
    · rw [if_pos hbit]
      rw [testBit_row21 adj v w hw] at hbit
      exact validForb_setSym hf2 hu hw (no_tri htf huv.symm (hv.1 ⟨v, hvv⟩ ⟨w, hw⟩ hbit))
    · rw [if_neg hbit]
      exact hf2

private lemma testBit_initForbRow (row : Nat → Nat) (i k t : Nat)
    (h : (initForbRow row i k).testBit t = true) :
    t < k ∧ (i = t ∨ (row i &&& row t) ≠ 0) := by
  induction k with
  | zero => simp [initForbRow] at h
  | succ j ih =>
    dsimp only [initForbRow] at h
    split_ifs at h with hcond
    · rw [Nat.testBit_lor, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · obtain ⟨ht, hc⟩ := ih h1
        exact ⟨Nat.lt_succ_of_lt ht, hc⟩
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
        have ht : t = j := by omega
        subst ht
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
        exact ⟨Nat.lt_succ_self t, hcond⟩
    · obtain ⟨ht, hc⟩ := ih h
      exact ⟨Nat.lt_succ_of_lt ht, hc⟩

private lemma validForb_initForbAux {G : SimpleGraph (Fin 21)} {row : Nat → Nat}
    (hbound : ∀ i : Fin 21, row i.val < 128)
    (hdisj : ∀ i j : Fin 21, G.Adj i j → Disjoint (ofMask7 (row i.val)) (ofMask7 (row j.val))) :
    ∀ k ≤ 21, ∀ i j : Fin 21,
      (initForbAux row k).testBit (21 * i.val + j.val) = true → ¬ G.Adj i j := by
  intro k hk
  induction k with
  | zero => intro i j h; simp [initForbAux] at h
  | succ m ih =>
    intro i j hbit
    dsimp only [initForbAux] at hbit
    rw [Nat.testBit_lor, Bool.or_eq_true] at hbit
    rcases hbit with h1 | h2
    · exact ih (by omega) i j h1
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hle, hrow⟩ := h2
      obtain ⟨htlt, hcond⟩ := testBit_initForbRow row m 21 _ hrow
      have hi : i.val = m := by omega
      have hj : j.val = 21 * i.val + j.val - 21 * m := by omega
      rw [← hj, ← hi] at hcond
      intro hadj
      rcases hcond with heq | hne
      · exact hadj.ne (Fin.ext heq)
      · have hex : ∃ b : Nat, (row i.val &&& row j.val).testBit b = true := by
          by_contra hno
          push Not at hno
          apply hne
          apply Nat.eq_of_testBit_eq
          intro b
          have := hno b
          cases hb : (row i.val &&& row j.val).testBit b
          · simp
          · exact absurd hb this
        obtain ⟨b, hb⟩ := hex
        rw [Nat.testBit_and, Bool.and_eq_true] at hb
        have hblt : b < 7 := by
          by_contra hge
          have hpow : 128 ≤ 2 ^ b := by
            calc (128 : Nat) = 2 ^ 7 := by decide
              _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          have hlt := lt_of_lt_of_le (hbound i) hpow
          have hf : (row i.val).testBit b = false := Nat.testBit_lt_two_pow hlt
          rw [hf] at hb
          exact Bool.false_ne_true hb.1
        have hmem1 : ⟨b, hblt⟩ ∈ ofMask7 (row i.val) := by simp [ofMask7, hb.1]
        have hmem2 : ⟨b, hblt⟩ ∈ ofMask7 (row j.val) := by simp [ofMask7, hb.2]
        exact Finset.disjoint_left.mp (hdisj i j hadj) hmem1 hmem2

private lemma allForbAux_spec {I forb u v : Nat} :
    ∀ k ≤ 21, allForbAux I forb u v k = true →
      ∀ i j : Fin 21, i.val < k → I.testBit i.val = true → I.testBit j.val = true →
        ¬ (i.val = u ∧ j.val = v) → ¬ (i.val = v ∧ j.val = u) →
        forb.testBit (21 * i.val + j.val) = true := by
  intro k hk h
  induction k with
  | zero => intro i _ hi; omega
  | succ m ih =>
    simp only [allForbAux, Bool.and_eq_true] at h
    intro i j hilt hIi hIj hne1 hne2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
    · exact ih (by omega) h.1 i j hlt hIi hIj hne1 hne2
    · have hIm : I.testBit m = true := heq ▸ hIi
      have hrow := h.2
      rw [if_pos hIm, beq_iff_eq] at hrow
      have hbit : ((I &&& (if m == u then row21 forb m ||| (1 <<< v)
          else if m == v then row21 forb m ||| (1 <<< u) else row21 forb m)).testBit j.val) = true := by
        rw [hrow]; exact hIj
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      have hr := hbit.2
      rw [← heq] at hr
      have hrf : (row21 forb i.val).testBit j.val = true := by
        split_ifs at hr with hmu hmv
        · simp only [beq_iff_eq] at hmu
          rw [Nat.testBit_lor, Bool.or_eq_true] at hr
          rcases hr with hr1 | hr2
          · exact hr1
          · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
              Nat.testBit_one_eq_true_iff_self_eq_zero] at hr2
            exact absurd ⟨hmu, by omega⟩ hne1
        · simp only [beq_iff_eq] at hmv
          rw [Nat.testBit_lor, Bool.or_eq_true] at hr
          rcases hr with hr1 | hr2
          · exact hr1
          · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
              Nat.testBit_one_eq_true_iff_self_eq_zero] at hr2
            exact absurd ⟨hmv, by omega⟩ hne2
        · exact hr
      rwa [testBit_row21 forb i.val j.val j.isLt] at hrf

private lemma checkTree_sound {G : SimpleGraph (Fin 21)} {row : Nat → Nat}
    (hw : Witness G (fun i => ofMask7 (row i.val))) :
    ∀ (t : ProofTree) (adj forb : Nat),
      ValidState G adj forb → checkTree row adj forb t = true → False := by
  intro t
  induction t with
  | C I =>
    intro adj forb hv hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hcl : Gᶜ.IsClique (ofMask21 I) := by
      intro i hi j hj hij
      simp only [mem_coe, ofMask21, mem_filter, mem_univ, true_and] at hi hj
      refine ⟨hij, hv.2 i j (allForbAux_spec 21 le_rfl hchk.2 i j i.isLt hi hj ?_ ?_)⟩
      · intro h; omega
      · intro h; omega
    have hle := hw.2.2 (ofMask21 I) hcl
    rw [← ofMask7_unionMask, ← pop7_eq_card, ← pop21_eq_card] at hle
    exact Nat.not_le_of_lt hchk.1 hle
  | U I u v next ih =>
    intro adj forb hv hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hu, hvv⟩, hlt⟩, hforb⟩, hnext⟩
    have huv : G.Adj ⟨u, hu⟩ ⟨v, hvv⟩ := by
      by_contra hno
      have hcl : Gᶜ.IsClique (ofMask21 I) := by
        intro i hi j hj hij
        simp only [mem_coe, ofMask21, mem_filter, mem_univ, true_and] at hi hj
        refine ⟨hij, ?_⟩
        by_cases h1 : i.val = u ∧ j.val = v
        · have hi' : i = ⟨u, hu⟩ := Fin.ext h1.1
          have hj' : j = ⟨v, hvv⟩ := Fin.ext h1.2
          subst hi'; subst hj'; exact hno
        · by_cases h2 : i.val = v ∧ j.val = u
          · have hi' : i = ⟨v, hvv⟩ := Fin.ext h2.1
            have hj' : j = ⟨u, hu⟩ := Fin.ext h2.2
            subst hi'; subst hj'; exact fun h => hno h.symm
          · exact hv.2 i j (allForbAux_spec 21 le_rfl hforb i j i.isLt hi hj h1 h2)
      have hle := hw.2.2 (ofMask21 I) hcl
      rw [← ofMask7_unionMask, ← pop7_eq_card, ← pop21_eq_card] at hle
      exact Nat.not_le_of_lt hlt hle
    exact ih (setSym adj u v) (addTriAux (row21 adj u) (row21 adj v) forb u v 21)
      ⟨validAdj_setSym hv.1 hu hvv huv, validForb_addTriAux hw.1 hv hu hvv huv 21 le_rfl⟩ hnext
  | B u v yes no ihy ihn =>
    intro adj forb hv hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hu, hvv⟩, hyes⟩, hno⟩
    by_cases huv : G.Adj ⟨u, hu⟩ ⟨v, hvv⟩
    · exact ihy (setSym adj u v) (addTriAux (row21 adj u) (row21 adj v) forb u v 21)
        ⟨validAdj_setSym hv.1 hu hvv huv, validForb_addTriAux hw.1 hv hu hvv huv 21 le_rfl⟩ hyes
    · exact ihn adj (setSym forb u v)
        ⟨hv.1, validForb_setSym hv.2 hu hvv huv⟩ hno

/- ### Symmetry and pullback of 21-vertex witnesses -/

private lemma witness_pullback {G : SimpleGraph (Fin 21)} {L1 L2 : Fin 21 → Finset (Fin 7)}
    (hw : Witness G L1) (hinj : Function.Injective L2)
    (hsub : ∀ i : Fin 21, ∃ j : Fin 21, L1 j = L2 i) :
    ∃ G' : SimpleGraph (Fin 21), Witness G' L2 := by
  choose f hf using hsub
  have hfinj : Function.Injective f := by
    intro a b hab
    apply hinj
    rw [← hf a, ← hf b, hab]
  let G' : SimpleGraph (Fin 21) := G.comap f
  refine ⟨G', ?_, ?_, ?_⟩
  · intro s hs
    have hcl : G.IsNClique 3 (s.image f) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [mem_coe, mem_image] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact hs.1 ha hb (fun h => hxy (congrArg f h))
      · rw [card_image_of_injective s hfinj, hs.2]
    exact hw.1 (s.image f) hcl
  · intro i j hij
    rw [← hf i, ← hf j]
    exact hw.2.1 (f i) (f j) hij
  · intro I hI
    have hIc : Gᶜ.IsClique (I.image f) := by
      intro x hx y hy hxy
      simp only [mem_coe, mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := fun h => hxy (congrArg f h)
      exact ⟨hxy, (hI ha hb hab).2⟩
    have hle := hw.2.2 (I.image f) hIc
    rw [card_image_of_injective I hfinj] at hle
    have hbi : (I.image f).biUnion L1 = I.biUnion L2 := by
      ext x
      simp only [mem_biUnion, mem_image]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
        exact ⟨i, hi, hf i ▸ hx⟩
      · rintro ⟨i, hi, hx⟩
        exact ⟨f i, ⟨i, hi, rfl⟩, (hf i).symm ▸ hx⟩
    rwa [hbi] at hle

private lemma witness_perm {G : SimpleGraph (Fin 21)} {L : Fin 21 → Finset (Fin 7)}
    (hw : Witness G L) (σ : Equiv.Perm (Fin 7)) :
    Witness G (fun i => (L i).image σ) := by
  refine ⟨hw.1, ?_, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, hab⟩ := mem_image.mp hy
    exact Finset.disjoint_left.mp (hw.2.1 i j hij) ha (σ.injective hab ▸ hb)
  · intro I hI
    have hbi : I.biUnion (fun i => (L i).image σ) = (I.biUnion L).image σ := by
      ext x
      simp only [mem_biUnion, mem_image]
      constructor
      · rintro ⟨i, hi, a, ha, rfl⟩
        exact ⟨a, ⟨i, hi, ha⟩, rfl⟩
      · rintro ⟨a, ⟨i, hi, ha⟩, rfl⟩
        exact ⟨i, hi, a, ha, rfl⟩
    rw [hbi, card_image_of_injective _ σ.injective]
    exact hw.2.2 I hI

private lemma mem_iff_testBit_toMask7 (s : Finset (Fin 7)) (a : Fin 7) :
    a ∈ s ↔ (toMask7 s).testBit a.val = true := by
  have hbit (p : Prop) [Decidable p] (v k : Nat) :
      (if p then v else 0).testBit k = if p then v.testBit k else false := by
    split_ifs <;> simp
  unfold toMask7
  simp only [Nat.testBit_lor, hbit, Nat.testBit_two_pow]
  fin_cases a <;> simp

private lemma ofMask7_toMask7 (s : Finset (Fin 7)) : ofMask7 (toMask7 s) = s := by
  ext a
  simp only [ofMask7, mem_filter, mem_univ, true_and, ← mem_iff_testBit_toMask7]

set_option maxRecDepth 20000 in
private lemma toMask7_D_mem : ∀ s ∈ U7.powersetCard 3,
    (P7.filter (fun p => p ⊆ s)).card ≤ 1 → toMask7 s ∈ DCands := by
  decide

set_option maxRecDepth 20000 in
private lemma toMask7_Y_mem : ∀ s ∈ (U7.powersetCard 2).image (insert 5),
    ∃ p ∈ P2Cands, toMask7 s = p ||| 32 := by
  decide

set_option maxRecDepth 20000 in
private lemma toMask7_Z_mem : ∀ s ∈ (U7.powersetCard 2).image (insert 6),
    ∃ p ∈ P2Cands, toMask7 s = p ||| 64 := by
  decide

private lemma image_swap23_ofMask7 (m : Nat) (hm : m < 128) :
    (ofMask7 m).image swap23Perm = ofMask7 (swap23Mask m) := by
  revert m; decide

private lemma image_swap56_ofMask7 (m : Nat) (hm : m < 128) :
    (ofMask7 m).image swap56Perm = ofMask7 (swap56Mask m) := by
  revert m; decide

private lemma ofMask7_inj : ∀ a < 128, ∀ b < 128, ofMask7 a = ofMask7 b → a = b := by
  intro a ha b hb h
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · have hmem : (⟨k, hk⟩ : Fin 7) ∈ ofMask7 a ↔ (⟨k, hk⟩ : Fin 7) ∈ ofMask7 b := by rw [h]
    simpa [ofMask7] using hmem
  · have hpow : 128 ≤ 2 ^ k := by
      calc (128 : Nat) = 2 ^ 7 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

private lemma baseRow_lt_128 : ∀ i < 15, baseRow i < 128 := by decide

private lemma baseRow_inj : ∀ i < 15, ∀ j < 15, baseRow i = baseRow j → i = j := by decide

private lemma baseRow_ne_D : ∀ i < 15, ∀ d ∈ DCands, baseRow i ≠ d := by decide
private lemma baseRow_ne_Y : ∀ i < 15, ∀ y ∈ P2Cands, baseRow i ≠ (y ||| 32) := by decide
private lemma baseRow_ne_Z : ∀ i < 15, ∀ z ∈ P2Cands, baseRow i ≠ (z ||| 64) := by decide
private lemma D_ne_Y : ∀ d ∈ DCands, ∀ y ∈ P2Cands, d ≠ (y ||| 32) := by decide
private lemma D_ne_Z : ∀ d ∈ DCands, ∀ z ∈ P2Cands, d ≠ (z ||| 64) := by decide
private lemma Y_ne_Z : ∀ y ∈ P2Cands, ∀ z ∈ P2Cands, (y ||| 32) ≠ (z ||| 64) := by decide
private lemma Y_or32_inj : ∀ a ∈ P2Cands, ∀ b ∈ P2Cands, (a ||| 32) = (b ||| 32) → a = b := by decide
private lemma Z_or64_inj : ∀ a ∈ P2Cands, ∀ b ∈ P2Cands, (a ||| 64) = (b ||| 64) → a = b := by decide
private lemma D_lt_32 : ∀ d ∈ DCands, d < 32 := by decide
private lemma P2_lt_32 : ∀ p ∈ P2Cands, p < 32 := by decide
private lemma or32_lt_128 : ∀ x < 32, (x ||| 32) < 128 := by decide
private lemma or64_lt_128 : ∀ x < 32, (x ||| 64) < 128 := by decide

private lemma cfgRow_lt_128 (d0 d1 y0 y1 z0 z1 : Nat)
    (hd0 : d0 ∈ DCands) (hd1 : d1 ∈ DCands)
    (hy0 : y0 ∈ P2Cands) (hy1 : y1 ∈ P2Cands)
    (hz0 : z0 ∈ P2Cands) (hz1 : z1 ∈ P2Cands) :
    ∀ i : Fin 21, cfgRow d0 d1 y0 y1 z0 z1 i.val < 128 := by
  intro ⟨k, hk⟩
  by_cases h15 : k < 15
  · have : cfgRow d0 d1 y0 y1 z0 z1 k = baseRow k := by
      unfold cfgRow; split <;> first | rfl | omega
    rw [this]; exact baseRow_lt_128 k h15
  · interval_cases k
    · exact lt_trans (D_lt_32 d0 hd0) (by decide)
    · exact lt_trans (D_lt_32 d1 hd1) (by decide)
    · exact or32_lt_128 y0 (P2_lt_32 y0 hy0)
    · exact or32_lt_128 y1 (P2_lt_32 y1 hy1)
    · exact or64_lt_128 z0 (P2_lt_32 z0 hz0)
    · exact or64_lt_128 z1 (P2_lt_32 z1 hz1)

private lemma cfgRow_eq_base {d0 d1 y0 y1 z0 z1 k : Nat} (hk : k < 15) :
    cfgRow d0 d1 y0 y1 z0 z1 k = baseRow k := by
  unfold cfgRow; split <;> first | rfl | omega

private lemma cfgRow_inj (d0 d1 y0 y1 z0 z1 : Nat)
    (hd0 : d0 ∈ DCands) (hd1 : d1 ∈ DCands) (hd : d0 < d1)
    (hy0 : y0 ∈ P2Cands) (hy1 : y1 ∈ P2Cands) (hy : y0 < y1)
    (hz0 : z0 ∈ P2Cands) (hz1 : z1 ∈ P2Cands) (hz : z0 < z1) :
    Function.Injective (cfgLabel d0 d1 y0 y1 z0 z1) := by
  have hlt := cfgRow_lt_128 d0 d1 y0 y1 z0 z1 hd0 hd1 hy0 hy1 hz0 hz1
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have heq := ofMask7_inj _ (hlt ⟨i, hi⟩) _ (hlt ⟨j, hj⟩) hij
  dsimp only at heq
  apply Fin.ext
  by_cases hi15 : i < 15 <;> by_cases hj15 : j < 15
  · rw [cfgRow_eq_base hi15, cfgRow_eq_base hj15] at heq
    exact baseRow_inj i hi15 j hj15 heq
  · rw [cfgRow_eq_base hi15] at heq
    interval_cases j
    · exact absurd heq (baseRow_ne_D i hi15 d0 hd0)
    · exact absurd heq (baseRow_ne_D i hi15 d1 hd1)
    · exact absurd heq (baseRow_ne_Y i hi15 y0 hy0)
    · exact absurd heq (baseRow_ne_Y i hi15 y1 hy1)
    · exact absurd heq (baseRow_ne_Z i hi15 z0 hz0)
    · exact absurd heq (baseRow_ne_Z i hi15 z1 hz1)
  · rw [cfgRow_eq_base hj15] at heq
    interval_cases i
    · exact absurd heq.symm (baseRow_ne_D j hj15 d0 hd0)
    · exact absurd heq.symm (baseRow_ne_D j hj15 d1 hd1)
    · exact absurd heq.symm (baseRow_ne_Y j hj15 y0 hy0)
    · exact absurd heq.symm (baseRow_ne_Y j hj15 y1 hy1)
    · exact absurd heq.symm (baseRow_ne_Z j hj15 z0 hz0)
    · exact absurd heq.symm (baseRow_ne_Z j hj15 z1 hz1)
  · interval_cases i <;> interval_cases j <;>
      simp only [cfgRow_15, cfgRow_16, cfgRow_17, cfgRow_18, cfgRow_19, cfgRow_20] at heq
    all_goals first
      | rfl
      | omega
      | exact absurd heq (D_ne_Y _ ‹_› _ ‹_›)
      | exact absurd heq.symm (D_ne_Y _ ‹_› _ ‹_›)
      | exact absurd heq (D_ne_Z _ ‹_› _ ‹_›)
      | exact absurd heq.symm (D_ne_Z _ ‹_› _ ‹_›)
      | exact absurd heq (Y_ne_Z _ ‹_› _ ‹_›)
      | exact absurd heq.symm (Y_ne_Z _ ‹_› _ ‹_›)
      | exact absurd (Y_or32_inj _ ‹_› _ ‹_› heq) (by omega)
      | exact absurd (Z_or64_inj _ ‹_› _ ‹_› heq) (by omega)

private lemma base_swap56_exists : ∀ i < 15, ∃ j < 15, swap56Mask (baseRow j) = baseRow i := by decide
private lemma base_swap23_exists : ∀ i < 15, ∃ j < 15, swap23Mask (baseRow j) = baseRow i := by decide
private lemma swap56Mask_D : ∀ d ∈ DCands, swap56Mask d = d := by decide
private lemma swap56Mask_Y : ∀ p ∈ P2Cands, swap56Mask (p ||| 32) = (p ||| 64) := by decide
private lemma swap56Mask_Z : ∀ p ∈ P2Cands, swap56Mask (p ||| 64) = (p ||| 32) := by decide
private lemma swap23Mask_Y : ∀ p ∈ P2Cands, swap23Mask (p ||| 32) = (swap23Mask p ||| 32) := by decide
private lemma swap23Mask_Z : ∀ p ∈ P2Cands, swap23Mask (p ||| 64) = (swap23Mask p ||| 64) := by decide

private lemma cfg_swap56_exists (d0 d1 y0 y1 z0 z1 : Nat)
    (hd0 : d0 ∈ DCands) (hd1 : d1 ∈ DCands)
    (hy0 : y0 ∈ P2Cands) (hy1 : y1 ∈ P2Cands)
    (hz0 : z0 ∈ P2Cands) (hz1 : z1 ∈ P2Cands) :
    ∀ i : Fin 21, ∃ j : Fin 21,
      (cfgLabel d0 d1 y0 y1 z0 z1 j).image swap56Perm = cfgLabel d0 d1 z0 z1 y0 y1 i := by
  have hlt := cfgRow_lt_128 d0 d1 y0 y1 z0 z1 hd0 hd1 hy0 hy1 hz0 hz1
  intro ⟨k, hk⟩
  by_cases h15 : k < 15
  · obtain ⟨j, hj, hjeq⟩ := base_swap56_exists k h15
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [cfgLabel]
    rw [image_swap56_ofMask7 _ (hlt ⟨j, by omega⟩), cfgRow_eq_base hj, cfgRow_eq_base h15, hjeq]
  · interval_cases k
    · exact ⟨⟨15, by decide⟩, by simp only [cfgLabel]; rw [image_swap56_ofMask7 _ (hlt ⟨15, by decide⟩)]; change ofMask7 (swap56Mask d0) = ofMask7 d0; rw [swap56Mask_D d0 hd0]⟩
    · exact ⟨⟨16, by decide⟩, by simp only [cfgLabel]; rw [image_swap56_ofMask7 _ (hlt ⟨16, by decide⟩)]; change ofMask7 (swap56Mask d1) = ofMask7 d1; rw [swap56Mask_D d1 hd1]⟩
    · exact ⟨⟨19, by decide⟩, by simp only [cfgLabel]; rw [image_swap56_ofMask7 _ (hlt ⟨19, by decide⟩)]; change ofMask7 (swap56Mask (z0 ||| 64)) = ofMask7 (z0 ||| 32); rw [swap56Mask_Z z0 hz0]⟩
    · exact ⟨⟨20, by decide⟩, by simp only [cfgLabel]; rw [image_swap56_ofMask7 _ (hlt ⟨20, by decide⟩)]; change ofMask7 (swap56Mask (z1 ||| 64)) = ofMask7 (z1 ||| 32); rw [swap56Mask_Z z1 hz1]⟩
    · exact ⟨⟨17, by decide⟩, by simp only [cfgLabel]; rw [image_swap56_ofMask7 _ (hlt ⟨17, by decide⟩)]; change ofMask7 (swap56Mask (y0 ||| 32)) = ofMask7 (y0 ||| 64); rw [swap56Mask_Y y0 hy0]⟩
    · exact ⟨⟨18, by decide⟩, by simp only [cfgLabel]; rw [image_swap56_ofMask7 _ (hlt ⟨18, by decide⟩)]; change ofMask7 (swap56Mask (y1 ||| 32)) = ofMask7 (y1 ||| 64); rw [swap56Mask_Y y1 hy1]⟩

private lemma cfg_swap23_exists (d0 d1 y0 y1 z0 z1 : Nat)
    (hd0 : d0 ∈ DCands) (hd1 : d1 ∈ DCands)
    (hy0 : y0 ∈ P2Cands) (hy1 : y1 ∈ P2Cands)
    (hz0 : z0 ∈ P2Cands) (hz1 : z1 ∈ P2Cands) :
    ∀ i : Fin 21, ∃ j : Fin 21,
      (cfgLabel d0 d1 y0 y1 z0 z1 j).image swap23Perm =
        cfgLabel (min (swap23Mask d0) (swap23Mask d1)) (max (swap23Mask d0) (swap23Mask d1))
          (min (swap23Mask y0) (swap23Mask y1)) (max (swap23Mask y0) (swap23Mask y1))
          (min (swap23Mask z0) (swap23Mask z1)) (max (swap23Mask z0) (swap23Mask z1)) i := by
  have hlt := cfgRow_lt_128 d0 d1 y0 y1 z0 z1 hd0 hd1 hy0 hy1 hz0 hz1
  intro ⟨k, hk⟩
  by_cases h15 : k < 15
  · obtain ⟨j, hj, hjeq⟩ := base_swap23_exists k h15
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [cfgLabel]
    rw [image_swap23_ofMask7 _ (hlt ⟨j, by omega⟩), cfgRow_eq_base hj, cfgRow_eq_base h15, hjeq]
  · interval_cases k
    · rcases le_total (swap23Mask d0) (swap23Mask d1) with h | h
      · exact ⟨⟨15, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨15, by decide⟩)]; change ofMask7 (swap23Mask d0) = ofMask7 (min (swap23Mask d0) (swap23Mask d1)); rw [min_eq_left h]⟩
      · exact ⟨⟨16, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨16, by decide⟩)]; change ofMask7 (swap23Mask d1) = ofMask7 (min (swap23Mask d0) (swap23Mask d1)); rw [min_eq_right h]⟩
    · rcases le_total (swap23Mask d0) (swap23Mask d1) with h | h
      · exact ⟨⟨16, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨16, by decide⟩)]; change ofMask7 (swap23Mask d1) = ofMask7 (max (swap23Mask d0) (swap23Mask d1)); rw [max_eq_right h]⟩
      · exact ⟨⟨15, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨15, by decide⟩)]; change ofMask7 (swap23Mask d0) = ofMask7 (max (swap23Mask d0) (swap23Mask d1)); rw [max_eq_left h]⟩
    · rcases le_total (swap23Mask y0) (swap23Mask y1) with h | h
      · exact ⟨⟨17, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨17, by decide⟩)]; change ofMask7 (swap23Mask (y0 ||| 32)) = ofMask7 (min (swap23Mask y0) (swap23Mask y1) ||| 32); rw [swap23Mask_Y y0 hy0, min_eq_left h]⟩
      · exact ⟨⟨18, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨18, by decide⟩)]; change ofMask7 (swap23Mask (y1 ||| 32)) = ofMask7 (min (swap23Mask y0) (swap23Mask y1) ||| 32); rw [swap23Mask_Y y1 hy1, min_eq_right h]⟩
    · rcases le_total (swap23Mask y0) (swap23Mask y1) with h | h
      · exact ⟨⟨18, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨18, by decide⟩)]; change ofMask7 (swap23Mask (y1 ||| 32)) = ofMask7 (max (swap23Mask y0) (swap23Mask y1) ||| 32); rw [swap23Mask_Y y1 hy1, max_eq_right h]⟩
      · exact ⟨⟨17, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨17, by decide⟩)]; change ofMask7 (swap23Mask (y0 ||| 32)) = ofMask7 (max (swap23Mask y0) (swap23Mask y1) ||| 32); rw [swap23Mask_Y y0 hy0, max_eq_left h]⟩
    · rcases le_total (swap23Mask z0) (swap23Mask z1) with h | h
      · exact ⟨⟨19, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨19, by decide⟩)]; change ofMask7 (swap23Mask (z0 ||| 64)) = ofMask7 (min (swap23Mask z0) (swap23Mask z1) ||| 64); rw [swap23Mask_Z z0 hz0, min_eq_left h]⟩
      · exact ⟨⟨20, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨20, by decide⟩)]; change ofMask7 (swap23Mask (z1 ||| 64)) = ofMask7 (min (swap23Mask z0) (swap23Mask z1) ||| 64); rw [swap23Mask_Z z1 hz1, min_eq_right h]⟩
    · rcases le_total (swap23Mask z0) (swap23Mask z1) with h | h
      · exact ⟨⟨20, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨20, by decide⟩)]; change ofMask7 (swap23Mask (z1 ||| 64)) = ofMask7 (max (swap23Mask z0) (swap23Mask z1) ||| 64); rw [swap23Mask_Z z1 hz1, max_eq_right h]⟩
      · exact ⟨⟨19, by decide⟩, by simp only [cfgLabel]; rw [image_swap23_ofMask7 _ (hlt ⟨19, by decide⟩)]; change ofMask7 (swap23Mask (z0 ||| 64)) = ofMask7 (max (swap23Mask z0) (swap23Mask z1) ||| 64); rw [swap23Mask_Z z0 hz0, max_eq_left h]⟩

/- ### Certificates for all 124 canonical orbits (16 blocks) -/

private def certs0 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((14, 21, 3, 24, 20, 24), C 1896448),
  ((14, 21, 5, 24, 18, 24), C 1896448),
  ((14, 21, 6, 24, 17, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 21, 9, 18, 20, 24), C 1896448),
  ((14, 21, 9, 20, 18, 24), C 1896448),
  ((14, 21, 9, 24, 18, 20), C 1896448),
  ((14, 21, 10, 17, 20, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 21, 10, 20, 17, 24), C 1503232)
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs0 : certs0.all checkEntry = true := by decide

private def certs1 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((14, 21, 10, 24, 17, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 21, 12, 17, 18, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 21, 12, 18, 17, 24), C 1503232),
  ((14, 21, 12, 24, 17, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 22, 5, 24, 17, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 22, 9, 17, 20, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 22, 9, 20, 17, 24), C 1503233),
  ((14, 22, 9, 24, 17, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796))))
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs1 : certs1.all checkEntry = true := by decide

private def certs2 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((14, 22, 12, 17, 17, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 28, 3, 17, 20, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 28, 3, 20, 17, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 28, 5, 17, 18, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 28, 5, 18, 17, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 28, 5, 24, 17, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 28, 6, 17, 17, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (C 32796)))),
  ((14, 28, 12, 17, 17, 18), C 1841408)
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs2 : certs2.all checkEntry = true := by decide

private def certs3 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((21, 22, 3, 24, 12, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67596 3 11 (U 2338 5 8 (U 100386 1 16 (U 35586 9 11 (U 98828 2 15 (U 1859600 4 13 (U 1859712 7 18 (U 1929216 14 16 (U 1945601 12 15 (B 3 7 (U 893449 9 18 (U 1941513 3 20 (B 2 10 (B 3 10 (C 1052034) (U 1560 4 9 (U 33848 4 15 (U 1327152 5 14 (U 549506 1 19 (U 1316912 5 12 (U 1333264 11 14 (U 544796 3 12 (U 135554 7 17 (U 13186 8 13 (U 152834 10 12 (U 151828 4 17 (U 1048752 5 7 (C 20628)))))))))))))) (U 1300 4 8 (U 1327152 5 14 (U 140162 7 17 (U 152836 10 12 (U 549506 1 19 (U 157442 10 13 (U 1074051 9 20 (U 1077635 1 12 (U 544796 3 14 (U 1333264 4 11 (C 1075587)))))))))))))) (U 524440 4 7 (U 549000 3 14 (B 3 6 (C 131394) (U 8392 6 7 (U 1327184 6 20 (B 4 5 (U 1300 2 10 (U 1560 3 10 (U 183555 14 15 (U 1412129 10 16 (U 1419297 11 13 (U 1333264 4 12 (U 1607184 9 20 (U 152834 10 12 (U 77992 7 16 (U 1049762 1 20 (U 131394 6 8 (C 77928)))))))))))) (U 262256 5 6 (C 131396)))))))))))))))))))))))),
  ((21, 22, 5, 24, 10, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67596 3 11 (U 2338 5 8 (U 100386 1 16 (U 35586 9 11 (U 98828 2 15 (U 1855504 4 12 (U 1855616 7 18 (U 1857536 11 14 (U 1914880 11 13 (U 1929216 14 16 (B 2 7 (U 1841156 2 20 (U 858373 8 18 (U 500233 9 18 (B 4 5 (U 1300 2 10 (C 1049762)) (U 1048752 4 7 (U 1327152 5 14 (U 545154 1 19 (U 182019 14 15 (B 4 6 (U 131650 6 9 (U 1560 3 10 (U 4546 6 8 (U 8392 3 7 (U 1300 2 10 (C 1049762)))))) (U 262256 5 6 (U 131650 1 6 (C 131656)))))))))))) (U 524436 4 7 (U 544900 2 14 (U 1327152 4 5 (U 1300 2 10 (U 1560 3 10 (U 1593504 5 19 (U 182019 8 14 (U 1412129 10 16 (U 1415201 12 15 (U 1885201 15 19 (B 2 6 (U 131650 6 9 (U 263266 1 18 (U 163938 5 17 (C 721685)))) (U 4292 6 7 (U 1327184 6 20 (B 1 6 (U 131656 6 9 (U 1049762 7 10 (U 24664 4 13 (C 1077411)))) (U 131650 6 9 (U 1361424 9 18 (U 1602177 9 12 (B 1 18 (U 264276 4 11 (U 24664 3 6 (C 1335320))) (U 263266 6 10 (U 1049762 1 20 (U 24664 4 13 (C 1574932))))))))))))))))))))))))))))))))))))))),
  ((21, 22, 6, 24, 9, 24), C 1852432),
  ((21, 22, 9, 10, 20, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67596 3 11 (U 2338 5 8 (U 394498 1 18 (U 394512 4 8 (U 100386 1 16 (U 35586 9 11 (U 98828 2 15 (U 1470529 6 20 (B 2 6 (U 132162 6 10 (U 394260 2 17 (U 1382661 8 20 (U 1572920 4 19 (U 414016 8 14 (U 1197104 5 10 (U 1597480 5 13 (U 1597576 3 7 (U 559490 7 15 (U 1316996 7 18 (U 1384476 4 13 (C 173827)))))))))))) (U 262228 4 6 (U 132162 6 10 (U 282692 2 14 (U 393540 2 17 (U 1197104 5 10 (U 414016 8 14 (B 3 7 (B 4 7 (U 4292 2 7 (C 147650)) (U 1048752 5 7 (U 4292 6 7 (U 148610 7 17 (U 290888 3 12 (B 3 10 (U 267652 7 18 (U 414736 4 12 (U 335109 10 16 (U 334149 6 11 (U 1050772 2 20 (U 1052034 8 20 (C 1458233))))))) (U 1560 4 9 (U 1050772 2 20 (U 1640496 4 19 (U 532584 5 13 (U 557698 7 15 (C 565832)))))))))))) (U 524456 5 7 (U 4292 6 7 (U 24728 4 13 (U 557704 7 15 (U 148624 7 17 (U 1597576 3 20 (U 290888 3 12 (U 188514 5 13 (C 1238018))))))))))))))))))))))))))))))),
  ((21, 22, 9, 12, 18, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67596 3 11 (U 2338 5 8 (U 394754 1 18 (U 394768 4 9 (U 100386 1 16 (U 35586 9 11 (U 1574960 4 19 (U 98828 2 15 (U 1470529 6 20 (B 3 6 (U 132162 6 10 (U 394264 3 17 (U 1417737 9 20 (U 418368 9 14 (U 1595424 5 12 (U 1595520 7 11 (B 4 7 (B 2 10 (U 33848 4 15 (U 530500 6 19 (U 286800 4 13 (U 8898 6 7 (U 1082536 5 7 (C 557954)))))) (U 1300 4 8 (U 557954 7 15 (U 33848 5 10 (U 590724 7 16 (U 1491984 14 15 (U 1593476 2 20 (U 4292 6 7 (U 20564 4 12 (U 286800 4 13 (C 13122))))))))))) (U 1048752 5 7 (U 590724 7 16 (U 557954 7 15 (B 2 6 (U 1300 4 8 (U 1593476 2 14 (U 1491984 4 15 (U 1500160 10 13 (U 182371 5 17 (U 147650 6 7 (C 148610))))))) (U 4292 6 7 (U 148624 7 17 (C 471617)))))))))))))) (U 262232 4 6 (U 132162 6 10 (U 286792 3 14 (U 393800 3 17 (U 1595520 7 11 (U 8392 6 7 (U 1048752 5 7 (U 148624 7 17 (U 530500 2 6 (U 1300 4 8 (U 530528 5 12 (U 530754 1 12 (U 12428 2 13 (U 20628 2 14 (C 188514))))))))))))))))))))))))))))))),
  ((21, 22, 9, 18, 12, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67596 3 11 (U 2338 5 8 (U 100386 1 16 (U 35586 9 11 (U 98828 2 15 (U 1470529 6 20 (U 1732737 7 17 (U 1994753 18 19 (B 3 7 (U 762377 16 17 (U 1667200 14 16 (B 2 10 (B 3 10 (B 1 6 (U 132176 6 10 (U 264260 6 11 (U 1049762 5 7 (U 4292 6 7 (U 131672 4 9 (U 327756 3 18 (C 268420))))))) (U 132162 6 10 (U 264260 6 11 (U 664136 6 19 (U 1652864 11 13 (B 2 7 (U 1049762 1 20 (U 1638428 2 19 (C 1640608))) (U 4292 6 7 (U 268420 7 18 (U 327756 6 16 (U 1674272 5 19 (C 596357))))))))))) (U 1560 4 9 (U 33848 4 15 (U 672792 3 14 (U 1333376 7 18 (U 665096 10 13 (U 339980 3 12 (U 152834 10 12 (U 342020 11 13 (B 4 7 (U 1329200 5 14 (U 284692 4 12 (C 635521))) (U 1048752 5 7 (U 1050772 2 20 (U 4292 6 7 (U 264260 6 11 (U 132680 6 10 (U 327756 6 16 (U 525954 1 19 (U 549008 4 13 (C 421955))))))))))))))))))) (U 1300 4 8 (B 4 7 (B 3 10 (B 1 6 (U 132176 6 10 (U 264260 6 11 (U 131672 4 9 (U 327756 3 18 (U 525954 1 19 (C 664136)))))) (U 132162 6 10 (B 2 6 (U 264288 6 11 (U 664136 6 19 (U 1638428 3 20 (C 1052034)))) (U 264260 6 11 (U 664136 6 19 (U 1652864 11 13 (B 2 7 (U 1640608 5 19 (U 560514 1 19 (U 626048 10 16 (U 327756 3 18 (C 298371))))) (U 4292 6 7 (U 131672 4 9 (U 525954 1 19 (U 268420 7 18 (U 327756 6 16 (U 526212 8 19 (C 1640496)))))))))))))) (U 1560 4 9 (U 672792 3 14 (U 1333376 7 18 (U 1329200 5 14 (U 284692 4 12 (U 152834 10 12 (U 1329172 2 20 (U 264260 6 11 (U 132680 6 10 (U 327756 6 16 (U 151874 6 8 (C 1071490))))))))))))) (U 1048752 5 7 (U 549008 4 13 (U 268420 7 18 (U 173827 10 13 (B 2 6 (U 132162 6 10 (U 264288 6 11 (U 1050772 4 11 (C 131672)))) (U 4292 6 7 (U 264260 6 11 (U 327756 6 16 (U 132162 6 10 (U 525954 1 19 (U 525968 4 9 (U 1050772 2 20 (U 526212 8 19 (U 1572920 3 20 (C 1052034)))))))))))))))))))) (U 524440 4 7 (U 549000 3 14 (B 3 6 (U 132162 6 10 (U 1560 4 9 (U 264260 2 6 (C 264288)))) (U 8392 6 7 (U 132176 6 10 (B 2 10 (U 264260 6 11 (U 1333376 7 18 (B 3 10 (B 1 20 (U 1638428 2 19 (U 1572920 4 5 (C 1573032))) (U 1049762 5 7 (U 525954 1 19 (U 1052034 8 20 (U 1572920 5 19 (U 1638428 2 20 (U 1197090 5 14 (U 20564 4 12 (U 553092 2 13 (C 26242)))))))))) (U 1560 4 9 (C 525960))))) (U 1300 4 8 (B 3 10 (B 2 6 (U 264288 6 11 (U 268420 7 18 (U 1052036 8 20 (U 1572920 5 19 (C 1638428))))) (U 264260 6 11 (U 1333376 7 18 (B 3 20 (C 1052034) (U 1572920 5 19 (U 1638428 2 20 (U 1052034 8 20 (U 689923 1 19 (U 1679881 9 20 (U 422209 8 13 (U 532568 6 19 (U 151874 1 12 (C 1650712))))))))))))) (U 1560 4 9 (C 525960))))))))))))))))))))))))),
  ((21, 22, 9, 20, 10, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67596 3 11 (U 2338 5 8 (U 100386 1 16 (U 35586 9 11 (U 98828 2 15 (U 1470529 6 20 (U 1732737 7 17 (U 1994753 18 19 (B 3 6 (U 132162 6 10 (U 1560 4 9 (U 1574932 2 20 (U 1574960 5 19 (U 1417257 5 13 (U 602885 9 12 (U 544788 2 14 (U 544912 4 7 (U 1071152 11 14 (U 1327160 4 18 (U 1335432 3 7 (C 451080)))))))))))) (U 262248 5 6 (U 295496 6 15 (B 2 7 (U 659780 6 19 (U 1575072 7 11 (U 8392 6 7 (U 303752 7 18 (U 327756 6 16 (U 132162 6 10 (C 1672352))))))) (U 524436 4 7 (U 4292 6 7 (U 132176 6 10 (U 1049762 1 20 (U 1574932 4 11 (C 1575044)))))))))))))))))))))))),
  ((21, 22, 9, 24, 10, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67596 3 11 (U 2338 5 8 (U 100386 1 16 (U 35586 9 11 (U 98828 2 15 (U 1863808 7 18 (U 1914880 11 13 (U 1929216 14 16 (U 946241 6 19 (U 1994753 17 20 (B 2 7 (U 1048744 3 7 (U 1081506 1 20 (C 1906692))) (U 524436 4 7 (U 544900 2 14 (B 3 7 (U 596357 7 16 (U 1417257 5 13 (U 1417737 9 18 (U 13188 9 12 (U 1906720 5 19 (U 1415201 12 15 (B 4 5 (C 598805) (U 262256 4 6 (U 4292 2 6 (U 132162 6 10 (U 1300 4 8 (U 4546 1 12 (U 525700 7 10 (U 1560 4 9 (U 8898 1 13 (C 946193)))))))))))))))) (U 1048744 5 7 (U 1081992 7 15 (U 967697 15 19 (U 454721 12 15 (B 4 6 (U 4292 2 6 (U 8392 3 6 (U 132162 6 10 (U 1300 4 8 (U 1560 4 9 (U 4546 1 12 (U 8898 1 13 (C 12428)))))))) (U 262256 5 6 (C 4292)))))))))))))))))))))))))))
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs3 : certs3.all checkEntry = true := by decide

private def certs4 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((21, 22, 9, 24, 12, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67596 3 11 (U 2338 5 8 (U 100386 1 16 (U 35586 9 11 (U 98828 2 15 (U 1863808 7 18 (U 1929216 14 16 (U 946241 6 19 (U 1994753 17 20 (U 1945601 12 15 (B 3 7 (U 1050756 2 7 (C 1050784)) (U 524440 4 7 (U 549000 3 14 (B 3 6 (U 132162 6 10 (U 1560 4 9 (U 525960 7 10 (U 147650 7 17 (U 151874 1 12 (U 284752 4 6 (U 8898 1 13 (C 946193)))))))) (U 8392 6 7 (U 132176 6 10 (U 148610 7 17 (B 4 5 (U 1300 2 10 (U 1560 3 10 (U 1050784 7 11 (U 264276 2 18 (U 394274 5 17 (U 131412 6 8 (U 525954 1 19 (U 1054788 6 20 (U 396546 8 18 (U 427522 9 18 (U 284752 4 12 (C 415810)))))))))))) (U 262256 5 6 (U 1050784 7 11 (U 264276 2 18 (U 394274 5 17 (U 131412 4 8 (U 525954 1 19 (U 525960 3 10 (U 1054788 6 20 (U 395586 8 18 (U 427522 9 18 (U 151874 1 12 (C 284752)))))))))))))))))))))))))))))))))))),
  ((21, 22, 10, 12, 17, 24), C 421952),
  ((21, 22, 10, 17, 12, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67596 3 11 (U 2338 5 8 (U 100386 1 16 (U 35586 9 11 (U 98828 2 15 (U 684096 6 19 (U 684160 7 17 (U 1798144 14 16 (U 465157 2 18 (U 1470529 6 20 (U 1513729 8 20 (U 1679881 9 20 (U 1521665 11 13 (U 1994753 18 19 (U 1638428 2 20 (U 131156 4 6 (U 262242 5 6 (C 1572920)))))))))))))))))))))))),
  ((21, 22, 10, 24, 12, 17), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67596 3 11 (U 2338 5 8 (U 100386 1 16 (U 35586 9 11 (U 98828 2 15 (U 1607170 1 19 (U 684096 6 19 (U 684160 7 17 (U 1011712 14 16 (U 1679881 3 20 (U 1863809 7 18 (U 1942017 9 18 (U 1994753 17 20 (U 1945601 12 15 (B 2 6 (B 4 5 (U 1300 2 10 (U 1560 3 10 (U 263266 1 18 (C 458780)))) (U 262256 4 6 (B 3 7 (C 1051010) (U 524440 4 7 (U 1048738 5 7 (U 8392 3 6 (C 395360))))))) (U 131156 4 6 (U 151620 2 14 (U 1893376 10 13 (B 3 7 (C 1051010) (U 524440 4 7 (U 1048738 5 7 (C 4292)))))))))))))))))))))))))))),
  ((21, 25, 6, 10, 20, 24), C 99842),
  ((21, 25, 6, 12, 18, 24), C 99842),
  ((21, 25, 6, 18, 12, 24), C 99842),
  ((21, 25, 6, 20, 10, 24), C 99842)
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs4 : certs4.all checkEntry = true := by decide

private def certs5 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((21, 25, 6, 24, 6, 24), C 99842),
  ((21, 25, 6, 24, 10, 20), C 99842),
  ((21, 25, 6, 24, 12, 18), C 99842),
  ((21, 25, 12, 18, 12, 18), C 99842),
  ((21, 26, 3, 12, 20, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 1859712 7 18 (U 1929216 13 16 (B 3 6 (C 131394) (U 262232 4 6 (U 131394 6 8 (U 1300 2 10 (U 133218 5 17 (U 286792 3 14 (B 3 7 (U 148866 7 17 (U 1049762 1 20 (U 1876488 9 20 (U 958985 17 19 (B 4 5 (U 393756 2 18 (U 395010 8 18 (U 1843240 5 13 (U 144132 9 12 (U 1843224 4 19 (U 557218 7 15 (U 1835112 6 20 (U 131660 2 6 (C 263746))))))))) (U 1048752 4 7 (U 1572920 4 19 (U 17602 6 10 (U 4292 2 7 (C 393756)))))))))) (U 524456 5 7 (C 135556))))))))))))))))))))),
  ((21, 26, 3, 20, 12, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 1859712 7 18 (U 1929216 13 16 (B 3 6 (C 131394) (U 262248 5 6 (C 131396))))))))))))))),
  ((21, 26, 3, 24, 12, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 1859712 7 18 (U 1929216 13 16 (B 3 7 (U 1859592 3 14 (U 148866 7 17 (U 1876488 9 18 (U 525954 1 19 (U 525968 4 7 (U 1000465 17 19 (B 2 10 (B 1 6 (U 131396 6 8 (U 262256 4 5 (U 131660 6 9 (U 329824 6 16 (C 100098))))) (U 131394 6 8 (B 4 5 (U 460048 8 18 (B 1 18 (B 6 7 (B 5 13 (U 532568 6 19 (U 144132 9 12 (U 1843224 4 20 (U 1081506 7 15 (C 434265))))) (U 1056872 6 20 (U 1843240 5 19 (U 133218 6 11 (U 131660 2 6 (U 459856 6 16 (C 1120645))))))) (U 17602 6 10 (U 4292 2 7 (U 131660 6 9 (U 6368 5 12 (U 133218 5 17 (U 329796 6 16 (C 201493)))))))) (U 263266 6 10 (U 131660 6 9 (U 133218 5 17 (U 329824 6 16 (U 1843240 5 13 (U 12364 3 12 (C 21890))))))))) (U 262256 4 6 (U 17602 6 10 (U 4292 2 7 (U 6368 5 12 (U 131660 6 9 (U 133218 5 17 (U 1572920 4 20 (U 1056872 5 13 (C 144132)))))))))))) (U 1300 4 8 (U 68868 10 11 (U 459796 2 18 (U 526212 8 19 (U 1572920 4 20 (U 1081986 7 15 (U 1843240 5 13 (U 553092 2 14 (U 13188 9 12 (C 1921056))))))))))))))))) (U 524440 4 7 (U 1048744 5 7 (U 1081992 7 15 (U 135556 7 17 (U 549000 3 14 (U 1606168 4 20 (U 459824 5 10 (U 1300 4 8 (U 525954 1 19 (U 68868 10 11 (U 1050764 2 20 (U 526212 8 19 (U 459796 2 18 (U 460834 1 16 (U 1640488 11 19 (U 1476643 17 20 (U 884793 3 18 (U 427778 9 18 (U 480512 10 12 (U 12428 2 13 (U 1062952 11 13 (U 26242 9 14 (C 350240)))))))))))))))))))))))))))))))))))),
  ((21, 26, 5, 10, 20, 24), C 696840)
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs5 : certs5.all checkEntry = true := by decide

private def certs6 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((21, 26, 5, 12, 18, 24), C 1640480),
  ((21, 26, 5, 18, 12, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 1382404 2 20 (U 1382432 5 12 (U 1398784 11 14 (U 680456 3 14 (U 673282 1 19 (U 673296 4 17 (U 428290 1 18 (U 428072 5 17 (U 428044 2 15 (U 681472 10 13 (U 1392688 5 14 (U 348180 4 12 (U 153346 10 12 (U 143884 2 13 (U 1300 4 8 (U 68868 10 11 (U 144130 8 13 (U 549008 4 7 (U 139906 7 9 (U 1049762 7 10 (U 1116320 7 16 (C 607765)))))))))))))))))))))))))))))))),
  ((21, 26, 5, 20, 10, 24), C 426504),
  ((21, 26, 5, 24, 6, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 1396752 4 12 (U 1382432 5 12 (U 1327152 5 14 (U 660226 1 19 (U 660228 2 17 (U 668168 3 12 (U 668416 8 13 (U 1398784 11 14 (U 153346 1 14 (U 677632 10 19 (U 169731 12 15 (U 611077 9 16 (U 713225 14 15 (U 1410097 5 10 (U 1300 4 8 (U 68868 10 11 (U 548892 2 13 (U 156184 4 17 (U 698408 11 13 (U 1613881 3 20 (U 1135876 2 20 (C 1471489)))))))))))))))))))))))))))))))),
  ((21, 26, 5, 24, 10, 20), C 1221128),
  ((21, 26, 5, 24, 12, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 1382404 2 18 (U 427522 9 18 (U 1382432 5 12 (U 1398784 11 14 (U 680456 3 14 (U 673282 1 19 (U 673296 4 17 (U 681472 10 13 (U 1863808 7 18 (U 1050756 7 11 (U 524440 3 7 (C 525968)))))))))))))))))))))),
  ((21, 26, 6, 9, 20, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (B 2 6 (U 263234 6 10 (U 1300 4 8 (U 143432 3 12 (U 68868 10 11 (U 133224 5 17 (U 1397776 4 12 (B 3 7 (U 267650 7 18 (U 958985 18 19 (B 4 7 (B 3 20 (U 1381634 1 16 (U 1398016 8 14 (U 1345283 9 20 (U 1348867 12 15 (U 1426449 14 15 (B 5 7 (U 143492 2 13 (U 532584 6 19 (C 661636))) (U 1049762 5 10 (U 1116320 7 16 (U 1597600 5 13 (C 435969)))))))))) (U 1572920 4 19 (U 1640488 3 16 (C 596355)))) (U 1048752 5 7 (U 143492 2 13 (U 532584 6 19 (U 143552 6 7 (U 136068 9 12 (U 661636 7 11 (U 1732736 17 20 (U 276579 11 13 (C 1602689)))))))))))) (U 524456 5 7 (U 8392 6 7 (U 557704 7 15 (U 139404 2 13 (U 532584 6 19 (U 526476 7 11 (U 279696 7 18 (U 136068 9 12 (U 1732736 17 20 (U 276579 11 13 (C 1602689)))))))))))))))))) (U 131148 3 6 (C 263234))))))))))))),
  ((21, 26, 6, 12, 17, 24), C 421952)
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs6 : certs6.all checkEntry = true := by decide

private def certs7 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((21, 26, 6, 17, 12, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 684096 6 19 (U 684160 7 17 (U 426754 1 17 (U 465157 2 18 (U 497921 12 15 (B 2 6 (C 262242) (U 131148 3 6 (U 262242 5 6 (C 131908))))))))))))))))))),
  ((21, 26, 6, 20, 9, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (B 2 6 (U 262248 3 6 (B 2 10 (B 1 7 (U 525456 7 10 (B 4 5 (U 1639696 8 20 (B 4 6 (U 395360 5 17 (U 407616 11 13 (U 24728 3 14 (U 541762 6 19 (U 524692 7 8 (U 524952 7 9 (U 1116320 7 16 (C 100098)))))))) (U 16592 6 7 (U 541776 6 19 (U 524692 7 8 (U 524952 7 9 (U 131906 1 17 (U 1116320 7 16 (C 100098))))))))) (U 1048752 5 7 (U 524952 3 19 (U 1573936 5 19 (U 524692 4 8 (U 541762 1 14 (U 20628 4 12 (U 24728 4 13 (U 541776 4 6 (C 407616))))))))))) (U 525442 7 10 (B 1 17 (B 1 18 (U 395276 3 11 (U 395360 5 17 (U 68642 1 16 (C 458780)))) (U 295010 6 15 (U 426508 2 18 (U 235781 12 15 (U 1412129 10 11 (U 395304 5 17 (B 1 20 (U 1116292 7 16 (U 1470528 6 20 (U 1529856 11 14 (U 1536000 13 16 (U 1280013 3 16 (U 100098 9 16 (U 1251589 8 20 (U 1483273 9 20 (U 1484809 11 13 (C 550416)))))))))) (U 1573922 5 19 (U 1607170 9 20 (U 1410083 1 16 (U 754437 9 16 (U 727301 11 19 (U 1411113 3 20 (U 1639696 4 8 (U 1470528 17 20 (B 4 7 (B 1 12 (U 12428 2 13 (C 1320034)) (U 4546 6 7 (U 1065072 5 14 (C 545156)))) (U 1048752 5 7 (U 524952 3 19 (U 135308 3 12 (C 529730)))))))))))))))))))) (U 131906 6 9 (U 395360 5 17 (U 407616 11 13 (U 166210 6 15 (U 426508 2 18 (U 395586 8 18 (U 235781 12 15 (U 1412129 10 11 (U 550416 9 14 (U 1136672 5 12 (U 1136768 7 16 (U 481344 6 16 (U 143552 7 17 (U 1065184 6 20 (C 1411113)))))))))))))))))) (U 1300 4 8 (U 68868 10 11 (U 395276 2 18 (U 295010 6 15 (U 395304 5 17 (U 100100 9 16 (U 235781 12 15 (B 4 7 (U 525442 7 10 (B 1 12 (U 143372 2 13 (U 143496 7 17 (U 270504 7 18 (U 1116320 7 16 (U 407560 11 13 (U 159768 3 14 (U 541762 6 19 (U 159824 4 6 (C 434713))))))))) (U 4546 6 7 (U 541776 6 19 (U 1639444 2 20 (U 1065072 5 14 (C 545156))))))) (U 1048752 5 7 (U 525456 7 10 (U 524952 3 19 (U 1573936 5 19 (U 135308 3 12 (C 529730)))))))))))))))) (U 131148 3 6 (U 131908 6 9 (U 395332 2 18 (U 295010 6 15 (U 395360 5 17 (U 143428 2 13 (U 407616 11 13 (U 203077 6 16 (U 100098 1 16 (U 500233 13 16 (B 2 7 (U 525442 7 10 (C 270504)) (U 4292 6 7 (U 303752 7 18 (B 2 10 (U 550416 9 14 (U 1335392 6 20 (U 1335336 3 14 (C 287842)))) (U 1300 4 8 (U 68868 10 11 (U 550416 9 14 (U 1335344 4 18 (U 1048752 5 7 (U 525456 7 10 (C 1136768)))))))))))))))))))))))))))))))),
  ((21, 26, 6, 24, 9, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 1470528 6 20 (U 1529856 11 14 (U 1536000 13 16 (U 1542177 5 17 (U 1863809 7 18 (U 1546241 12 15 (U 1994753 17 19 (U 1935393 11 19 (B 2 6 (U 1513476 2 18 (U 1251589 8 20 (B 4 5 (U 1300 2 10 (C 263266)) (U 262256 4 6 (U 329824 6 16 (U 1916977 5 14 (U 1933361 4 15 (C 1921041)))))))) (U 131148 3 6 (U 131908 6 9 (U 329824 6 16 (U 143428 2 13 (U 100098 1 16 (U 869905 9 18 (U 1602177 9 12 (U 1863713 5 14 (U 608017 4 8 (U 262256 4 6 (U 1904689 4 12 (C 1933361))))))))))))))))))))))))))))))),
  ((21, 26, 6, 24, 12, 17), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 1607170 1 19 (U 684096 6 19 (U 684160 7 17 (U 1011712 13 16 (U 1917969 4 20 (U 1863809 7 18 (U 1922049 10 12 (U 143372 2 13 (U 143432 3 6 (U 684040 3 14 (U 1950721 14 15 (U 1994753 17 20 (U 659484 4 12 (U 1000465 10 17 (B 3 7 (C 4546) (U 524440 4 7 (U 1048738 5 7 (C 1051010)))))))))))))))))))))))))))),
  ((21, 26, 9, 12, 18, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (C 394768)))))))))),
  ((21, 26, 9, 18, 12, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 673296 9 14 (U 350212 2 14 (U 350240 5 12 (U 1427489 14 15 (U 366853 12 15 (B 3 7 (U 148610 7 17 (U 664088 4 13 (U 1745416 17 20 (U 1406976 13 16 (B 2 10 (B 1 6 (U 132176 6 10 (U 264260 6 11 (C 131672))) (U 132162 6 10 (U 264260 6 11 (C 131672)))) (U 1300 4 8 (U 68868 10 11 (U 100100 9 16 (U 173827 10 13 (B 1 6 (U 132176 6 10 (C 264260)) (U 132162 6 10 (U 264260 2 6 (C 264288))))))))))))) (U 524440 4 7 (U 1048744 5 7 (U 1081992 7 15 (U 549000 3 14 (U 268420 7 18 (U 1606168 4 20 (U 481536 11 17 (U 1585801 3 12 (C 152834))))))))))))))))))))))))),
  ((21, 26, 9, 20, 10, 20), C 1352200),
  ((21, 26, 9, 20, 12, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 673296 9 14 (U 1136644 2 14 (U 1136672 5 12 (U 958984 3 17 (U 1863808 7 18 (U 1923072 11 19 (U 1929216 13 16 (U 1427489 14 15 (U 1153285 12 15 (U 946241 6 19 (U 1994753 17 20 (U 1876489 9 20 (B 3 6 (C 132162) (U 262248 5 6 (U 295496 6 15 (U 1054788 6 20 (U 1876009 5 13 (C 13124))))))))))))))))))))))))))))
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs7 : certs7.all checkEntry = true := by decide

private def certs8 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((21, 26, 10, 12, 17, 20), C 421952),
  ((21, 26, 10, 17, 12, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 684096 6 19 (U 684160 7 17 (U 1352200 3 18 (U 461060 2 18 (U 462080 10 11 (B 2 6 (C 262242) (U 131156 4 6 (U 262242 5 6 (C 264514))))))))))))))))))),
  ((21, 26, 10, 20, 12, 17), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 1607170 1 19 (U 684096 6 19 (U 684160 7 17 (U 1352200 3 20 (U 1011712 13 16 (U 1863809 7 18 (U 1994753 17 20 (B 2 6 (U 262248 3 6 (U 132418 1 17 (U 1048738 5 7 (U 1051010 7 11 (U 524440 3 7 (C 525968)))))) (U 131156 4 6 (U 198724 6 16 (U 151620 2 14 (B 3 6 (U 132418 1 17 (U 1048738 5 7 (U 4292 6 7 (C 524440)))) (U 262248 5 6 (U 295496 6 15 (U 1607184 4 20 (U 1055042 1 12 (C 659484))))))))))))))))))))))))))),
  ((21, 26, 12, 17, 12, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 67604 4 11 (U 2338 5 8 (U 35586 9 11 (U 1560 3 10 (U 663576 4 13 (U 671768 3 14 (U 680000 6 19 (U 680064 7 17 (U 427522 1 17 (U 1317124 2 18 (U 673296 9 14 (C 1399040)))))))))))))))))),
  ((21, 28, 3, 10, 20, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 394498 1 18 (U 394500 2 10 (U 1663104 7 16 (U 1672224 10 19 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 1638440 3 20 (U 98840 4 15 (B 2 6 (U 131394 6 8 (U 414784 10 12 (U 290888 3 14 (U 413956 2 14 (U 1066082 6 20 (U 1663008 5 13 (U 274460 4 12 (U 1662992 4 19 (U 1448196 17 20 (U 143884 9 12 (U 1593507 5 7 (U 12428 3 7 (U 17602 6 7 (U 557698 7 15 (U 135554 7 17 (U 181347 14 15 (C 238093))))))))))))))))) (U 262228 4 6 (U 131394 6 8 (U 282692 2 14 (U 393492 4 17 (U 1663008 5 13 (U 12364 3 12 (U 1662992 4 19 (U 565832 6 9 (U 152642 6 10 (U 152834 8 14 (U 606312 6 16 (U 4292 2 7 (C 1049762)))))))))))))))))))))))))))))),
  ((21, 28, 3, 12, 18, 24), C 661764),
  ((21, 28, 3, 18, 12, 24), C 395524),
  ((21, 28, 3, 20, 10, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (B 3 6 (C 131394) (U 262248 5 6 (U 131396 6 8 (U 2338 1 11 (C 67612))))))))))))))))
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs8 : certs8.all checkEntry = true := by decide

private def certs9 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((21, 28, 3, 24, 6, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 1400848 4 13 (U 660228 9 12 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (U 1400864 5 14 (U 1419297 11 13 (U 67612 3 11 (U 2338 5 8 (U 1300 2 10 (C 1412129))))))))))))))))))),
  ((21, 28, 3, 24, 10, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 1863808 7 18 (U 1929216 12 16 (U 946241 6 19 (U 1994753 17 20 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (B 2 7 (U 1048744 3 7 (U 525698 1 19 (U 131394 6 8 (U 135554 7 17 (U 1384488 5 13 (C 860188)))))) (U 524436 4 7 (U 1048744 3 7 (U 525698 1 19 (U 131394 6 8 (U 525700 2 10 (U 1081506 1 20 (C 1638428))))))))))))))))))))))),
  ((21, 28, 3, 24, 12, 18), C 1186052),
  ((21, 28, 5, 10, 18, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 1841156 2 20 (U 1855616 7 18 (U 1857536 11 14 (U 1929216 12 16 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (B 2 6 (U 131650 6 9 (U 1855552 6 19 (U 1470529 17 20 (B 2 10 (B 1 11 (C 67612) (U 2338 5 8 (U 35586 9 11 (B 2 7 (C 1049762) (U 526468 7 11 (B 3 11 (U 139912 7 17 (U 1674272 10 19 (U 254472 14 15 (U 1084515 6 15 (U 263504 6 8 (U 8392 6 7 (C 557708))))))) (U 67612 4 11 (B 4 6 (U 163938 5 17 (U 394004 9 18 (U 1593488 4 12 (C 1316960)))) (U 16592 6 7 (U 263504 6 8 (U 282704 4 12 (U 1316960 5 18 (U 395010 1 18 (U 1049762 7 10 (U 139912 7 17 (U 393756 4 17 (U 163938 6 15 (C 557956)))))))))))))))))) (U 1300 4 8 (U 2338 1 11 (C 67612))))))) (U 262228 4 6 (U 131650 6 9 (U 163938 5 17 (U 282692 2 14 (U 1524753 17 20 (B 2 7 (U 526496 7 11 (U 1593504 5 12 (U 1855504 4 19 (U 530500 6 11 (U 67612 3 11 (C 8392)))))) (U 4292 6 7 (U 526468 7 11 (U 530500 6 19 (U 1593488 4 12 (U 1593504 5 7 (C 1841184)))))))))))))))))))))))))))),
  ((21, 28, 5, 18, 10, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 1841156 2 20 (U 1855616 7 18 (U 1857536 11 14 (U 1929216 12 16 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (B 2 7 (B 2 10 (C 1049762) (U 1300 4 8 (U 2338 1 11 (C 67612)))) (U 524436 4 7 (U 544900 2 14 (U 1855504 4 12 (U 1593504 5 19 (U 1925136 4 13 (C 1077411)))))))))))))))))))))),
  ((21, 28, 5, 24, 10, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 493056 9 18 (U 1841156 2 18 (U 1855616 7 18 (U 524436 4 7 (U 1050756 7 11 (U 67612 3 11 (U 2338 5 8 (U 65592 4 5 (U 1300 2 10 (U 1574932 4 20 (U 139912 7 17 (U 544900 2 14 (U 35586 9 11 (U 98840 4 15 (U 427042 5 17 (U 1857536 11 14 (U 156184 4 13 (U 90280 7 16 (U 352296 3 18 (C 429314)))))))))))))))))))))))))))),
  ((21, 28, 6, 9, 18, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 500233 3 18 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (B 2 6 (U 263234 6 10 (U 1300 4 8 (U 2338 1 11 (C 67612)))) (U 131148 3 6 (C 263234))))))))))))))),
  ((21, 28, 6, 10, 17, 24), C 421952)
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs9 : certs9.all checkEntry = true := by decide

private def certs10 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((21, 28, 6, 17, 10, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 684096 6 19 (U 684160 7 17 (U 426754 1 17 (U 428800 9 11 (U 500233 3 18 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (B 2 6 (C 262242) (U 131148 3 6 (U 262242 5 6 (C 131908)))))))))))))))))))),
  ((21, 28, 6, 18, 9, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 428292 2 15 (U 1672208 4 15 (U 1672704 9 20 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (B 2 6 (U 264288 6 11 (B 2 10 (U 1672224 5 19 (B 1 11 (C 67612) (U 2338 5 8 (U 35586 9 11 (B 1 7 (U 525456 7 10 (U 1114264 3 20 (U 524692 7 8 (U 1138832 4 13 (U 1138848 5 14 (U 20628 4 12 (U 405600 5 17 (C 672532)))))))) (U 525442 7 10 (B 3 6 (U 67612 4 11 (U 131906 1 17 (U 395276 3 18 (U 541776 6 19 (U 132944 10 17 (U 135308 3 12 (U 139404 2 13 (C 304227)))))))) (U 8392 6 7 (U 143432 3 12 (U 268420 7 18 (U 238153 6 16 (U 1412129 10 11 (U 67612 4 11 (U 395276 3 18 (U 541776 6 19 (U 428290 1 17 (U 1667201 12 16 (B 3 20 (U 1575298 7 8 (U 132944 10 17 (U 139404 2 13 (C 304227)))) (U 1114264 4 7 (C 1114280)))))))))))))))))))) (U 1300 4 8 (U 2338 1 11 (C 67612))))) (U 131148 3 6 (U 264260 6 11 (U 67612 4 11 (U 2338 5 8 (U 1300 2 10 (U 131908 6 9 (C 35586))))))))))))))))))))),
  ((21, 28, 6, 24, 9, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 1470528 6 20 (U 1536000 12 16 (U 1542177 5 17 (U 1863809 7 18 (U 1550337 11 13 (U 1994753 17 19 (U 1935393 11 19 (U 1941537 5 13 (U 143372 3 12 (U 143428 2 6 (U 238093 2 15 (U 1564673 14 15 (U 1470468 2 18 (U 1050756 7 11 (U 143492 7 17 (U 1601669 2 19 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (C 205341))))))))))))))))))))))))))),
  ((21, 28, 6, 24, 10, 17), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 684096 6 19 (U 684160 7 17 (U 1011712 12 16 (U 1917969 4 20 (U 1863809 7 18 (U 1926145 10 13 (U 1994753 17 20 (U 1007632 4 13 (U 1000465 10 17 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (U 1419297 11 13 (U 67612 3 11 (U 2338 5 8 (U 1300 2 10 (C 1412129))))))))))))))))))))))))),
  ((21, 28, 9, 10, 18, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 394498 1 18 (U 394512 4 8 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 2338 1 11 (C 67612)))))))))))))),
  ((21, 28, 9, 18, 10, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 1863808 7 18 (U 1929216 12 16 (U 946241 6 19 (U 1994753 17 20 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (B 2 7 (U 1048744 3 7 (U 525698 1 19 (U 132162 6 10 (U 1925128 3 14 (U 148610 7 17 (U 151874 6 8 (U 21890 10 12 (U 1323080 6 20 (U 676100 2 14 (U 673040 4 8 (U 2338 1 11 (C 67612)))))))))))) (U 524436 4 7 (U 1048744 3 7 (U 525698 1 19 (U 132162 6 10 (U 525700 2 10 (U 4292 6 7 (U 264260 6 11 (U 1081506 1 20 (C 1638428))))))))))))))))))))))))),
  ((21, 28, 9, 18, 12, 18), C 1316868),
  ((21, 28, 9, 20, 10, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 492040 3 17 (U 493056 10 18 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (B 3 6 (C 132162) (U 262248 5 6 (U 132176 6 10 (U 295496 6 15 (B 2 7 (U 1050784 7 11 (B 3 7 (U 67612 4 11 (C 148624)) (U 8392 6 7 (U 1054788 6 20 (B 2 10 (U 264268 3 11 (U 2338 5 8 (U 131412 2 17 (U 148610 1 14 (U 24664 4 13 (U 270504 7 18 (U 148624 4 7 (U 327768 6 16 (U 1574932 4 20 (U 20564 4 12 (C 1093794))))))))))) (U 1300 4 8 (U 2338 1 11 (C 67612)))))))) (U 524436 4 7 (U 4292 6 7 (U 1050756 7 11 (U 67612 3 11 (U 2338 5 8 (U 1300 2 10 (U 131412 2 17 (U 1574932 4 20 (U 544900 2 14 (U 148610 7 17 (U 1054788 6 20 (U 35586 9 11 (U 303752 7 18 (U 327768 6 16 (U 1576194 1 19 (U 1638540 3 20 (C 1215523)))))))))))))))))))))))))))))))))))
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs10 : certs10.all checkEntry = true := by decide

private def certs11 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((21, 28, 10, 12, 17, 18), C 421952),
  ((21, 28, 10, 17, 10, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 659476 4 12 (U 671764 2 14 (U 675904 6 19 (U 675968 7 17 (U 1352200 3 18 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (U 1415201 12 16 (B 2 6 (C 262242) (U 131156 4 6 (C 262242)))))))))))))))))))),
  ((21, 28, 10, 17, 12, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 33314 5 9 (U 780 3 8 (U 99842 1 16 (U 99848 3 10 (U 684096 6 19 (U 684160 7 17 (U 1317124 2 18 (U 1798144 12 16 (U 1470529 6 20 (U 1994753 18 19 (B 3 5 (U 2338 1 11 (C 67612)) (U 65592 4 5 (U 98840 4 15 (B 2 6 (C 262242) (U 131156 4 6 (C 262242)))))))))))))))))))),
  ((21, 28, 10, 18, 12, 17), C 1672704),
  ((22, 26, 5, 9, 20, 24), C 394754),
  ((22, 26, 5, 12, 17, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 67604 4 11 (U 394754 1 18 (U 394760 3 10 (U 68866 1 16 (U 98332 4 15 (U 35586 9 11 (U 68868 2 10 (C 1641504)))))))))))))),
  ((22, 26, 5, 17, 12, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 67604 4 11 (U 426754 1 15 (U 98332 3 16 (U 68866 10 11 (U 1560 4 9 (U 35588 2 9 (U 393762 5 17 (U 396034 11 17 (U 672792 3 14 (U 665096 10 13 (U 366853 2 18 (U 1415201 5 12 (U 1415425 8 20 (U 1374209 14 15 (U 1406977 13 16 (B 1 6 (U 131656 6 9 (U 132184 6 10 (U 47172 2 13 (U 1300 4 8 (U 1671216 5 19 (U 1671188 2 20 (C 1321507))))))) (U 262242 5 6 (U 131650 6 9 (U 264514 6 11 (C 132184)))))))))))))))))))))))))),
  ((22, 26, 5, 20, 9, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 67604 4 11 (U 1415200 5 12 (B 2 9 (B 2 10 (B 3 10 (U 68642 1 16 (U 98332 4 15 (U 35362 9 11 (B 1 6 (U 131656 6 9 (B 3 5 (U 12364 2 13 (C 665090)) (U 262248 5 6 (U 393768 5 17 (U 131404 3 8 (U 104773 6 15 (B 2 7 (C 525442) (U 4292 6 7 (U 525442 7 10 (U 139912 7 17 (U 541776 6 19 (U 1573026 1 20 (C 1120324))))))))))))) (U 131650 6 9 (B 2 7 (C 525442) (U 4292 6 7 (B 1 7 (U 525456 7 10 (U 524952 3 19 (U 1114260 2 20 (U 1573922 5 19 (U 393768 5 17 (U 139912 7 17 (U 1048752 4 5 (C 1134736)))))))) (U 525442 7 10 (U 139912 7 17 (B 2 13 (C 665090) (U 12428 3 12 (U 393768 5 17 (U 661250 9 12 (U 1659920 4 12 (U 1048752 4 7 (U 1573936 5 19 (U 1116320 7 16 (U 541776 6 19 (U 262248 3 6 (U 297056 6 15 (C 758021)))))))))))))))))))))) (U 1560 4 9 (U 35362 1 15 (U 98332 3 16 (U 68642 10 11 (B 1 6 (U 131656 6 9 (U 294988 2 18 (U 393762 5 17 (U 307272 3 12 (U 262248 5 6 (U 131404 3 8 (U 454721 14 15 (U 673282 9 14 (U 20564 4 12 (U 1573936 5 19 (U 541776 6 10 (U 545092 8 14 (U 24664 4 13 (C 309312)))))))))))))) (U 131650 6 9 (B 2 7 (C 525442) (U 4292 6 7 (B 1 7 (U 525456 7 10 (U 139912 7 17 (U 541776 6 19 (B 4 5 (U 20564 2 14 (C 673282)) (U 1048752 5 7 (U 393314 1 18 (C 301188))))))) (U 525442 7 10 (U 541776 6 19 (B 2 14 (C 673282) (U 20564 4 12 (U 1573936 5 19 (U 661250 10 12 (U 438792 3 12 (U 262248 3 6 (U 393768 5 17 (U 297056 6 15 (U 139912 7 17 (U 1048752 4 7 (U 1116320 7 16 (C 758021)))))))))))))))))))))))) (U 1300 4 8 (U 68868 10 11 (U 1560 4 9 (U 35362 1 15 (U 98332 3 16 (B 4 7 (U 525442 7 10 (B 1 6 (U 131656 6 9 (U 294988 2 18 (U 393762 5 17 (U 307272 3 12 (U 262248 5 6 (U 131404 3 8 (U 454721 14 15 (U 545154 8 14 (U 24664 4 13 (U 139906 7 17 (U 132184 6 10 (C 309312)))))))))))) (U 131650 6 9 (B 2 7 (U 1116320 7 16 (U 139912 7 17 (U 722691 9 16 (U 235781 11 17 (U 1786897 17 20 (U 487489 13 16 (B 3 6 (B 2 14 (C 673282) (U 20564 4 12 (U 88132 11 14 (U 672792 3 19 (C 531331))))) (U 8392 6 7 (C 132184))))))))) (U 4292 6 7 (U 541776 6 19 (B 2 14 (C 673282) (U 20564 4 12 (U 136066 7 17 (U 132184 3 6 (U 88132 11 14 (C 672792)))))))))))) (U 1048752 5 7 (U 525456 7 10 (U 1573936 5 19 (U 1639444 2 20 (U 1639682 8 20 (U 1411617 9 16 (B 2 6 (C 131650) (U 4292 6 7 (B 3 5 (U 12428 2 13 (U 426760 8 18 (U 665090 10 13 (C 1354273)))) (U 262248 3 6 (U 131650 6 9 (U 393768 5 17 (C 139912)))))))))))))))))))) (U 780 3 8 (U 35588 9 11 (U 1560 3 10 (U 68866 1 16 (U 98332 4 15 (U 68868 2 10 (B 3 6 (U 131650 6 9 (B 1 7 (U 525456 7 10 (U 1114260 2 20 (U 1573922 5 19 (U 1134736 4 12 (U 1048752 5 7 (U 524692 4 8 (U 1667201 13 16 (U 143682 8 13 (U 24728 3 14 (U 541762 6 19 (U 297056 6 15 (U 16592 6 7 (C 524952))))))))))))) (U 525442 7 10 (B 2 6 (U 297056 6 15 (U 541776 6 19 (U 689923 10 15 (U 628997 11 19 (U 958985 18 19 (U 1634433 14 15 (B 4 7 (B 2 13 (C 665090) (U 12428 3 12 (U 47236 11 13 (U 664088 4 17 (C 138563))))) (U 16592 6 7 (C 524952))))))))) (U 4292 6 7 (U 139912 7 17 (B 2 13 (C 665090) (U 12428 3 12 (U 529730 6 19 (U 524952 4 7 (U 47236 11 13 (C 664088)))))))))))) (U 262248 5 6 (U 131656 6 9 (U 393768 5 17 (U 426508 2 18 (U 426754 8 18 (U 1412129 10 15 (B 2 7 (C 525442) (U 4292 6 7 (B 4 5 (U 20564 2 14 (U 1639696 8 20 (U 673282 9 14 (C 1395745)))) (U 1048752 4 7 (U 525442 7 10 (U 1573936 5 19 (C 541776)))))))))))))))))))))))))))))
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs11 : certs11.all checkEntry = true := by decide

private def certs12 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((22, 26, 5, 24, 5, 24), C 664072),
  ((22, 26, 5, 24, 9, 20), C 1994753),
  ((22, 26, 5, 24, 12, 17), C 1994753),
  ((22, 26, 12, 17, 12, 17), C 1415425),
  ((22, 28, 3, 9, 20, 24), C 394498),
  ((22, 28, 3, 12, 17, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 661762 1 12 (U 661764 2 19 (U 1400848 4 13 (B 3 5 (U 780 2 9 (B 3 6 (U 131394 6 8 (U 133218 5 17 (U 438793 9 12 (U 500233 16 17 (B 1 7 (U 12428 2 13 (U 20628 2 14 (U 1400864 5 18 (C 430349)))) (U 524450 5 7 (C 135556))))))) (U 262232 4 6 (U 131394 6 8 (U 1300 2 10 (U 67106 1 16 (U 98332 4 15 (U 1573922 1 20 (C 1421320))))))))) (U 65592 4 5 (U 1300 2 10 (U 1573922 1 20 (U 1392664 3 14 (U 1384488 5 18 (U 395010 1 18 (U 1347612 4 15 (U 35586 9 11 (U 697090 8 13 (U 1355788 2 13 (U 1664032 5 14 (U 1071124 4 11 (C 1681441))))))))))))))))))))))),
  ((22, 28, 3, 17, 12, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (C 395522)))))),
  ((22, 28, 3, 20, 9, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (B 3 5 (U 780 2 9 (B 2 10 (U 67106 1 16 (U 98332 4 15 (U 35362 9 11 (B 3 10 (B 1 6 (U 131396 6 8 (U 327768 4 18 (U 352328 3 14 (U 352352 5 13 (U 12364 3 12 (C 660738)))))) (U 131394 6 8 (B 1 7 (U 525456 7 10 (U 1114264 3 20 (U 1573922 5 19 (U 1138832 4 13 (U 1400960 7 18 (U 262754 6 9 (U 4292 6 7 (U 133218 5 17 (U 297056 6 15 (U 524692 4 8 (U 1048752 5 7 (C 135556)))))))))))) (U 525442 7 10 (B 2 6 (U 262754 1 18 (U 1400848 4 13 (U 428292 8 18 (B 3 6 (U 133218 5 17 (U 297056 6 15 (U 541776 6 19 (U 689923 10 15 (U 697091 8 13 (U 1400864 5 14 (C 676100))))))) (U 8392 6 7 (U 135556 7 17 (B 4 6 (U 297056 6 11 (U 1050772 2 20 (U 524692 2 19 (C 1573922)))) (U 327768 6 16 (U 541776 6 19 (U 1400960 7 18 (U 1917968 18 19 (U 1412129 10 15 (U 1667201 12 16 (U 143938 9 12 (U 660738 10 12 (U 12428 2 13 (U 307272 6 15 (U 1400864 5 14 (C 545156))))))))))))))))))) (U 4292 6 7 (U 135556 7 17 (B 1 18 (U 1400848 4 13 (U 428292 8 18 (B 2 13 (U 1400864 5 14 (U 1392664 3 20 (U 1573922 5 19 (C 545156)))) (U 12428 3 12 (C 660738))))) (U 262754 6 9 (U 133218 5 17 (U 297056 6 15 (U 541776 6 19 (U 426754 8 18 (U 689923 10 15 (U 500233 16 17 (U 1149088 7 11 (U 1400960 7 18 (U 631433 3 19 (U 1573026 1 20 (C 1147020)))))))))))))))))))) (U 1560 4 9 (B 1 6 (U 131396 6 8 (U 327768 4 18 (U 352328 3 14 (U 352352 5 13 (U 12364 3 12 (U 1392736 6 20 (C 1333283))))))) (U 131394 6 8 (B 1 7 (U 525456 7 10 (U 1114264 3 20 (U 1573922 5 19 (U 1138832 4 13 (U 1400960 7 18 (U 262754 6 9 (U 4292 6 7 (U 133218 5 17 (U 297056 6 15 (U 524692 4 8 (U 1048752 5 7 (C 135556)))))))))))) (U 525442 7 10 (B 2 6 (U 262754 1 18 (U 1400848 4 13 (U 428292 8 18 (B 6 7 (U 135556 7 17 (B 5 17 (U 500233 16 17 (U 1400960 7 18 (U 329312 6 16 (U 100104 10 15 (U 1149088 7 11 (U 297056 6 15 (U 541776 6 19 (U 622988 3 19 (C 694533))))))))) (U 133218 6 11 (U 164450 6 15 (U 327768 6 16 (U 541776 6 19 (C 625028))))))) (U 8898 7 9 (U 16592 4 6 (U 1050772 2 20 (U 297056 6 11 (U 8392 3 7 (U 1048752 4 5 (C 1090147))))))))))) (U 4292 6 7 (U 135556 7 17 (B 1 18 (U 1400848 4 13 (U 428292 8 18 (B 5 17 (U 500233 16 17 (U 1400960 7 18 (U 1917968 18 19 (U 1667201 12 16 (U 660738 10 12 (B 4 5 (U 1138848 5 14 (C 673040)) (U 1048752 4 7 (U 327792 6 16 (U 1573936 5 19 (U 541776 6 19 (U 1149088 7 11 (C 1379377)))))))))))) (U 133218 6 11 (U 294988 6 15 (U 327768 6 16 (U 541776 6 19 (U 1149060 2 20 (U 1573922 5 19 (C 625028)))))))))) (U 262754 6 9 (U 133218 5 17 (U 297056 6 15 (U 541776 6 19 (U 426754 8 18 (U 689923 10 15 (U 500233 16 17 (U 1149088 7 11 (U 1400960 7 18 (U 631433 3 19 (U 1573026 1 20 (C 1147020))))))))))))))))))))))))) (U 1300 4 8 (B 4 7 (U 525442 7 10 (B 3 10 (U 67106 1 16 (U 67120 4 9 (U 98332 4 15 (U 1573936 5 19 (U 35362 9 11 (U 660740 10 12 (U 307336 7 18 (C 1379377)))))))) (U 1560 4 9 (B 1 6 (U 131396 6 8 (B 2 7 (B 3 7 (B 4 18 (U 1400960 7 16 (U 98332 4 15 (C 426754))) (U 327768 6 16 (U 67106 5 10 (U 1392688 5 14 (U 20564 4 12 (U 24664 4 13 (C 13186))))))) (U 8392 6 7 (U 132180 4 17 (U 135554 1 12 (U 12364 2 13 (U 20564 2 14 (C 549506))))))) (U 4292 6 7 (U 132180 4 17 (C 135556))))) (U 131394 6 8 (B 1 18 (U 327792 6 16 (U 1392688 5 14 (U 352280 4 13 (U 140162 7 17 (U 1392664 3 20 (U 100104 10 15 (U 428292 8 18 (U 673026 1 14 (U 672788 2 19 (U 1573026 5 7 (C 1573922))))))))))) (U 262754 6 9 (B 2 7 (B 4 18 (U 1400960 7 16 (U 98332 4 15 (C 426754))) (U 327792 6 16 (U 1392688 5 14 (U 20564 4 12 (U 135554 7 17 (U 132180 6 10 (U 352280 4 13 (C 13186)))))))) (U 4292 6 7 (U 132180 4 17 (C 135556))))))))))) (U 1048752 5 7 (U 525456 7 10 (U 67106 1 16 (U 67120 4 9 (U 98332 4 15 (U 1573936 5 19 (U 135556 7 17 (U 35362 9 11 (U 426530 1 18 (U 1392688 5 14 (C 545156))))))))))))))) (U 65592 4 5 (U 1300 2 10 (B 3 6 (U 131394 6 8 (U 780 2 9 (U 67106 1 16 (U 67112 3 10 (U 98332 4 15 (U 133218 5 17 (U 297056 6 15 (U 541776 6 19 (U 35362 9 11 (U 673040 8 14 (U 1400864 5 13 (U 1400848 4 18 (U 262754 6 9 (U 426754 8 18 (U 178436 11 13 (U 1664016 10 13 (U 689923 10 15 (U 697091 1 13 (U 700677 2 19 (U 1573922 1 20 (U 1638952 9 20 (U 1138712 3 14 (U 1071172 2 14 (U 1071200 5 12 (U 1054804 4 11 (U 1138768 6 16 (C 598809))))))))))))))))))))))))))) (U 262248 5 6 (C 131396))))))))))))
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs12 : certs12.all checkEntry = true := by decide

private def certs13 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((22, 28, 3, 24, 5, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 1400848 4 13 (U 664322 8 13 (U 1300 2 10 (U 1400864 5 14 (U 1419296 11 13 (B 3 5 (U 780 2 9 (U 67106 1 16 (U 98332 4 15 (U 35362 9 11 (U 689923 10 15 (B 3 10 (U 1379377 4 5 (U 1395729 11 14 (U 673538 1 14 (U 647689 14 15 (B 1 6 (U 131396 6 8 (U 327768 3 18 (U 20564 4 12 (U 1327184 6 20 (C 1349667))))) (U 131394 6 8 (B 1 7 (U 524936 7 9 (U 1050772 2 20 (U 1114264 3 20 (U 20628 4 12 (U 1327248 7 18 (C 1352227)))))) (U 524930 7 9 (B 2 6 (U 263266 1 18 (U 533058 6 19 (U 1392664 3 20 (U 694532 11 19 (U 133218 5 17 (U 395540 8 18 (U 396368 4 6 (C 672028)))))))) (U 4292 6 7 (U 135556 7 17 (U 533058 6 19 (B 1 18 (U 1392664 3 20 (U 421957 2 13 (U 1664512 9 20 (U 1050772 4 7 (U 264276 6 11 (C 559490)))))) (U 263266 6 10 (U 164450 5 17 (U 1049762 1 20 (U 1050772 4 7 (U 20564 4 12 (C 307299))))))))))))))))))) (U 1560 4 9 (B 1 6 (U 131396 6 8 (U 262256 4 5 (U 327768 3 18 (U 20564 4 12 (C 660226))))) (U 131394 6 8 (B 4 5 (B 1 7 (U 524936 7 9 (U 1050772 2 20 (U 1114264 3 20 (U 20628 4 12 (C 660226))))) (U 524930 7 9 (U 1050772 2 20 (U 20628 4 12 (C 660226))))) (U 262256 4 6 (U 533058 6 19 (U 164450 5 17 (U 1639448 3 20 (U 1639472 5 19 (U 659724 3 12 (U 1316912 4 12 (C 143938)))))))))))))))))) (U 65592 4 5 (B 2 9 (U 67106 1 16 (U 67112 3 10 (U 98332 4 15 (U 35362 9 11 (U 689923 10 15 (U 631337 5 19 (U 694532 11 19 (U 1917968 18 19 (U 708869 14 15 (U 1395729 11 14 (U 673538 1 14 (B 1 6 (U 131396 6 8 (U 327768 3 18 (U 20564 4 12 (U 1327184 6 20 (C 1349667))))) (U 131394 6 8 (B 1 7 (C 606365) (U 524930 7 9 (B 2 6 (U 263266 1 18 (U 533058 6 19 (U 133218 5 17 (U 395540 8 18 (U 396368 4 6 (U 362592 6 16 (U 151828 4 12 (U 1316960 6 20 (C 1655061))))))))) (U 4292 6 7 (U 135556 7 17 (U 533058 6 19 (U 133218 5 17 (U 396560 8 18 (U 151828 4 12 (U 1316960 6 20 (U 1317024 7 18 (U 143938 9 12 (C 673552)))))))))))))))))))))))))) (U 780 3 8 (U 35588 9 11 (B 3 10 (U 1395729 11 14 (U 673538 1 14 (U 647689 14 15 (U 689923 10 15 (B 1 6 (U 131396 6 8 (U 20564 4 12 (U 1327184 6 20 (U 660226 9 12 (U 694530 11 19 (U 1415200 12 16 (U 1349667 1 18 (U 264276 6 11 (C 533064))))))))) (U 131394 6 8 (B 3 7 (U 524930 7 9 (B 1 18 (U 327784 6 16 (U 1392664 3 20 (C 1052034))) (U 263266 6 10 (U 396322 5 17 (U 396546 8 18 (U 327784 6 16 (U 151828 4 12 (C 307299)))))))) (U 8392 6 7 (U 524936 7 9 (U 533058 6 19 (B 1 18 (U 327784 6 16 (U 1392664 3 20 (U 352392 7 18 (U 1052034 7 10 (U 135556 7 17 (U 1149088 5 7 (C 369193))))))) (U 263266 6 10 (U 131660 3 17 (U 396322 5 17 (U 396546 8 18 (U 327784 6 16 (U 151828 4 12 (C 307299)))))))))))))))))) (U 1560 4 9 (C 67112))))))))))))))))))),
  ((22, 28, 3, 24, 9, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 946241 6 19 (U 1863809 7 18 (U 1929217 12 16 (U 1994753 17 20 (B 3 5 (U 780 2 9 (B 2 10 (U 67106 1 16 (U 98332 4 15 (U 35362 9 11 (U 660738 10 12 (B 3 10 (B 1 6 (U 131396 6 8 (U 262256 4 5 (U 327768 3 18 (U 8392 6 7 (U 525442 7 10 (U 12364 2 13 (U 135554 7 17 (U 396322 5 17 (U 396546 8 18 (U 1093768 7 15 (C 369761))))))))))) (U 131394 6 8 (B 4 5 (B 1 7 (U 525456 7 10 (U 263266 6 10 (C 4292))) (U 525442 7 10 (U 12428 2 13 (U 1093768 7 15 (U 1400864 5 14 (U 20628 4 12 (U 24728 4 13 (U 1095712 11 13 (U 1138824 7 16 (U 1400840 3 18 (U 263266 6 10 (C 4292)))))))))))) (U 262256 4 6 (U 67120 4 9 (U 164450 5 17 (U 454721 14 15 (B 1 7 (U 525456 7 10 (U 263266 6 10 (C 4292))) (U 525442 7 10 (U 12428 2 13 (U 143938 9 12 (U 1093768 7 15 (U 20628 2 14 (C 550402)))))))))))))) (U 1560 4 9 (B 1 6 (U 131396 6 8 (U 262256 4 5 (U 327768 3 18 (U 8392 6 7 (U 525442 7 10 (U 135554 7 17 (U 352336 4 13 (U 352352 5 14 (U 20564 4 12 (U 144130 8 13 (U 1095712 11 13 (U 1138760 6 20 (C 1094178))))))))))))) (U 131394 6 8 (B 4 5 (B 1 7 (U 525456 7 10 (U 263266 6 10 (C 4292))) (U 525442 7 10 (B 2 6 (U 263266 1 18 (U 1400840 3 14 (U 1400864 5 13 (U 1384472 4 20 (U 395540 8 18 (U 524692 4 7 (C 1049250))))))) (U 4292 6 7 (U 263266 1 18 (U 135554 7 17 (U 1400840 3 14 (U 1400864 5 13 (U 1384472 4 20 (U 395540 8 18 (U 545154 8 14 (U 178436 11 13 (U 877584 10 13 (U 936976 11 19 (U 264276 4 6 (C 432197)))))))))))))))) (U 262256 4 6 (U 164450 5 17 (U 454721 14 15 (B 1 7 (U 525456 7 10 (U 263266 6 10 (C 4292))) (U 525442 7 10 (B 2 6 (U 263266 1 18 (U 1400840 3 14 (U 803888 5 19 (U 1639944 10 20 (U 1392688 4 20 (U 395540 8 18 (U 524692 4 7 (C 1093824)))))))) (U 4292 6 7 (U 263266 1 18 (U 524692 2 19 (U 135554 7 17 (U 803888 5 14 (C 1400840))))))))))))))))))))) (U 1300 4 8 (B 4 6 (C 131394) (U 262256 5 6 (C 131396)))))) (U 65592 4 5 (U 1300 2 10 (B 3 7 (U 525442 7 10 (U 1560 4 9 (C 67112))) (U 1048744 5 7 (U 525456 7 10 (U 524692 2 19 (U 4292 6 7 (U 131396 6 8 (U 135556 7 17 (B 2 9 (U 67106 1 16 (U 67112 3 10 (U 98332 4 15 (U 35362 9 11 (U 396322 1 18 (U 396384 6 11 (U 327784 6 16 (U 1114264 4 20 (U 164450 6 15 (C 563587)))))))))) (U 780 3 8 (U 35588 9 11 (B 3 10 (U 396322 1 18 (U 327784 6 16 (U 1114264 4 20 (U 396384 6 11 (U 131660 3 17 (U 1384488 5 13 (U 12364 3 12 (C 660738)))))))) (U 1560 4 9 (C 67112)))))))))))))))))))))))))),
  ((22, 28, 3, 24, 12, 17), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 1186050 1 12 (U 1186052 2 20 (U 876560 4 13 (U 1917968 4 20 (U 1926144 10 13 (U 1679881 3 20 (U 1470529 6 20 (U 131396 6 8 (U 262256 4 5 (U 1300 2 10 (C 12364))))))))))))))))),
  ((22, 28, 5, 9, 18, 24), C 394754),
  ((22, 28, 5, 10, 17, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 762377 3 19 (B 3 5 (U 780 2 9 (B 2 6 (C 131650) (U 262228 4 6 (U 131650 6 9 (U 1560 3 10 (U 67106 1 16 (U 67120 4 5 (U 1300 2 10 (U 98332 4 15 (U 1573922 1 20 (U 282692 2 14 (U 35362 9 11 (U 362564 6 16 (U 1639968 9 20 (C 1316932))))))))))))))) (U 65592 4 5 (U 1300 2 10 (U 1573922 1 20 (U 1349893 8 20 (B 2 6 (U 131650 6 9 (U 780 3 8 (U 35588 9 11 (B 1 7 (U 1114264 7 16 (U 67106 5 9 (U 1560 3 10 (U 1674272 10 15 (U 722691 8 16 (B 3 6 (U 263490 1 18 (U 263504 4 6 (U 266388 4 12 (C 530530)))) (U 8392 6 7 (U 139912 7 17 (U 197730 5 17 (U 1574048 7 10 (U 1081500 4 15 (U 394004 9 18 (U 265314 1 18 (U 266388 4 12 (U 278676 2 14 (C 1331360)))))))))))))))) (U 524450 5 7 (U 526722 7 11 (U 1114264 7 16 (U 139912 7 17 (U 432389 2 17 (U 1804321 17 20 (U 956673 18 19 (U 500233 9 18 (B 3 6 (U 263490 1 18 (U 263504 4 6 (U 1560 3 10 (C 658531)))) (U 8392 6 7 (U 197730 1 16 (U 98332 4 15 (U 197736 3 10 (U 165986 6 15 (C 557954))))))))))))))))))) (U 262228 4 6 (U 131650 6 9 (U 1560 3 10 (U 282692 2 14 (U 1674272 10 15 (U 1657889 11 14 (U 1138712 4 13 (C 1138728))))))))))))))))))))),
  ((22, 28, 5, 17, 10, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 460290 1 16 (U 98332 4 15 (C 426754))))))))),
  ((22, 28, 5, 18, 9, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (B 3 5 (U 780 2 9 (B 2 10 (U 67106 1 16 (U 98332 4 15 (U 35362 9 11 (B 3 10 (B 1 6 (U 131656 6 9 (C 264260)) (U 131650 6 9 (C 264260))) (U 1560 4 9 (B 1 6 (U 131656 6 9 (C 264260)) (U 131650 6 9 (C 264260)))))))) (U 1300 4 8 (B 4 7 (U 525442 7 10 (B 3 10 (U 67106 1 16 (U 67120 4 9 (U 98332 4 15 (U 1573936 5 19 (U 139912 7 17 (U 35362 9 11 (U 1786896 17 20 (U 762377 15 19 (B 3 6 (C 264288) (U 8392 6 7 (U 131656 6 9 (C 264260)))))))))))) (U 1560 4 9 (B 1 6 (U 131656 6 9 (U 264260 6 11 (U 35362 1 15 (U 98332 2 16 (U 67106 5 10 (U 100400 4 11 (U 294988 3 18 (U 307268 2 13 (U 139906 7 17 (U 132184 6 10 (U 4292 2 7 (U 8392 3 7 (U 131404 6 8 (U 266464 5 12 (U 1149088 7 15 (C 169229)))))))))))))))) (U 131650 6 9 (U 264260 6 11 (U 35362 1 15 (U 98332 2 16 (U 67106 5 10 (U 100400 4 11 (U 722691 8 16 (B 2 7 (U 1149088 7 15 (U 590498 5 19 (U 1639448 3 20 (U 1114786 9 20 (U 1331268 2 14 (C 673282)))))) (U 4292 6 7 (U 132184 4 17 (U 139906 1 13 (U 12364 3 12 (U 24664 3 14 (C 1071264)))))))))))))))))) (U 1048752 5 7 (U 525456 7 10 (U 67106 1 16 (U 67120 4 9 (U 98332 4 15 (U 1573936 5 19 (U 35362 9 11 (U 762377 15 19 (B 2 6 (C 131650) (U 4292 6 7 (U 264260 6 11 (C 131656)))))))))))))))) (U 65592 4 5 (U 1300 2 10 (B 2 9 (U 67106 1 16 (U 67112 3 10 (U 98332 4 15 (U 35362 9 11 (B 1 6 (U 131656 6 9 (C 264260)) (U 131650 6 9 (C 264260))))))) (U 780 3 8 (U 35588 9 11 (B 3 10 (B 1 6 (U 131656 6 9 (C 264260)) (U 131650 6 9 (U 264260 2 6 (C 264288)))) (U 1560 4 9 (C 67112))))))))))))))),
  ((22, 28, 5, 24, 9, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 1000464 4 17 (U 1008640 10 13 (U 946241 6 19 (U 1863809 7 18 (U 1011713 12 16 (U 1994753 17 20 (U 1917969 10 20 (U 1925137 4 13 (B 3 5 (U 780 2 9 (B 2 10 (U 67106 1 16 (U 98332 4 15 (U 35362 9 11 (U 1095684 11 13 (B 3 10 (U 1093644 3 12 (U 661250 9 12 (B 1 6 (U 131656 6 9 (U 264276 2 18 (U 4292 6 7 (U 525442 7 10 (U 1050756 7 11 (U 327768 3 18 (U 1081484 7 15 (C 302115)))))))) (U 131650 6 9 (U 1054788 6 20 (B 2 7 (C 525442) (U 4292 6 7 (U 1050756 7 11 (U 1081484 7 15 (U 525456 7 10 (U 139912 7 17 (C 171075)))))))))))) (U 1560 4 9 (B 1 6 (U 131656 6 9 (U 264276 2 18 (U 4292 6 7 (U 525442 7 10 (U 1050756 7 11 (U 327768 3 18 (U 12364 3 12 (U 139906 7 17 (U 1054788 6 20 (C 1349667)))))))))) (U 131650 6 9 (U 264276 2 18 (U 4292 6 7 (U 1050756 7 11 (U 12428 3 12 (U 139912 7 17 (U 525456 7 10 (U 263266 5 6 (U 131404 2 17 (C 394786))))))))))))))))) (U 1300 4 8 (U 238345 8 16 (B 4 6 (U 131650 6 9 (U 1560 3 10 (C 67120))) (U 262256 5 6 (U 131656 6 9 (U 131404 2 17 (U 143688 3 12 (U 143682 1 6 (U 144130 9 12 (U 1916977 5 14 (U 20564 4 12 (U 1560 3 10 (C 67120))))))))))))))) (U 65592 4 5 (U 1300 2 10 (U 1095684 11 13 (U 238121 5 9 (U 780 3 8 (U 1560 3 10 (U 35588 9 11 (U 1093644 3 12 (U 661250 9 12 (U 1417256 3 18 (C 922883))))))))))))))))))))))))))
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs13 : certs13.all checkEntry = true := by decide

private def certs14 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((22, 28, 5, 24, 10, 17), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 1532928 10 13 (U 1612037 2 20 (U 1286665 3 20 (U 1917969 4 20 (U 1935393 5 19 (U 1470529 6 20 (U 131656 6 9 (U 1863809 7 18 (U 1874177 8 18 (U 1548801 9 18 (U 2049025 17 19 (U 1542177 11 17 (U 1548321 5 13 (U 12364 3 12 (U 1225472 9 12 (U 1524768 5 14 (C 1601921))))))))))))))))))))))),
  ((22, 28, 6, 9, 17, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 1852432 4 19 (U 1926144 10 13 (U 1863809 7 18 (U 1929217 12 16 (B 3 5 (U 780 2 9 (B 2 6 (U 263234 6 10 (U 1300 4 8 (B 1 7 (U 1048752 5 7 (B 3 6 (U 1560 4 9 (B 4 6 (U 131906 1 17 (U 135308 3 12 (C 530530))) (U 16592 6 7 (B 3 20 (U 1065072 5 14 (U 20628 4 12 (U 24728 4 13 (C 799491)))) (U 1114264 7 16 (C 328290)))))) (U 8392 6 7 (U 131912 6 8 (U 143432 3 12 (B 3 10 (U 67106 1 16 (U 1114264 3 20 (C 1573922))) (U 1560 4 9 (B 3 20 (U 1573922 5 10 (U 1852418 1 14 (U 20628 4 12 (U 24664 4 13 (C 275043))))) (U 1114264 7 16 (C 328290)))))))))) (U 524450 5 7 (U 526722 7 11 (U 1935393 15 18 (U 1634433 14 15 (B 3 6 (U 1560 4 9 (B 1 16 (U 98332 4 15 (U 35362 9 11 (C 557954))) (U 67106 5 10 (U 1574018 1 20 (U 328290 6 16 (U 98332 4 15 (U 35362 9 11 (C 557954)))))))) (U 8392 6 7 (U 131912 6 8 (U 1574018 1 20 (U 143432 3 12 (U 530530 6 19 (U 557452 3 19 (U 1574276 8 20 (U 1065072 5 14 (U 24664 4 13 (U 1130584 6 16 (C 1147020))))))))))))))))))) (U 131148 3 6 (U 263234 6 10 (U 1560 4 9 (U 165956 6 15 (U 143428 2 13 (U 1300 4 8 (U 100104 8 16 (U 1679905 9 20 (U 1681441 11 13 (U 1674272 5 10 (B 1 7 (U 1048752 5 7 (U 4292 6 7 (U 860706 1 16 (U 1114264 3 20 (U 98332 4 15 (U 1065072 5 14 (C 83101))))))) (U 524450 5 7 (U 4292 6 7 (U 526722 7 11 (U 1574018 1 20 (U 1082764 8 20 (U 860706 1 16 (U 98332 4 15 (U 35362 9 11 (C 557954)))))))))))))))))))))) (U 65592 4 5 (U 1300 2 10 (U 1573922 1 20 (U 143372 3 12 (U 143428 2 6 (C 263234))))))))))))))))),
  ((22, 28, 6, 17, 9, 24), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 1852432 4 18 (U 428292 2 18 (U 428800 9 11 (U 1926144 10 13 (U 500233 3 18 (U 1863809 7 18 (U 525456 7 10 (U 1929217 12 16 (B 3 5 (U 780 2 9 (B 2 6 (C 262242) (U 131148 3 6 (C 262242)))) (U 65592 4 5 (U 1300 2 10 (U 12428 3 12 (U 139404 7 17 (U 143428 2 6 (C 262242))))))))))))))))))))),
  ((22, 28, 6, 24, 9, 17), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 493600 5 17 (U 1639938 1 16 (U 98332 4 15 (U 35586 9 11 (U 493572 2 18 (U 1852418 1 14 (U 1852432 4 20 (U 1926144 10 13 (U 1863809 7 18 (U 1929217 12 16 (U 1349667 5 12 (U 1349891 8 18 (B 3 5 (U 780 2 9 (U 143372 2 13 (C 1352227))) (U 65592 4 5 (U 1300 2 10 (U 20628 4 7 (C 1048738))))))))))))))))))))))),
  ((22, 28, 9, 10, 17, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 394498 1 18 (U 394512 4 8 (U 65592 3 5 (U 780 2 9 (U 1573410 1 20 (U 1608224 9 11 (U 1349893 8 20 (U 1417737 9 18 (U 1679881 3 19 (U 1679905 5 13 (U 1093644 3 12 (U 1095684 11 13 (U 1417228 2 16 (U 67106 5 10 (U 1560 4 9 (U 100400 4 15 (U 394260 2 17 (U 730626 1 13 (C 484369))))))))))))))))))))))))),
  ((22, 28, 9, 12, 17, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 394754 1 18 (U 394768 4 9 (U 1574946 1 20 (U 1575172 2 19 (U 1417737 9 20 (B 3 5 (U 780 2 9 (B 3 6 (U 132162 6 10 (U 394264 3 17 (B 1 7 (U 1050756 7 11 (U 1081484 7 15 (U 270488 4 13 (U 278680 3 14 (U 286912 6 7 (U 148624 7 17 (U 35362 9 11 (U 671842 6 19 (U 1054788 6 20 (U 591496 7 16 (C 197218))))))))))) (U 524450 5 7 (U 1050756 7 11 (U 1081484 7 15 (B 2 6 (U 1300 4 8 (U 418368 9 14 (U 658019 9 11 (U 100400 4 15 (U 20628 4 12 (U 530530 5 12 (U 12428 2 13 (C 533090)))))))) (U 4292 6 7 (U 1054788 6 20 (U 418368 9 14 (U 290884 2 13 (U 533090 6 19 (U 729634 1 16 (U 98332 4 15 (U 20628 4 12 (U 148624 7 17 (C 172643))))))))))))))))) (U 262232 4 6 (U 132162 6 10 (U 286792 3 14 (U 393800 3 17 (U 672802 5 10 (U 1300 4 8 (U 671842 6 19 (U 418368 9 14 (U 290884 2 13 (U 729634 1 16 (U 98332 4 15 (U 35362 9 11 (C 739377))))))))))))))) (U 65592 4 5 (U 1300 2 10 (U 67106 1 16 (U 67112 3 10 (U 98332 4 15 (U 35362 9 11 (U 1417228 2 13 (U 418832 4 13 (U 418880 6 10 (U 262232 4 6 (U 286792 3 14 (U 393800 3 17 (U 533090 6 19 (C 740369)))))))))))))))))))))))))),
  ((22, 28, 9, 17, 10, 20), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 460290 1 16 (U 98332 4 15 (U 35586 9 11 (U 1673220 2 20 (U 1673248 5 19 (U 1417737 3 18 (B 3 5 (U 780 2 9 (U 1679881 9 19 (U 1417761 5 13 (U 569613 3 12 (C 1349666))))) (U 65592 4 5 (U 1300 2 10 (U 394274 5 17 (U 659732 4 12 (C 1349666)))))))))))))))))),
  ((22, 28, 9, 17, 12, 18), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 460290 1 16 (U 98332 4 15 (U 35586 9 11 (U 1317124 2 18 (B 3 5 (U 780 2 9 (B 1 6 (U 132176 6 10 (U 487489 12 16 (U 1317122 1 20 (U 1054788 6 11 (U 396546 11 17 (U 131672 4 9 (U 459336 3 18 (U 1638428 2 19 (U 1673248 11 19 (C 664136)))))))))) (U 262242 5 6 (U 132162 6 10 (U 264514 6 11 (U 394274 5 17 (U 295746 6 15 (U 131412 4 8 (U 67120 4 9 (U 396546 11 17 (U 664136 6 19 (C 1673248)))))))))))) (U 65592 4 5 (U 1300 2 10 (U 394274 5 17 (B 1 6 (U 132176 6 10 (U 131412 6 8 (U 487489 12 16 (U 1317122 1 20 (U 1054788 6 11 (U 396546 11 17 (U 131672 4 9 (U 262760 3 18 (U 67112 3 10 (U 1638428 2 19 (C 1671208))))))))))) (U 262242 5 6 (C 131412)))))))))))))))))
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs14 : certs14.all checkEntry = true := by decide

private def certs15 : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) := [
  ((22, 28, 9, 18, 9, 20), C 672784),
  ((22, 28, 9, 18, 12, 17), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 1317124 2 20 (U 1786896 4 20 (U 1779200 10 13 (U 1787392 9 14 (U 1679881 3 20 (U 1470529 6 20 (U 132176 6 10 (U 264260 6 11 (U 1732737 7 17 (U 1810945 15 17 (U 1634433 14 15 (U 1536001 12 16 (U 1994753 18 19 (B 3 5 (U 780 2 9 (U 20564 4 12 (U 1317122 1 18 (U 294988 6 15 (U 1639938 1 16 (U 98332 4 15 (U 35362 9 11 (U 327772 6 16 (U 1607426 8 19 (U 1574434 5 10 (C 1679905))))))))))) (U 65592 4 5 (U 1300 2 10 (U 12364 3 12 (U 1317122 1 18 (U 294988 6 15 (U 1639938 1 16 (U 98332 4 15 (U 35586 9 11 (U 327772 6 16 (U 309252 11 13 (U 1607426 8 19 (U 1574434 5 9 (U 780 3 8 (U 1560 3 10 (C 1088771))))))))))))))))))))))))))))))))))),
  ((22, 28, 9, 20, 10, 17), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 1532416 9 14 (U 1612037 2 20 (U 1417737 3 20 (U 1786897 4 20 (U 1470529 6 20 (U 132176 6 10 (U 1732737 7 17 (U 1548801 15 17 (U 1634433 14 15 (U 1795073 10 13 (U 1536001 12 16 (U 1994753 18 19 (B 3 5 (U 780 2 9 (U 20564 4 12 (U 540756 6 19 (U 544900 2 7 (C 1048738))))) (U 65592 4 5 (U 262248 5 6 (U 1300 2 10 (U 12364 3 12 (U 131412 2 17 (U 524436 4 7 (C 1048738)))))))))))))))))))))))))),
  ((22, 28, 10, 17, 12, 17), U 262 1 2 (U 522 1 3 (U 1042 1 4 (U 2084 2 5 (U 34828 3 11 (U 2338 5 8 (U 684096 6 19 (U 684160 7 17 (U 1317122 1 12 (U 151572 2 14 (U 151632 4 6 (U 262242 5 6 (U 65592 3 5 (U 780 2 9 (U 12364 2 13 (C 1319458))))))))))))))))
]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private lemma check_certs15 : certs15.all checkEntry = true := by decide

private def allCerts : List ((Nat × Nat × Nat × Nat × Nat × Nat) × ProofTree) :=
  certs0 ++ certs1 ++ certs2 ++ certs3 ++ certs4 ++ certs5 ++ certs6 ++ certs7 ++ certs8 ++ certs9 ++ certs10 ++ certs11 ++ certs12 ++ certs13 ++ certs14 ++ certs15

private lemma check_allCerts : allCerts.all checkEntry = true := by
  simp only [allCerts, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨check_certs0, check_certs1⟩, check_certs2⟩, check_certs3⟩, check_certs4⟩, check_certs5⟩, check_certs6⟩, check_certs7⟩, check_certs8⟩, check_certs9⟩, check_certs10⟩, check_certs11⟩, check_certs12⟩, check_certs13⟩, check_certs14⟩, check_certs15⟩

private def orbitKeys : List Nat := [827068078, 824972974, 823925422, 826877614, 824845998, 690759342, 826845870, 823798446, 689711790, 824750766, 823734958, 622604974, 823924430, 826844878, 823797454, 689710798, 823702222, 826838926, 823791502, 824743822, 823728014, 622598030, 823696270, 622375822, 818679509, 816584405, 815536853, 826615509, 824583893, 818489045, 816457429, 682370773, 617359061, 823536341, 818457301, 583805653, 826612533, 824580917, 818486069, 816454453, 812391221, 682367797, 617356085, 617165621, 826675029, 818548565, 684461909, 826611541, 824579925, 818485077, 816453461, 812390229, 682366805, 617355093, 826579797, 823532373, 818453333, 815405909, 681319253, 583801685, 690366293, 684271445, 682239829, 617228117, 689318741, 684239701, 583674709, 617132885, 826609557, 824577941, 818483093, 816451477, 812388245, 682364821, 617353109, 824514453, 816387989, 615258005, 824482709, 823466901, 816356245, 815340437, 614210453, 581704597, 690300821, 682174357, 617162645, 615131029, 622209941, 682142613, 617130901, 583609237, 826578774, 823531350, 818452310, 815404886, 811341654, 681318230, 583800662, 583578454, 826576790, 823529366, 818450326, 815402902, 811339670, 681316246, 583798678, 824481686, 823465878, 816355222, 815339414, 614209430, 581703574, 823434134, 815307670, 580656022, 689252246, 622208918, 682141590, 617129878, 681125782, 583608214, 581576598, 583576470]

private lemma allCerts_keys : allCerts.map (fun e => packCfg e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2.1 e.1.2.2.2.2.1 e.1.2.2.2.2.2) = orbitKeys := by
  decide

private lemma packCfg_inj : ∀ d0 ∈ DCands, ∀ d1 ∈ DCands, ∀ y0 ∈ P2Cands, ∀ y1 ∈ P2Cands,
    ∀ z0 ∈ P2Cands, ∀ z1 ∈ P2Cands,
    ∀ d0' ∈ DCands, ∀ d1' ∈ DCands, ∀ y0' ∈ P2Cands, ∀ y1' ∈ P2Cands,
    ∀ z0' ∈ P2Cands, ∀ z1' ∈ P2Cands,
    packCfg d0 d1 y0 y1 z0 z1 = packCfg d0' d1' y0' y1' z0' z1' →
    d0 = d0' ∧ d1 = d1' ∧ y0 = y0' ∧ y1 = y1' ∧ z0 = z0' ∧ z1 = z1' := by
  intro d0 hd0m d1 hd1m y0 hy0m y1 hy1m z0 hz0m z1 hz1m d0' hd0m' d1' hd1m' y0' hy0m' y1' hy1m' z0' hz0m' z1' hz1m' h
  have hd0 := D_lt_32 d0 hd0m
  have hd1 := D_lt_32 d1 hd1m
  have hy0 := P2_lt_32 y0 hy0m
  have hy1 := P2_lt_32 y1 hy1m
  have hz0 := P2_lt_32 z0 hz0m
  have hz1 := P2_lt_32 z1 hz1m
  have hd0' := D_lt_32 d0' hd0m'
  have hd1' := D_lt_32 d1' hd1m'
  have hy0' := P2_lt_32 y0' hy0m'
  have hy1' := P2_lt_32 y1' hy1m'
  have hz0' := P2_lt_32 z0' hz0m'
  have hz1' := P2_lt_32 z1' hz1m'
  unfold packCfg at h
  omega

private lemma allCerts_valid_dom :
    allCerts.all (fun e =>
      e.1.1 ∈ DCands && e.1.2.1 ∈ DCands &&
      e.1.2.2.1 ∈ P2Cands && e.1.2.2.2.1 ∈ P2Cands &&
      e.1.2.2.2.2.1 ∈ P2Cands && e.1.2.2.2.2.2 ∈ P2Cands) = true := by
  decide

private lemma orbit_impossible {d0 d1 y0 y1 z0 z1 : Nat}
    (hd0 : d0 ∈ DCands) (hd1 : d1 ∈ DCands)
    (hy0 : y0 ∈ P2Cands) (hy1 : y1 ∈ P2Cands)
    (hz0 : z0 ∈ P2Cands) (hz1 : z1 ∈ P2Cands)
    (hmem : packCfg d0 d1 y0 y1 z0 z1 ∈ orbitKeys)
    {G : SimpleGraph (Fin 21)} (hw : Witness G (cfgLabel d0 d1 y0 y1 z0 z1)) : False := by
  rw [← allCerts_keys, List.mem_map] at hmem
  obtain ⟨e, he, hpack⟩ := hmem
  have hdom := List.all_eq_true.mp allCerts_valid_dom e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
  rcases hdom with ⟨⟨⟨⟨⟨hd0', hd1'⟩, hy0'⟩, hy1'⟩, hz0'⟩, hz1'⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    packCfg_inj e.1.1 hd0' e.1.2.1 hd1' e.1.2.2.1 hy0' e.1.2.2.2.1 hy1' e.1.2.2.2.2.1 hz0' e.1.2.2.2.2.2 hz1'
      d0 hd0 d1 hd1 y0 hy0 y1 hy1 z0 hz0 z1 hz1 hpack
  have hchk := List.all_eq_true.mp check_allCerts e he
  have hbound := cfgRow_lt_128 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2.1 e.1.2.2.2.2.1 e.1.2.2.2.2.2
    hd0' hd1' hy0' hy1' hz0' hz1'
  exact checkTree_sound hw e.2 0 (initForbAux (cfgRow e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2.1 e.1.2.2.2.2.1 e.1.2.2.2.2.2) 21)
    ⟨fun _ _ h => by simp at h, validForb_initForbAux hbound hw.2.1 21 le_rfl⟩ hchk

private def orbitCovered : Bool :=
  DCands.all fun d0 =>
  DCands.all fun d1 =>
  if d0 < d1 then
    P2Cands.all fun y0 =>
    P2Cands.all fun y1 =>
    if y0 < y1 then
      let b0 := bitAt d0 0 + bitAt d1 0 + bitAt y0 0 + bitAt y1 0
      let b1 := bitAt d0 1 + bitAt d1 1 + bitAt y0 1 + bitAt y1 1
      let b2 := bitAt d0 2 + bitAt d1 2 + bitAt y0 2 + bitAt y1 2
      let b3 := bitAt d0 3 + bitAt d1 3 + bitAt y0 3 + bitAt y1 3
      let b4 := bitAt d0 4 + bitAt d1 4 + bitAt y0 4 + bitAt y1 4
      if b0 <= 2 && b1 <= 2 && b2 <= 3 && b3 <= 3 && b4 <= 4 then
        P2Cands.all fun z0 =>
        P2Cands.all fun z1 =>
        if z0 < z1 && degOk d0 d1 y0 y1 z0 z1 then
          let sd0 := min (swap23Mask d0) (swap23Mask d1)
          let sd1 := max (swap23Mask d0) (swap23Mask d1)
          let sy0 := min (swap23Mask y0) (swap23Mask y1)
          let sy1 := max (swap23Mask y0) (swap23Mask y1)
          let sz0 := min (swap23Mask z0) (swap23Mask z1)
          let sz1 := max (swap23Mask z0) (swap23Mask z1)
          orbitKeys.contains (packCfg d0 d1 y0 y1 z0 z1) ||
          orbitKeys.contains (packCfg d0 d1 z0 z1 y0 y1) ||
          orbitKeys.contains (packCfg sd0 sd1 sy0 sy1 sz0 sz1) ||
          orbitKeys.contains (packCfg sd0 sd1 sz0 sz1 sy0 sy1)
        else true
      else true
    else true
  else true

set_option maxHeartbeats 800000 in
private lemma orbitCovered_true : orbitCovered = true := by decide

private lemma swap23Mask_D_mem (d : Nat) (hd : d ∈ DCands) : swap23Mask d ∈ DCands := by
  revert d; decide

private lemma swap23Mask_P2_mem (p : Nat) (hp : p ∈ P2Cands) : swap23Mask p ∈ P2Cands := by
  revert p; decide

private lemma swap23Mask_inj : ∀ a < 32, ∀ b < 32, swap23Mask a = swap23Mask b → a = b := by
  decide

private lemma all_valid_cfg_impossible {d0 d1 y0 y1 z0 z1 : Nat}
    (hd0 : d0 ∈ DCands) (hd1 : d1 ∈ DCands) (hd : d0 < d1)
    (hy0 : y0 ∈ P2Cands) (hy1 : y1 ∈ P2Cands) (hy : y0 < y1)
    (hz0 : z0 ∈ P2Cands) (hz1 : z1 ∈ P2Cands) (hz : z0 < z1)
    (hdeg : degOk d0 d1 y0 y1 z0 z1 = true)
    {G : SimpleGraph (Fin 21)} (hw : Witness G (cfgLabel d0 d1 y0 y1 z0 z1)) : False := by
  have hcov := orbitCovered_true
  unfold orbitCovered at hcov
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcov d0 hd0) d1 hd1
  rw [if_pos hd] at h1
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 y0 hy0) y1 hy1
  rw [if_pos hy] at h2
  have hle : (bitAt d0 0 + bitAt d1 0 + bitAt y0 0 + bitAt y1 0 <= 2 &&
      bitAt d0 1 + bitAt d1 1 + bitAt y0 1 + bitAt y1 1 <= 2 &&
      bitAt d0 2 + bitAt d1 2 + bitAt y0 2 + bitAt y1 2 <= 3 &&
      bitAt d0 3 + bitAt d1 3 + bitAt y0 3 + bitAt y1 3 <= 3 &&
      bitAt d0 4 + bitAt d1 4 + bitAt y0 4 + bitAt y1 4 <= 4) = true := by
    simp only [degOk, Bool.and_eq_true, beq_iff_eq] at hdeg
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [if_pos hle] at h2
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 z0 hz0) z1 hz1
  rw [if_pos (by simp [hz, hdeg])] at h3
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h3
  have hsd0_mem : swap23Mask d0 ∈ DCands := swap23Mask_D_mem d0 hd0
  have hsd1_mem : swap23Mask d1 ∈ DCands := swap23Mask_D_mem d1 hd1
  have hsy0_mem : swap23Mask y0 ∈ P2Cands := swap23Mask_P2_mem y0 hy0
  have hsy1_mem : swap23Mask y1 ∈ P2Cands := swap23Mask_P2_mem y1 hy1
  have hsz0_mem : swap23Mask z0 ∈ P2Cands := swap23Mask_P2_mem z0 hz0
  have hsz1_mem : swap23Mask z1 ∈ P2Cands := swap23Mask_P2_mem z1 hz1
  have hsd_ne : swap23Mask d0 ≠ swap23Mask d1 := fun h =>
    hd.ne (swap23Mask_inj d0 (D_lt_32 _ hd0) d1 (D_lt_32 _ hd1) h)
  have hsy_ne : swap23Mask y0 ≠ swap23Mask y1 := fun h =>
    hy.ne (swap23Mask_inj y0 (P2_lt_32 _ hy0) y1 (P2_lt_32 _ hy1) h)
  have hsz_ne : swap23Mask z0 ≠ swap23Mask z1 := fun h =>
    hz.ne (swap23Mask_inj z0 (P2_lt_32 _ hz0) z1 (P2_lt_32 _ hz1) h)
  have hminD : min (swap23Mask d0) (swap23Mask d1) ∈ DCands := by
    rcases le_total (swap23Mask d0) (swap23Mask d1) with h | h
    · rw [min_eq_left h]; exact hsd0_mem
    · rw [min_eq_right h]; exact hsd1_mem
  have hmaxD : max (swap23Mask d0) (swap23Mask d1) ∈ DCands := by
    rcases le_total (swap23Mask d0) (swap23Mask d1) with h | h
    · rw [max_eq_right h]; exact hsd1_mem
    · rw [max_eq_left h]; exact hsd0_mem
  have hminY : min (swap23Mask y0) (swap23Mask y1) ∈ P2Cands := by
    rcases le_total (swap23Mask y0) (swap23Mask y1) with h | h
    · rw [min_eq_left h]; exact hsy0_mem
    · rw [min_eq_right h]; exact hsy1_mem
  have hmaxY : max (swap23Mask y0) (swap23Mask y1) ∈ P2Cands := by
    rcases le_total (swap23Mask y0) (swap23Mask y1) with h | h
    · rw [max_eq_right h]; exact hsy1_mem
    · rw [max_eq_left h]; exact hsy0_mem
  have hminZ : min (swap23Mask z0) (swap23Mask z1) ∈ P2Cands := by
    rcases le_total (swap23Mask z0) (swap23Mask z1) with h | h
    · rw [min_eq_left h]; exact hsz0_mem
    · rw [min_eq_right h]; exact hsz1_mem
  have hmaxZ : max (swap23Mask z0) (swap23Mask z1) ∈ P2Cands := by
    rcases le_total (swap23Mask z0) (swap23Mask z1) with h | h
    · rw [max_eq_right h]; exact hsz1_mem
    · rw [max_eq_left h]; exact hsz0_mem
  rcases h3 with ((h0 | h56) | h23) | h2356
  · exact orbit_impossible hd0 hd1 hy0 hy1 hz0 hz1 h0 hw
  · obtain ⟨G1, hw1⟩ := witness_pullback (witness_perm hw swap56Perm)
      (cfgRow_inj d0 d1 z0 z1 y0 y1 hd0 hd1 hd hz0 hz1 hz hy0 hy1 hy)
      (cfg_swap56_exists d0 d1 y0 y1 z0 z1 hd0 hd1 hy0 hy1 hz0 hz1)
    exact orbit_impossible hd0 hd1 hz0 hz1 hy0 hy1 h56 hw1
  · obtain ⟨G2, hw2⟩ := witness_pullback (witness_perm hw swap23Perm)
      (cfgRow_inj _ _ _ _ _ _ hminD hmaxD (by omega) hminY hmaxY (by omega) hminZ hmaxZ (by omega))
      (cfg_swap23_exists d0 d1 y0 y1 z0 z1 hd0 hd1 hy0 hy1 hz0 hz1)
    exact orbit_impossible hminD hmaxD hminY hmaxY hminZ hmaxZ h23 hw2
  · obtain ⟨G2, hw2⟩ := witness_pullback (witness_perm hw swap23Perm)
      (cfgRow_inj _ _ _ _ _ _ hminD hmaxD (by omega) hminY hmaxY (by omega) hminZ hmaxZ (by omega))
      (cfg_swap23_exists d0 d1 y0 y1 z0 z1 hd0 hd1 hy0 hy1 hz0 hz1)
    obtain ⟨G3, hw3⟩ := witness_pullback (witness_perm hw2 swap56Perm)
      (cfgRow_inj _ _ _ _ _ _ hminD hmaxD (by omega) hminZ hmaxZ (by omega) hminY hmaxY (by omega))
      (cfg_swap56_exists _ _ _ _ _ _ hminD hmaxD hminY hmaxY hminZ hmaxZ)
    exact orbit_impossible hminD hmaxD hminZ hmaxZ hminY hmaxY h2356 hw3

/- ### Bridge from H3 hypotheses to cfgLabel -/

private lemma ofMask7_base_mem :
    ofMask7 127 = univ ∧
    ofMask7 1 = ({0} : Finset (Fin 7)) ∧ ofMask7 2 = ({1} : Finset (Fin 7)) ∧
    ofMask7 4 = ({2} : Finset (Fin 7)) ∧ ofMask7 8 = ({3} : Finset (Fin 7)) ∧
    ofMask7 16 = ({4} : Finset (Fin 7)) ∧ ofMask7 32 = ({5} : Finset (Fin 7)) ∧
    ofMask7 64 = ({6} : Finset (Fin 7)) ∧
    ofMask7 3 = ({0, 1} : Finset (Fin 7)) ∧ ofMask7 5 = ({0, 2} : Finset (Fin 7)) ∧
    ofMask7 9 = ({0, 3} : Finset (Fin 7)) ∧ ofMask7 18 = ({1, 4} : Finset (Fin 7)) ∧
    ofMask7 98 = ({1, 5, 6} : Finset (Fin 7)) ∧ ofMask7 100 = ({2, 5, 6} : Finset (Fin 7)) ∧
    ofMask7 104 = ({3, 5, 6} : Finset (Fin 7)) := by
  decide

private lemma bitAt_p2_or32 (p : Nat) (hp : p ∈ P2Cands) (a : Fin 5) :
    bitAt (p ||| 32) a.val = bitAt p a.val := by
  revert p a; decide

private lemma bitAt_p2_or64 (p : Nat) (hp : p ∈ P2Cands) (a : Fin 5) :
    bitAt (p ||| 64) a.val = bitAt p a.val := by
  revert p a; decide

private lemma P_A_deg (a : Fin 5) :
    (P7.filter (fun p => (⟨a.val, by omega⟩ : Fin 7) ∈ p)).card +
    (A7.filter (fun t => (⟨a.val, by omega⟩ : Fin 7) ∈ t)).card =
      match a.val with
      | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 2 | _ => 1 := by
  revert a; decide

private lemma A7_has_56 (s : Finset (Fin 7)) (hs : s ∈ A7) : (5 : Fin 7) ∈ s ∧ (6 : Fin 7) ∈ s := by
  simp only [A7, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> decide

private lemma D_no_56 (s : Finset (Fin 7)) (hs : s ∈ U7.powersetCard 3) :
    (5 : Fin 7) ∉ s ∧ (6 : Fin 7) ∉ s := by
  rw [mem_powersetCard] at hs
  exact ⟨fun h => by have := hs.1 h; simp [U7] at this,
         fun h => by have := hs.1 h; simp [U7] at this⟩

private lemma Y_has_5_no_6 (s : Finset (Fin 7)) (hs : s ∈ (U7.powersetCard 2).image (insert 5)) :
    (5 : Fin 7) ∈ s ∧ (6 : Fin 7) ∉ s := by
  rw [mem_image] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [mem_powersetCard] at ht
  refine ⟨mem_insert_self _ _, fun h => ?_⟩
  rw [mem_insert] at h
  rcases h with h | h
  · exact absurd h (by decide)
  · have := ht.1 h; simp [U7] at this

private lemma Z_no_5_has_6 (s : Finset (Fin 7)) (hs : s ∈ (U7.powersetCard 2).image (insert 6)) :
    (5 : Fin 7) ∉ s ∧ (6 : Fin 7) ∈ s := by
  rw [mem_image] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [mem_powersetCard] at ht
  refine ⟨fun h => ?_, mem_insert_self _ _⟩
  rw [mem_insert] at h
  rcases h with h | h
  · exact absurd h (by decide)
  · have := ht.1 h; simp [U7] at this

private lemma P2_or32_lt : ∀ a ∈ P2Cands, ∀ b ∈ P2Cands, (a ||| 32) < (b ||| 32) → a < b := by decide
private lemma P2_or64_lt : ∀ a ∈ P2Cands, ∀ b ∈ P2Cands, (a ||| 64) < (b ||| 64) → a < b := by decide

private lemma h3_proof :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYc hZc _ hdeg hsub ⟨G, L, htf, hdisj, hhall, hcov⟩ _ ⟨hAc, h0n, _, h4n⟩
  have hAeq : A = A7 := by
    have hsubA : A ⊆ A7 := by
      intro s hs
      have hm := hA hs
      simp only [mem_image, mem_insert, mem_singleton] at hm
      obtain ⟨a, ha, rfl⟩ := hm
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact absurd hs h0n
      · simp [A7]
      · simp [A7]
      · simp [A7]
      · exact absurd hs h4n
    have hcardA7 : A7.card = 3 := by decide
    exact Finset.eq_of_subset_of_card_le hsubA (by omega)
  subst hAeq
  have hDc : D.card = 2 := by omega
  have hYc' : Y.card = 2 := by omega
  have hZc' : Z.card = 2 := by omega
  obtain ⟨D0, D1, hDne, hDeq⟩ := Finset.card_eq_two.mp hDc
  obtain ⟨Y0, Y1, hYne, hYeq⟩ := Finset.card_eq_two.mp hYc'
  obtain ⟨Z0, Z1, hZne, hZeq⟩ := Finset.card_eq_two.mp hZc'
  have hmask_inj : Function.Injective toMask7 := fun s t h => by
    rw [← ofMask7_toMask7 s, ← ofMask7_toMask7 t, h]
  have hDpair : ∃ D0 D1, D = {D0, D1} ∧ toMask7 D0 < toMask7 D1 := by
    rcases lt_or_gt_of_ne (fun h => hDne (hmask_inj h)) with h | h
    · exact ⟨D0, D1, hDeq, h⟩
    · exact ⟨D1, D0, by rw [hDeq, Finset.pair_comm], h⟩
  have hYpair : ∃ Y0 Y1, Y = {Y0, Y1} ∧ toMask7 Y0 < toMask7 Y1 := by
    rcases lt_or_gt_of_ne (fun h => hYne (hmask_inj h)) with h | h
    · exact ⟨Y0, Y1, hYeq, h⟩
    · exact ⟨Y1, Y0, by rw [hYeq, Finset.pair_comm], h⟩
  have hZpair : ∃ Z0 Z1, Z = {Z0, Z1} ∧ toMask7 Z0 < toMask7 Z1 := by
    rcases lt_or_gt_of_ne (fun h => hZne (hmask_inj h)) with h | h
    · exact ⟨Z0, Z1, hZeq, h⟩
    · exact ⟨Z1, Z0, by rw [hZeq, Finset.pair_comm], h⟩
  clear D0 D1 hDne hDeq Y0 Y1 hYne hYeq Z0 Z1 hZne hZeq
  obtain ⟨D0, D1, hDeq, hDlt⟩ := hDpair
  obtain ⟨Y0, Y1, hYeq, hYlt⟩ := hYpair
  obtain ⟨Z0, Z1, hZeq, hZlt⟩ := hZpair
  have hD0T : D0 ∈ A7 ∪ D ∪ Y ∪ Z := by simp [hDeq]
  have hD1T : D1 ∈ A7 ∪ D ∪ Y ∪ Z := by simp [hDeq]
  have hD0m : toMask7 D0 ∈ DCands := toMask7_D_mem D0 (hD (by simp [hDeq])) (by convert hsub D0 hD0T)
  have hD1m : toMask7 D1 ∈ DCands := toMask7_D_mem D1 (hD (by simp [hDeq])) (by convert hsub D1 hD1T)
  obtain ⟨y0, hy0m, hy0e⟩ := toMask7_Y_mem Y0 (hY (by simp [hYeq]))
  obtain ⟨y1, hy1m, hy1e⟩ := toMask7_Y_mem Y1 (hY (by simp [hYeq]))
  obtain ⟨z0, hz0m, hz0e⟩ := toMask7_Z_mem Z0 (hZ (by simp [hZeq]))
  obtain ⟨z1, hz1m, hz1e⟩ := toMask7_Z_mem Z1 (hZ (by simp [hZeq]))
  have hy_lt : y0 < y1 := P2_or32_lt y0 hy0m y1 hy1m (by rw [← hy0e, ← hy1e]; exact hYlt)
  have hz_lt : z0 < z1 := P2_or64_lt z0 hz0m z1 hz1m (by rw [← hz0e, ← hz1e]; exact hZlt)
  have hAD_disj : Disjoint A7 D := Finset.disjoint_left.mpr fun s ha hd => (D_no_56 s (hD hd)).1 (A7_has_56 s ha).1
  have hAY_disj : Disjoint A7 Y := Finset.disjoint_left.mpr fun s ha hy => (Y_has_5_no_6 s (hY hy)).2 (A7_has_56 s ha).2
  have hAZ_disj : Disjoint A7 Z := Finset.disjoint_left.mpr fun s ha hz => (Z_no_5_has_6 s (hZ hz)).1 (A7_has_56 s ha).1
  have hDY_disj : Disjoint D Y := Finset.disjoint_left.mpr fun s hd hy => (D_no_56 s (hD hd)).1 (Y_has_5_no_6 s (hY hy)).1
  have hDZ_disj : Disjoint D Z := Finset.disjoint_left.mpr fun s hd hz => (D_no_56 s (hD hd)).2 (Z_no_5_has_6 s (hZ hz)).2
  have hYZ_disj : Disjoint Y Z := Finset.disjoint_left.mpr fun s hy hz => (Y_has_5_no_6 s (hY hy)).2 (Z_no_5_has_6 s (hZ hz)).2
  have hdeg_split (a : Fin 5) :
      bitAt (toMask7 D0) a.val + bitAt (toMask7 D1) a.val +
      bitAt y0 a.val + bitAt y1 a.val + bitAt z0 a.val + bitAt z1 a.val =
      match a.val with | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 3 | _ => 4 := by
    let a7 : Fin 7 := ⟨a.val, by omega⟩
    have hda : (P7.filter (fun p => a7 ∈ p)).card +
        ((A7 ∪ D ∪ Y ∪ Z).filter (fun t => a7 ∈ t)).card = 5 := by
      convert hdeg a7 using 2
    have hTsplit : ((A7 ∪ D ∪ Y ∪ Z).filter (fun t => a7 ∈ t)).card =
        (A7.filter (fun t => a7 ∈ t)).card + (D.filter (fun t => a7 ∈ t)).card +
        (Y.filter (fun t => a7 ∈ t)).card + (Z.filter (fun t => a7 ∈ t)).card := by
      rw [Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAZ_disj, hDZ_disj⟩, hYZ_disj⟩)),
        Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.disjoint_union_left.mpr ⟨hAY_disj, hDY_disj⟩)),
        Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAD_disj)]
    have hpair_cnt (s0 s1 : Finset (Fin 7)) (hne : s0 ≠ s1) :
        (({s0, s1} : Finset (Finset (Fin 7))).filter (fun t => a7 ∈ t)).card =
          bitAt (toMask7 s0) a.val + bitAt (toMask7 s1) a.val := by
      have h0 : (if a7 ∈ s0 then 1 else 0) = bitAt (toMask7 s0) a.val := by
        simp [bitAt, mem_iff_testBit_toMask7, a7]
      have h1 : (if a7 ∈ s1 then 1 else 0) = bitAt (toMask7 s1) a.val := by
        simp [bitAt, mem_iff_testBit_toMask7, a7]
      rw [Finset.card_filter, Finset.sum_pair hne, h0, h1]
    have hDne' : D0 ≠ D1 := fun h => hDlt.ne (congrArg toMask7 h)
    have hYne' : Y0 ≠ Y1 := fun h => hYlt.ne (congrArg toMask7 h)
    have hZne' : Z0 ≠ Z1 := fun h => hZlt.ne (congrArg toMask7 h)
    have hDcnt : (D.filter (fun t => a7 ∈ t)).card = bitAt (toMask7 D0) a.val + bitAt (toMask7 D1) a.val := by
      rw [hDeq]; exact hpair_cnt D0 D1 hDne'
    have hYcnt : (Y.filter (fun t => a7 ∈ t)).card = bitAt y0 a.val + bitAt y1 a.val := by
      rw [hYeq, hpair_cnt Y0 Y1 hYne', hy0e, hy1e, bitAt_p2_or32 y0 hy0m a, bitAt_p2_or32 y1 hy1m a]
    have hZcnt : (Z.filter (fun t => a7 ∈ t)).card = bitAt z0 a.val + bitAt z1 a.val := by
      rw [hZeq, hpair_cnt Z0 Z1 hZne', hz0e, hz1e, bitAt_p2_or64 z0 hz0m a, bitAt_p2_or64 z1 hz1m a]
    have hPA : (P7.filter (fun p => a7 ∈ p)).card + (A7.filter (fun t => a7 ∈ t)).card =
        match a.val with | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 2 | _ => 1 := P_A_deg a
    have hsum : (match a.val with | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 2 | _ => 1) +
        (bitAt (toMask7 D0) a.val + bitAt (toMask7 D1) a.val +
         bitAt y0 a.val + bitAt y1 a.val + bitAt z0 a.val + bitAt z1 a.val) = 5 := by
      omega
    have hPA' : ∀ k < 5, (match k with | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 2 | _ => 1) +
        (match k with | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 3 | _ => 4) = 5 := by decide
    have := hPA' a.val a.isLt
    omega
  have hdegOk : degOk (toMask7 D0) (toMask7 D1) y0 y1 z0 z1 = true := by
    simp only [degOk, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨hdeg_split 0, hdeg_split 1⟩, hdeg_split 2⟩, hdeg_split 3⟩, hdeg_split 4⟩
  have hbase := ofMask7_base_mem
  have hsub_cfg : ∀ i : Fin 21, ∃ j : Fin 21, L j = cfgLabel (toMask7 D0) (toMask7 D1) y0 y1 z0 z1 i := by
    intro i
    apply hcov
    fin_cases i
    all_goals simp only [cfgLabel, cfgRow, baseRow]
    · rw [hbase.1]; exact mem_insert_self _ _
    · rw [hbase.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_left; exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
    · rw [hbase.2.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_left; exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
    · rw [hbase.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_left; exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
    · rw [hbase.2.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_left; exact mem_image.mpr ⟨3, mem_univ _, rfl⟩
    · rw [hbase.2.2.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_left; exact mem_image.mpr ⟨4, mem_univ _, rfl⟩
    · rw [hbase.2.2.2.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_left; exact mem_image.mpr ⟨5, mem_univ _, rfl⟩
    · rw [hbase.2.2.2.2.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_left; exact mem_image.mpr ⟨6, mem_univ _, rfl⟩
    · rw [hbase.2.2.2.2.2.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_right; simp
    · rw [hbase.2.2.2.2.2.2.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_right; simp
    · rw [hbase.2.2.2.2.2.2.2.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_right; simp
    · rw [hbase.2.2.2.2.2.2.2.2.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_left; apply mem_union_right; simp
    · rw [hbase.2.2.2.2.2.2.2.2.2.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_right; simp [A7]
    · rw [hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; apply mem_insert_of_mem; apply mem_union_right; simp [A7]
    · rw [hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; apply mem_insert_of_mem; apply mem_union_right; simp [A7]
    · rw [ofMask7_toMask7]; apply mem_insert_of_mem; apply mem_union_right; simp [hDeq]
    · rw [ofMask7_toMask7]; apply mem_insert_of_mem; apply mem_union_right; simp [hDeq]
    · rw [← hy0e, ofMask7_toMask7]; apply mem_insert_of_mem; apply mem_union_right; simp [hYeq]
    · rw [← hy1e, ofMask7_toMask7]; apply mem_insert_of_mem; apply mem_union_right; simp [hYeq]
    · rw [← hz0e, ofMask7_toMask7]; apply mem_insert_of_mem; apply mem_union_right; simp [hZeq]
    · rw [← hz1e, ofMask7_toMask7]; apply mem_insert_of_mem; apply mem_union_right; simp [hZeq]
  obtain ⟨G', hw'⟩ := witness_pullback ⟨htf, hdisj, hhall⟩
    (cfgRow_inj _ _ _ _ _ _ hD0m hD1m hDlt hy0m hy1m hy_lt hz0m hz1m hz_lt) hsub_cfg
  exact all_valid_cfg_impossible hD0m hD1m hDlt hy0m hy1m hy_lt hz0m hz1m hz_lt hdegOk hw'

end R38H3Proof

theorem OMA.solution :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 :=
  R38H3Proof.h3_proof
