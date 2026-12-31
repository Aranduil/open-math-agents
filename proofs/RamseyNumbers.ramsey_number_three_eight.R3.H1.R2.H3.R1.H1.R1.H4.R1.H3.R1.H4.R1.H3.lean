import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Kernel-checked pure-RUP LRAT refutation of H3 with full S4 Aut(P) lex symmetry breaking.
-/

open Finset SimpleGraph
open scoped Classical

namespace R38H4H3H4H3

abbrev Clause := List Nat

def negLit (l : Nat) : Nat := if l % 2 == 0 then l + 1 else l - 1

def litSat (ev : Nat → Bool) (l : Nat) : Bool :=
  ev (l / 2) == (l % 2 == 1)

def ClauseSat (ev : Nat → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, litSat ev l = true

theorem litSat_negLit (ev : Nat → Bool) (l : Nat) :
    litSat ev (negLit l) = !(litSat ev l) := by
  unfold litSat negLit
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    simp [h, h1, h2]
  · have h0 : l % 2 = 1 := by omega
    have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    simp [h0, h1, h2]

inductive OTree (α : Type) where
  | e : OTree α
  | v : α → OTree α
  | p : α → α → OTree α
  | q : α → α → α → OTree α
  | o8 : α → α → α → α → α → α → α → α → OTree α
  | n2 : OTree α → OTree α → OTree α
  | n3 : OTree α → OTree α → OTree α → OTree α
  | n : OTree α → OTree α → OTree α → OTree α → OTree α → OTree α → OTree α → OTree α → OTree α

def oget {α : Type} (d : α) : OTree α → Nat → α
  | .e, _ => d
  | .v x, k => match k with | 0 => x | _ => d
  | .p x0 x1, k => match k with | 0 => x0 | 1 => x1 | _ => d
  | .q x0 x1 x2, k => match k with | 0 => x0 | 1 => x1 | 2 => x2 | _ => d
  | .o8 x0 x1 x2 x3 x4 x5 x6 x7, k =>
      match k with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
      | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | _ => d
  | .n2 c0 c1, k =>
      let q := k / 8
      match k % 8 with
      | 0 => oget d c0 q
      | 1 => oget d c1 q
      | _ => d
  | .n3 c0 c1 c2, k =>
      let q := k / 8
      match k % 8 with
      | 0 => oget d c0 q
      | 1 => oget d c1 q
      | 2 => oget d c2 q
      | _ => d
  | .n c0 c1 c2 c3 c4 c5 c6 c7, k =>
      let q := k / 8
      match k % 8 with
      | 0 => oget d c0 q
      | 1 => oget d c1 q
      | 2 => oget d c2 q
      | 3 => oget d c3 q
      | 4 => oget d c4 q
      | 5 => oget d c5 q
      | 6 => oget d c6 q
      | _ => oget d c7 q

def memLit (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memLit x ys

theorem memLit_iff (x : Nat) (l : List Nat) : memLit x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memLit]
  | cons y ys ih =>
      simp only [memLit, List.mem_cons]
      by_cases h : x = y
      · simp [h]
      · simp [h, ih]

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memLit x xs) && nodupNat xs

theorem nodupNat_sound (l : List Nat) (h : nodupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
      intro hx
      have := (memLit_iff x xs).mpr hx
      rw [h.1] at this
      cases this

def hasBit (m k : Nat) : Bool := (m >>> k) % 2 == 1

theorem hasBit_iff_testBit (m k : Nat) : hasBit m k = m.testBit k := by
  unfold hasBit
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (m >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (m >>> k) % 2 with
  | zero => simp
  | succ n =>
      have hn : n = 0 := by omega
      subst hn; simp

theorem hasBit_or_elim (m k x : Nat) (h : hasBit (m ||| k) x = true) :
    hasBit m x = true ∨ hasBit k x = true := by
  rw [hasBit_iff_testBit, Nat.testBit_or, Bool.or_eq_true, ← hasBit_iff_testBit, ← hasBit_iff_testBit] at h
  exact h

theorem hasBit_one_shiftLeft (l x : Nat) (h : hasBit (1 <<< l) x = true) : x = l := by
  rw [hasBit_iff_testBit, Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (1 : Nat).testBit (x - l) = true := h.2
  by_cases hsub : x - l = 0
  · omega
  · have : (1 : Nat).testBit (x - l) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ≤ 2 ^ (x - l) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (x - l) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv : 1 / 2 ^ (x - l) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    rw [this] at h1
    cases h1

def clauseMask : Clause → Nat
  | [] => 0
  | l :: ls => (1 <<< l) ||| clauseMask ls

theorem hasBit_clauseMask (c : Clause) (x : Nat) (h : hasBit (clauseMask c) x = true) : x ∈ c := by
  induction c with
  | nil => simp [clauseMask, hasBit] at h
  | cons l ls ih =>
      simp only [clauseMask] at h
      rcases hasBit_or_elim (1 <<< l) (clauseMask ls) x h with h1 | h2
      · rw [hasBit_one_shiftLeft l x h1]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem l (ih h2)

def scanClause (known : Nat) : Clause → Option Nat → Option (Option Nat)
  | [], acc => some acc
  | l :: ls, acc =>
      if hasBit known l then
        scanClause known ls acc
      else match acc with
        | none => scanClause known ls (some l)
        | some _ => none

theorem scanClause_some_eq (known : Nat) (l : Nat) :
    ∀ (ls : Clause) (r : Option Nat), scanClause known ls (some l) = some r → r = some l := by
  intro ls
  induction ls with
  | nil => intro r h; simp [scanClause] at h; exact h.symm
  | cons y ys ih =>
      intro r h
      simp only [scanClause] at h
      by_cases hy : hasBit known y = true
      · simp only [hy, ↓reduceIte] at h
        exact ih r h
      · have hyf : hasBit known y = false := Bool.eq_false_iff.mpr hy
        simp only [hyf, Bool.false_eq_true, ↓reduceIte] at h
        cases h

theorem scanClause_some_all_false (ev : Nat → Bool) (known : Nat)
    (hk : ∀ x, hasBit known x = true → litSat ev x = false) (u : Nat) :
    ∀ (ls : Clause) (r : Option Nat),
      scanClause known ls (some u) = some r → ∀ x ∈ ls, litSat ev x = false := by
  intro ls
  induction ls with
  | nil => intro _ _ _ hx; cases hx
  | cons y ys ih =>
      intro r h x hx
      simp only [scanClause] at h
      by_cases hy : hasBit known y = true
      · simp only [hy, ↓reduceIte] at h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hk x hy
        · exact ih r h x hx'
      · have hyf : hasBit known y = false := Bool.eq_false_iff.mpr hy
        simp only [hyf, Bool.false_eq_true, ↓reduceIte] at h
        cases h

theorem scanClause_none_sound (ev : Nat → Bool) (known : Nat)
    (hk : ∀ x, hasBit known x = true → litSat ev x = false) :
    ∀ (c : Clause),
      match scanClause known c none with
      | some none => ∀ l ∈ c, litSat ev l = false
      | some (some u) => ∀ l ∈ c, l ≠ u → litSat ev l = false
      | none => True := by
  intro c
  induction c with
  | nil => simp [scanClause]
  | cons l ls ih =>
      simp only [scanClause]
      by_cases hm : hasBit known l = true
      · simp only [hm, ↓reduceIte]
        have hl : litSat ev l = false := hk l hm
        cases hsc : scanClause known ls none with
        | none => trivial
        | some r =>
            rw [hsc] at ih
            cases r with
            | none =>
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hl
                · exact ih x hx'
            | some u =>
                intro x hx hne
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hl
                · exact ih x hx' hne
      · have hmf : hasBit known l = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        cases hsc : scanClause known ls (some l) with
        | none => trivial
        | some r =>
            have hreq : r = some l := scanClause_some_eq known l ls r hsc
            subst hreq
            intro x hx hne
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact absurd rfl hne
            · exact scanClause_some_all_false ev known hk l ls (some l) hsc x hx'

def checkHints (db : OTree Clause) (limit : Nat) (known : Nat) : List Nat → Bool
  | [] => false
  | h :: hs =>
      if h < limit then
        match scanClause known (oget [] db h) none with
        | some none => true
        | some (some u) => checkHints db limit (known ||| (1 <<< negLit u)) hs
        | none => false
      else false

theorem checkHints_sound (ev : Nat → Bool) (db : OTree Clause) (limit : Nat)
    (hdb : ∀ j < limit, ClauseSat ev (oget [] db j)) :
    ∀ (hints : List Nat) (known : Nat),
      (∀ x, hasBit known x = true → litSat ev x = false) →
      checkHints db limit known hints = true → False := by
  intro hints
  induction hints with
  | nil => intro _ _ h; cases h
  | cons h hs ih =>
      intro known hk hchk
      simp only [checkHints] at hchk
      by_cases hlt : h < limit
      · simp only [hlt, ↓reduceIte] at hchk
        have hsat := hdb h hlt
        have hsc := scanClause_none_sound ev known hk (oget [] db h)
        cases hm : scanClause known (oget [] db h) none with
        | none => rw [hm] at hchk; cases hchk
        | some r =>
            rw [hm] at hchk hsc
            cases r with
            | none =>
                obtain ⟨l, hl, hlt'⟩ := hsat
                have hlf := hsc l hl
                rw [hlf] at hlt'; cases hlt'
            | some u =>
                have hu : litSat ev u = true := by
                  obtain ⟨l, hl, hlt'⟩ := hsat
                  by_cases heq : l = u
                  · exact heq ▸ hlt'
                  · have hlf := hsc l hl heq
                    rw [hlf] at hlt'; cases hlt'
                refine ih (known ||| (1 <<< negLit u)) ?_ hchk
                intro x hx
                rcases hasBit_or_elim known (1 <<< negLit u) x hx with hx1 | hx2
                · exact hk x hx1
                · rw [hasBit_one_shiftLeft (negLit u) x hx2, litSat_negLit, hu]; rfl
      · simp only [hlt, ↓reduceIte] at hchk; cases hchk

def checkStep (db : OTree Clause) (id : Nat) (hints : List Nat) : Bool :=
  checkHints db id (clauseMask (oget [] db id)) hints

theorem checkStep_sound (ev : Nat → Bool) (db : OTree Clause) (id : Nat) (hints : List Nat)
    (hdb : ∀ j < id, ClauseSat ev (oget [] db j))
    (hchk : checkStep db id hints = true) :
    ClauseSat ev (oget [] db id) := by
  by_contra hns
  apply checkHints_sound ev db id hdb hints (clauseMask (oget [] db id)) _ hchk
  intro x hx
  have hmem : x ∈ oget [] db id := hasBit_clauseMask (oget [] db id) x hx
  cases h : litSat ev x
  · rfl
  · exact absurd ⟨x, hmem, h⟩ hns

def checkLearnList (db : OTree Clause) : Nat → List (List Nat) → Bool
  | _, [] => true
  | i, hs :: rest => checkStep db i hs && checkLearnList db (i + 1) rest

theorem checkLearnList_sound (ev : Nat → Bool) (db : OTree Clause) :
    ∀ (steps : List (List Nat)) (start : Nat),
      (∀ j < start, ClauseSat ev (oget [] db j)) →
      checkLearnList db start steps = true →
      ∀ j < start + steps.length, ClauseSat ev (oget [] db j) := by
  intro steps
  induction steps with
  | nil => intro start hprev _ j hj; simpa using hprev j hj
  | cons hs rest ih =>
      intro start hprev hchk
      simp only [checkLearnList, Bool.and_eq_true] at hchk
      have hcur : ClauseSat ev (oget [] db start) :=
        checkStep_sound ev db start hs hprev hchk.1
      have hnext : ∀ j < start + 1, ClauseSat ev (oget [] db j) := by
        intro j hj
        by_cases heq : j = start
        · exact heq ▸ hcur
        · exact hprev j (by omega)
      have hres := ih (start + 1) hnext hchk.2
      intro j hj
      exact hres j (by simp only [List.length_cons] at hj; omega)

def Pset : Finset (Finset (Fin 7)) := {{0,1},{0,6},{2,6},{3,6},{4,6},{5,6}}

def decode7 (m : Nat) : Finset (Fin 7) :=
  univ.filter (fun a : Fin 7 => (m >>> a.val) % 2 = 1)

def bitSet (m a : Nat) : Bool := (m >>> a) % 2 == 1

def pop7 (m : Nat) : Nat :=
  (if m % 2 == 1 then 1 else 0) +
  (if (m / 2) % 2 == 1 then 1 else 0) +
  (if (m / 4) % 2 == 1 then 1 else 0) +
  (if (m / 8) % 2 == 1 then 1 else 0) +
  (if (m / 16) % 2 == 1 then 1 else 0) +
  (if (m / 32) % 2 == 1 then 1 else 0) +
  (if (m / 64) % 2 == 1 then 1 else 0)

theorem card_decode7 : ∀ m : Fin 128, (decode7 m.val).card = pop7 m.val := by
  decide +kernel

theorem mem_decode7 (m : Nat) (a : Fin 7) : a ∈ decode7 m ↔ bitSet m a.val = true := by
  simp [decode7, bitSet]

def nodeMask : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 3
  | 7 => 65
  | 8 => 68
  | 9 => 72
  | 10 => 80
  | 11 => 96
  | 12 => 67
  | 13 => 97
  | 14 => 81
  | 15 => 73
  | 16 => 69
  | 17 => 98
  | 18 => 82
  | 19 => 74
  | 20 => 70
  | 21 => 112
  | 22 => 104
  | 23 => 88
  | 24 => 100
  | 25 => 84
  | 26 => 76
  | 27 => 56
  | 28 => 52
  | 29 => 50
  | 30 => 49
  | 31 => 44
  | 32 => 42
  | 33 => 41
  | 34 => 38
  | 35 => 37
  | 36 => 35
  | 37 => 28
  | 38 => 26
  | 39 => 25
  | 40 => 22
  | 41 => 21
  | 42 => 19
  | 43 => 14
  | 44 => 13
  | 45 => 11
  | 46 => 7
  | _ => 0

def nodeSet (u : Fin 47) : Finset (Fin 7) := decode7 (nodeMask u.val)
def candTriple (i : Fin 35) : Finset (Fin 7) := decode7 (nodeMask (12 + i.val))
def tMask (i : Nat) : Nat := nodeMask (12 + i)

def targetDeg : Nat → Nat
  | 0 => 3
  | 1 => 4
  | 2 => 4
  | 3 => 4
  | 4 => 4
  | 5 => 4
  | 6 => 1
  | _ => 0

def aut7Fun (g : Fin 24) : Fin 7 → Fin 7 :=
  match g.val with
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 5, 4, 6]
  | 2 => ![0, 1, 2, 4, 3, 5, 6]
  | 3 => ![0, 1, 2, 4, 5, 3, 6]
  | 4 => ![0, 1, 2, 5, 3, 4, 6]
  | 5 => ![0, 1, 2, 5, 4, 3, 6]
  | 6 => ![0, 1, 3, 2, 4, 5, 6]
  | 7 => ![0, 1, 3, 2, 5, 4, 6]
  | 8 => ![0, 1, 3, 4, 2, 5, 6]
  | 9 => ![0, 1, 3, 4, 5, 2, 6]
  | 10 => ![0, 1, 3, 5, 2, 4, 6]
  | 11 => ![0, 1, 3, 5, 4, 2, 6]
  | 12 => ![0, 1, 4, 2, 3, 5, 6]
  | 13 => ![0, 1, 4, 2, 5, 3, 6]
  | 14 => ![0, 1, 4, 3, 2, 5, 6]
  | 15 => ![0, 1, 4, 3, 5, 2, 6]
  | 16 => ![0, 1, 4, 5, 2, 3, 6]
  | 17 => ![0, 1, 4, 5, 3, 2, 6]
  | 18 => ![0, 1, 5, 2, 3, 4, 6]
  | 19 => ![0, 1, 5, 2, 4, 3, 6]
  | 20 => ![0, 1, 5, 3, 2, 4, 6]
  | 21 => ![0, 1, 5, 3, 4, 2, 6]
  | 22 => ![0, 1, 5, 4, 2, 3, 6]
  | 23 => ![0, 1, 5, 4, 3, 2, 6]
  | _ => id

def aut7Inv (g : Fin 24) : Fin 24 :=
  match g.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨6, by decide⟩
  | 7 => ⟨7, by decide⟩
  | 8 => ⟨12, by decide⟩
  | 9 => ⟨18, by decide⟩
  | 10 => ⟨13, by decide⟩
  | 11 => ⟨19, by decide⟩
  | 12 => ⟨8, by decide⟩
  | 13 => ⟨10, by decide⟩
  | 14 => ⟨14, by decide⟩
  | 15 => ⟨20, by decide⟩
  | 16 => ⟨16, by decide⟩
  | 17 => ⟨22, by decide⟩
  | 18 => ⟨9, by decide⟩
  | 19 => ⟨11, by decide⟩
  | 20 => ⟨15, by decide⟩
  | 21 => ⟨21, by decide⟩
  | 22 => ⟨17, by decide⟩
  | 23 => ⟨23, by decide⟩
  | _ => ⟨0, by decide⟩

theorem aut7_left_inv : ∀ g : Fin 24, ∀ x : Fin 7, aut7Fun (aut7Inv g) (aut7Fun g x) = x := by
  decide +kernel

theorem aut7_right_inv : ∀ g : Fin 24, ∀ x : Fin 7, aut7Fun g (aut7Fun (aut7Inv g) x) = x := by
  decide +kernel

theorem aut7Inv_inv : ∀ g : Fin 24, aut7Inv (aut7Inv g) = g := by
  decide +kernel

theorem aut7_fixes_6 : ∀ g : Fin 24, aut7Fun g 6 = 6 := by
  decide +kernel

def aut7Perm (g : Fin 24) : Equiv.Perm (Fin 7) :=
  ⟨aut7Fun g, aut7Fun (aut7Inv g), aut7_left_inv g, aut7_right_inv g⟩

def aut35Tree : OTree Nat :=
  .n (.n (.n (.q 0 0 0) (.q 0 0 0) (.q 0 0 0) (.q 0 0 0) (.q 0 0 0) (.q 0 0 0) (.q 0 0 0) (.q 0 0 0)) (.n (.q 8 7 6) (.q 8 7 6) (.q 8 7 5) (.q 8 7 5) (.q 8 6 5) (.q 8 6 5) (.q 7 6 5) (.q 7 6 5)) (.n (.q 16 19 25) (.q 16 19 25) (.q 19 25 15) (.q 19 25 15) (.q 25 15 16) (.q 25 15 16) (.q 15 16 19) (.q 15 16 19)) (.n (.q 24 24 33) (.q 30 34 34) (.q 24 30 30) (.q 33 34 33) (.q 30 24 30) (.q 33 33 34) (.q 24 24 33) (.q 30 34 34)) (.n (.q 32 27 18) (.q 32 27 18) (.q 29 21 23) (.q 29 21 23) (.q 23 29 21) (.q 23 29 21) (.q 32 27 18) (.q 32 27 18)) .e .e .e) (.n (.n (.q 1 1 3) (.q 2 4 4) (.q 1 2 2) (.q 3 4 3) (.q 2 1 2) (.q 3 3 4) (.q 1 1 3) (.q 2 4 4)) (.n (.q 9 12 14) (.q 9 12 14) (.q 10 13 11) (.q 10 13 11) (.q 11 10 13) (.q 11 10 13) (.q 9 12 14) (.q 9 12 14)) (.n (.q 17 22 31) (.q 17 22 31) (.q 20 28 26) (.q 20 28 26) (.q 26 20 28) (.q 26 20 28) (.q 17 22 31) (.q 17 22 31)) (.n (.q 25 25 16) (.q 19 15 15) (.q 25 19 19) (.q 16 15 16) (.q 19 25 19) (.q 16 16 15) (.q 25 25 16) (.q 19 15 15)) (.n (.q 33 30 24) (.q 33 30 24) (.q 30 24 34) (.q 30 24 34) (.q 24 34 33) (.q 24 34 33) (.q 34 33 30) (.q 34 33 30)) .e .e .e) (.n (.n (.q 2 4 4) (.q 1 1 3) (.q 3 4 3) (.q 1 2 2) (.q 3 3 4) (.q 2 1 2) (.q 2 4 4) (.q 1 1 3)) (.n (.q 10 9 10) (.q 11 13 12) (.q 9 9 13) (.q 11 12 14) (.q 9 12 11) (.q 10 14 14) (.q 12 10 11) (.q 13 14 13)) (.n (.q 18 23 32) (.q 18 23 32) (.q 21 29 27) (.q 21 29 27) (.q 27 21 29) (.q 27 21 29) (.q 18 23 32) (.q 18 23 32)) (.n (.q 26 28 22) (.q 20 17 20) (.q 26 22 31) (.q 17 17 28) (.q 20 31 31) (.q 17 22 26) (.q 28 31 28) (.q 22 20 26)) (.n (.q 34 33 30) (.q 34 33 30) (.q 34 33 24) (.q 34 33 24) (.q 34 30 24) (.q 34 30 24) (.q 33 30 24) (.q 33 30 24)) .e .e .e) (.n (.n (.q 3 2 1) (.q 3 2 1) (.q 2 1 4) (.q 2 1 4) (.q 1 4 3) (.q 1 4 3) (.q 4 3 2) (.q 4 3 2)) (.n (.q 11 13 12) (.q 10 9 10) (.q 11 12 14) (.q 9 9 13) (.q 10 14 14) (.q 9 12 11) (.q 13 14 13) (.q 12 10 11)) (.n (.q 19 15 15) (.q 25 25 16) (.q 16 15 16) (.q 25 19 19) (.q 16 16 15) (.q 19 25 19) (.q 19 15 15) (.q 25 25 16)) (.n (.q 27 29 23) (.q 21 18 21) (.q 27 23 32) (.q 18 18 29) (.q 21 32 32) (.q 18 23 27) (.q 29 32 29) (.q 23 21 27)) .e .e .e .e) (.n (.n (.q 4 3 2) (.q 4 3 2) (.q 4 3 1) (.q 4 3 1) (.q 4 2 1) (.q 4 2 1) (.q 3 2 1) (.q 3 2 1)) (.n (.q 12 10 11) (.q 13 14 13) (.q 12 11 9) (.q 14 14 10) (.q 13 9 9) (.q 14 11 12) (.q 10 9 10) (.q 11 13 12)) (.n (.q 20 17 20) (.q 26 28 22) (.q 17 17 28) (.q 26 22 31) (.q 17 22 26) (.q 20 31 31) (.q 22 20 26) (.q 28 31 28)) (.n (.q 28 31 28) (.q 22 20 26) (.q 31 31 20) (.q 22 26 17) (.q 31 26 22) (.q 28 17 17) (.q 26 28 22) (.q 20 17 20)) .e .e .e .e) (.n (.n (.q 5 5 7) (.q 6 8 8) (.q 5 6 6) (.q 7 8 7) (.q 6 5 6) (.q 7 7 8) (.q 5 5 7) (.q 6 8 8)) (.n (.q 13 14 13) (.q 12 10 11) (.q 14 14 10) (.q 12 11 9) (.q 14 11 12) (.q 13 9 9) (.q 11 13 12) (.q 10 9 10)) (.n (.q 21 18 21) (.q 27 29 23) (.q 18 18 29) (.q 27 23 32) (.q 18 23 27) (.q 21 32 32) (.q 23 21 27) (.q 29 32 29)) (.n (.q 29 32 29) (.q 23 21 27) (.q 32 32 21) (.q 23 27 18) (.q 32 27 23) (.q 29 18 18) (.q 27 29 23) (.q 21 18 21)) .e .e .e .e) (.n (.n (.q 6 8 8) (.q 5 5 7) (.q 7 8 7) (.q 5 6 6) (.q 7 7 8) (.q 6 5 6) (.q 6 8 8) (.q 5 5 7)) (.n (.q 14 11 9) (.q 14 11 9) (.q 13 10 12) (.q 13 10 12) (.q 12 13 10) (.q 12 13 10) (.q 14 11 9) (.q 14 11 9)) (.n (.q 22 20 26) (.q 28 31 28) (.q 22 26 17) (.q 31 31 20) (.q 28 17 17) (.q 31 26 22) (.q 20 17 20) (.q 26 28 22)) (.n (.q 30 34 34) (.q 24 24 33) (.q 33 34 33) (.q 24 30 30) (.q 33 33 34) (.q 30 24 30) (.q 30 34 34) (.q 24 24 33)) .e .e .e .e) (.n (.n (.q 7 6 5) (.q 7 6 5) (.q 6 5 8) (.q 6 5 8) (.q 5 8 7) (.q 5 8 7) (.q 8 7 6) (.q 8 7 6)) (.n (.q 15 16 19) (.q 15 16 19) (.q 15 16 25) (.q 15 16 25) (.q 15 19 25) (.q 15 19 25) (.q 16 19 25) (.q 16 19 25)) (.n (.q 23 21 27) (.q 29 32 29) (.q 23 27 18) (.q 32 32 21) (.q 29 18 18) (.q 32 27 23) (.q 21 18 21) (.q 27 29 23)) (.n (.q 31 26 17) (.q 31 26 17) (.q 28 20 22) (.q 28 20 22) (.q 22 28 20) (.q 22 28 20) (.q 31 26 17) (.q 31 26 17)) .e .e .e .e)

def aut35 (g i : Nat) : Nat := oget 0 aut35Tree (g * 64 + i)

theorem aut35_lt : ∀ (g : Fin 24) (i : Fin 35), aut35 g.val i.val < 35 := by
  decide +kernel

def aut35Fin (g : Fin 24) (i : Fin 35) : Fin 35 :=
  ⟨aut35 g.val i.val, aut35_lt g i⟩

theorem aut35_bit : ∀ (g : Fin 24) (i : Fin 35) (a : Fin 7),
    bitSet (tMask i.val) (aut7Fun (aut7Inv g) a).val = bitSet (tMask (aut35 g.val i.val)) a.val := by
  decide +kernel

theorem aut35_spec (g : Fin 24) (i : Fin 35) :
    (candTriple i).map (aut7Perm g).toEmbedding = candTriple (aut35Fin g i) := by
  ext a
  simp only [candTriple, Finset.mem_map_equiv, mem_decode7]
  change bitSet (tMask i.val) (aut7Fun (aut7Inv g) a).val = true ↔ bitSet (tMask (aut35 g.val i.val)) a.val = true
  rw [aut35_bit g i a]

theorem aut7_preserves_P : ∀ g : Fin 24,
    Pset.image (fun p => p.map (aut7Perm g).toEmbedding) = Pset := by
  decide +kernel

theorem nodeMask_lt_128 : ∀ u : Fin 47, nodeMask u.val < 128 := by
  decide +kernel

theorem nodeSet_inj : Function.Injective nodeSet := by
  decide +kernel

theorem candTriple_inj : Function.Injective candTriple := by
  decide +kernel

theorem nodeSet_card_bounds : ∀ u : Fin 47, 1 ≤ (nodeSet u).card ∧ (nodeSet u).card ≤ 3 := by
  decide +kernel

theorem nodeSet_disjoint_iff : ∀ u v : Fin 47,
    Disjoint (nodeSet u) (nodeSet v) ↔ (nodeMask u.val &&& nodeMask v.val) = 0 := by
  decide +kernel

theorem nodeSet_base_mem : ∀ u : Fin 47, u.val < 12 →
    nodeSet u ∈ (((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset := by
  decide +kernel

theorem P_deg_eq : ∀ a : Fin 7,
    (Pset.filter (fun p => a ∈ p)).card + targetDeg a.val = if a = 6 then 6 else 5 := by
  decide +kernel

theorem incCount_spec : ∀ a : Fin 7,
    ((univ : Finset (Fin 35)).filter (fun i => a ∈ candTriple i)).card = 15 := by
  decide +kernel

theorem valid_triple_mem_cand : ∀ t : Finset (Fin 7),
    t.card = 3 → ∃ i : Fin 35, candTriple i = t := by
  decide +kernel

def edgeEndpointsNat : Nat → Fin 47 × Fin 47
  | 0 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 2 => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 3 => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 4 => (⟨0, by decide⟩, ⟨5, by decide⟩)
  | 5 => (⟨0, by decide⟩, ⟨8, by decide⟩)
  | 6 => (⟨0, by decide⟩, ⟨9, by decide⟩)
  | 7 => (⟨0, by decide⟩, ⟨10, by decide⟩)
  | 8 => (⟨0, by decide⟩, ⟨11, by decide⟩)
  | 9 => (⟨0, by decide⟩, ⟨17, by decide⟩)
  | 10 => (⟨0, by decide⟩, ⟨18, by decide⟩)
  | 11 => (⟨0, by decide⟩, ⟨19, by decide⟩)
  | 12 => (⟨0, by decide⟩, ⟨20, by decide⟩)
  | 13 => (⟨0, by decide⟩, ⟨21, by decide⟩)
  | 14 => (⟨0, by decide⟩, ⟨22, by decide⟩)
  | 15 => (⟨0, by decide⟩, ⟨23, by decide⟩)
  | 16 => (⟨0, by decide⟩, ⟨24, by decide⟩)
  | 17 => (⟨0, by decide⟩, ⟨25, by decide⟩)
  | 18 => (⟨0, by decide⟩, ⟨26, by decide⟩)
  | 19 => (⟨0, by decide⟩, ⟨27, by decide⟩)
  | 20 => (⟨0, by decide⟩, ⟨28, by decide⟩)
  | 21 => (⟨0, by decide⟩, ⟨29, by decide⟩)
  | 22 => (⟨0, by decide⟩, ⟨31, by decide⟩)
  | 23 => (⟨0, by decide⟩, ⟨32, by decide⟩)
  | 24 => (⟨0, by decide⟩, ⟨34, by decide⟩)
  | 25 => (⟨0, by decide⟩, ⟨37, by decide⟩)
  | 26 => (⟨0, by decide⟩, ⟨38, by decide⟩)
  | 27 => (⟨0, by decide⟩, ⟨40, by decide⟩)
  | 28 => (⟨0, by decide⟩, ⟨43, by decide⟩)
  | 29 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 30 => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | 31 => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | 32 => (⟨1, by decide⟩, ⟨5, by decide⟩)
  | 33 => (⟨1, by decide⟩, ⟨7, by decide⟩)
  | 34 => (⟨1, by decide⟩, ⟨8, by decide⟩)
  | 35 => (⟨1, by decide⟩, ⟨9, by decide⟩)
  | 36 => (⟨1, by decide⟩, ⟨10, by decide⟩)
  | 37 => (⟨1, by decide⟩, ⟨11, by decide⟩)
  | 38 => (⟨1, by decide⟩, ⟨13, by decide⟩)
  | 39 => (⟨1, by decide⟩, ⟨14, by decide⟩)
  | 40 => (⟨1, by decide⟩, ⟨15, by decide⟩)
  | 41 => (⟨1, by decide⟩, ⟨16, by decide⟩)
  | 42 => (⟨1, by decide⟩, ⟨21, by decide⟩)
  | 43 => (⟨1, by decide⟩, ⟨22, by decide⟩)
  | 44 => (⟨1, by decide⟩, ⟨23, by decide⟩)
  | 45 => (⟨1, by decide⟩, ⟨24, by decide⟩)
  | 46 => (⟨1, by decide⟩, ⟨25, by decide⟩)
  | 47 => (⟨1, by decide⟩, ⟨26, by decide⟩)
  | 48 => (⟨1, by decide⟩, ⟨27, by decide⟩)
  | 49 => (⟨1, by decide⟩, ⟨28, by decide⟩)
  | 50 => (⟨1, by decide⟩, ⟨30, by decide⟩)
  | 51 => (⟨1, by decide⟩, ⟨31, by decide⟩)
  | 52 => (⟨1, by decide⟩, ⟨33, by decide⟩)
  | 53 => (⟨1, by decide⟩, ⟨35, by decide⟩)
  | 54 => (⟨1, by decide⟩, ⟨37, by decide⟩)
  | 55 => (⟨1, by decide⟩, ⟨39, by decide⟩)
  | 56 => (⟨1, by decide⟩, ⟨41, by decide⟩)
  | 57 => (⟨1, by decide⟩, ⟨44, by decide⟩)
  | 58 => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | 59 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 60 => (⟨2, by decide⟩, ⟨5, by decide⟩)
  | 61 => (⟨2, by decide⟩, ⟨6, by decide⟩)
  | 62 => (⟨2, by decide⟩, ⟨7, by decide⟩)
  | 63 => (⟨2, by decide⟩, ⟨9, by decide⟩)
  | 64 => (⟨2, by decide⟩, ⟨10, by decide⟩)
  | 65 => (⟨2, by decide⟩, ⟨11, by decide⟩)
  | 66 => (⟨2, by decide⟩, ⟨12, by decide⟩)
  | 67 => (⟨2, by decide⟩, ⟨13, by decide⟩)
  | 68 => (⟨2, by decide⟩, ⟨14, by decide⟩)
  | 69 => (⟨2, by decide⟩, ⟨15, by decide⟩)
  | 70 => (⟨2, by decide⟩, ⟨17, by decide⟩)
  | 71 => (⟨2, by decide⟩, ⟨18, by decide⟩)
  | 72 => (⟨2, by decide⟩, ⟨19, by decide⟩)
  | 73 => (⟨2, by decide⟩, ⟨21, by decide⟩)
  | 74 => (⟨2, by decide⟩, ⟨22, by decide⟩)
  | 75 => (⟨2, by decide⟩, ⟨23, by decide⟩)
  | 76 => (⟨2, by decide⟩, ⟨27, by decide⟩)
  | 77 => (⟨2, by decide⟩, ⟨29, by decide⟩)
  | 78 => (⟨2, by decide⟩, ⟨30, by decide⟩)
  | 79 => (⟨2, by decide⟩, ⟨32, by decide⟩)
  | 80 => (⟨2, by decide⟩, ⟨33, by decide⟩)
  | 81 => (⟨2, by decide⟩, ⟨36, by decide⟩)
  | 82 => (⟨2, by decide⟩, ⟨38, by decide⟩)
  | 83 => (⟨2, by decide⟩, ⟨39, by decide⟩)
  | 84 => (⟨2, by decide⟩, ⟨42, by decide⟩)
  | 85 => (⟨2, by decide⟩, ⟨45, by decide⟩)
  | 86 => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | 87 => (⟨3, by decide⟩, ⟨5, by decide⟩)
  | 88 => (⟨3, by decide⟩, ⟨6, by decide⟩)
  | 89 => (⟨3, by decide⟩, ⟨7, by decide⟩)
  | 90 => (⟨3, by decide⟩, ⟨8, by decide⟩)
  | 91 => (⟨3, by decide⟩, ⟨10, by decide⟩)
  | 92 => (⟨3, by decide⟩, ⟨11, by decide⟩)
  | 93 => (⟨3, by decide⟩, ⟨12, by decide⟩)
  | 94 => (⟨3, by decide⟩, ⟨13, by decide⟩)
  | 95 => (⟨3, by decide⟩, ⟨14, by decide⟩)
  | 96 => (⟨3, by decide⟩, ⟨16, by decide⟩)
  | 97 => (⟨3, by decide⟩, ⟨17, by decide⟩)
  | 98 => (⟨3, by decide⟩, ⟨18, by decide⟩)
  | 99 => (⟨3, by decide⟩, ⟨20, by decide⟩)
  | 100 => (⟨3, by decide⟩, ⟨21, by decide⟩)
  | 101 => (⟨3, by decide⟩, ⟨24, by decide⟩)
  | 102 => (⟨3, by decide⟩, ⟨25, by decide⟩)
  | 103 => (⟨3, by decide⟩, ⟨28, by decide⟩)
  | 104 => (⟨3, by decide⟩, ⟨29, by decide⟩)
  | 105 => (⟨3, by decide⟩, ⟨30, by decide⟩)
  | 106 => (⟨3, by decide⟩, ⟨34, by decide⟩)
  | 107 => (⟨3, by decide⟩, ⟨35, by decide⟩)
  | 108 => (⟨3, by decide⟩, ⟨36, by decide⟩)
  | 109 => (⟨3, by decide⟩, ⟨40, by decide⟩)
  | 110 => (⟨3, by decide⟩, ⟨41, by decide⟩)
  | 111 => (⟨3, by decide⟩, ⟨42, by decide⟩)
  | 112 => (⟨3, by decide⟩, ⟨46, by decide⟩)
  | 113 => (⟨4, by decide⟩, ⟨5, by decide⟩)
  | 114 => (⟨4, by decide⟩, ⟨6, by decide⟩)
  | 115 => (⟨4, by decide⟩, ⟨7, by decide⟩)
  | 116 => (⟨4, by decide⟩, ⟨8, by decide⟩)
  | 117 => (⟨4, by decide⟩, ⟨9, by decide⟩)
  | 118 => (⟨4, by decide⟩, ⟨11, by decide⟩)
  | 119 => (⟨4, by decide⟩, ⟨12, by decide⟩)
  | 120 => (⟨4, by decide⟩, ⟨13, by decide⟩)
  | 121 => (⟨4, by decide⟩, ⟨15, by decide⟩)
  | 122 => (⟨4, by decide⟩, ⟨16, by decide⟩)
  | 123 => (⟨4, by decide⟩, ⟨17, by decide⟩)
  | 124 => (⟨4, by decide⟩, ⟨19, by decide⟩)
  | 125 => (⟨4, by decide⟩, ⟨20, by decide⟩)
  | 126 => (⟨4, by decide⟩, ⟨22, by decide⟩)
  | 127 => (⟨4, by decide⟩, ⟨24, by decide⟩)
  | 128 => (⟨4, by decide⟩, ⟨26, by decide⟩)
  | 129 => (⟨4, by decide⟩, ⟨31, by decide⟩)
  | 130 => (⟨4, by decide⟩, ⟨32, by decide⟩)
  | 131 => (⟨4, by decide⟩, ⟨33, by decide⟩)
  | 132 => (⟨4, by decide⟩, ⟨34, by decide⟩)
  | 133 => (⟨4, by decide⟩, ⟨35, by decide⟩)
  | 134 => (⟨4, by decide⟩, ⟨36, by decide⟩)
  | 135 => (⟨4, by decide⟩, ⟨43, by decide⟩)
  | 136 => (⟨4, by decide⟩, ⟨44, by decide⟩)
  | 137 => (⟨4, by decide⟩, ⟨45, by decide⟩)
  | 138 => (⟨4, by decide⟩, ⟨46, by decide⟩)
  | 139 => (⟨5, by decide⟩, ⟨6, by decide⟩)
  | 140 => (⟨5, by decide⟩, ⟨7, by decide⟩)
  | 141 => (⟨5, by decide⟩, ⟨8, by decide⟩)
  | 142 => (⟨5, by decide⟩, ⟨9, by decide⟩)
  | 143 => (⟨5, by decide⟩, ⟨10, by decide⟩)
  | 144 => (⟨5, by decide⟩, ⟨12, by decide⟩)
  | 145 => (⟨5, by decide⟩, ⟨14, by decide⟩)
  | 146 => (⟨5, by decide⟩, ⟨15, by decide⟩)
  | 147 => (⟨5, by decide⟩, ⟨16, by decide⟩)
  | 148 => (⟨5, by decide⟩, ⟨18, by decide⟩)
  | 149 => (⟨5, by decide⟩, ⟨19, by decide⟩)
  | 150 => (⟨5, by decide⟩, ⟨20, by decide⟩)
  | 151 => (⟨5, by decide⟩, ⟨23, by decide⟩)
  | 152 => (⟨5, by decide⟩, ⟨25, by decide⟩)
  | 153 => (⟨5, by decide⟩, ⟨26, by decide⟩)
  | 154 => (⟨5, by decide⟩, ⟨37, by decide⟩)
  | 155 => (⟨5, by decide⟩, ⟨38, by decide⟩)
  | 156 => (⟨5, by decide⟩, ⟨39, by decide⟩)
  | 157 => (⟨5, by decide⟩, ⟨40, by decide⟩)
  | 158 => (⟨5, by decide⟩, ⟨41, by decide⟩)
  | 159 => (⟨5, by decide⟩, ⟨42, by decide⟩)
  | 160 => (⟨5, by decide⟩, ⟨43, by decide⟩)
  | 161 => (⟨5, by decide⟩, ⟨44, by decide⟩)
  | 162 => (⟨5, by decide⟩, ⟨45, by decide⟩)
  | 163 => (⟨5, by decide⟩, ⟨46, by decide⟩)
  | 164 => (⟨6, by decide⟩, ⟨8, by decide⟩)
  | 165 => (⟨6, by decide⟩, ⟨9, by decide⟩)
  | 166 => (⟨6, by decide⟩, ⟨10, by decide⟩)
  | 167 => (⟨6, by decide⟩, ⟨11, by decide⟩)
  | 168 => (⟨6, by decide⟩, ⟨21, by decide⟩)
  | 169 => (⟨6, by decide⟩, ⟨22, by decide⟩)
  | 170 => (⟨6, by decide⟩, ⟨23, by decide⟩)
  | 171 => (⟨6, by decide⟩, ⟨24, by decide⟩)
  | 172 => (⟨6, by decide⟩, ⟨25, by decide⟩)
  | 173 => (⟨6, by decide⟩, ⟨26, by decide⟩)
  | 174 => (⟨6, by decide⟩, ⟨27, by decide⟩)
  | 175 => (⟨6, by decide⟩, ⟨28, by decide⟩)
  | 176 => (⟨6, by decide⟩, ⟨31, by decide⟩)
  | 177 => (⟨6, by decide⟩, ⟨37, by decide⟩)
  | 178 => (⟨7, by decide⟩, ⟨27, by decide⟩)
  | 179 => (⟨7, by decide⟩, ⟨28, by decide⟩)
  | 180 => (⟨7, by decide⟩, ⟨29, by decide⟩)
  | 181 => (⟨7, by decide⟩, ⟨31, by decide⟩)
  | 182 => (⟨7, by decide⟩, ⟨32, by decide⟩)
  | 183 => (⟨7, by decide⟩, ⟨34, by decide⟩)
  | 184 => (⟨7, by decide⟩, ⟨37, by decide⟩)
  | 185 => (⟨7, by decide⟩, ⟨38, by decide⟩)
  | 186 => (⟨7, by decide⟩, ⟨40, by decide⟩)
  | 187 => (⟨7, by decide⟩, ⟨43, by decide⟩)
  | 188 => (⟨8, by decide⟩, ⟨27, by decide⟩)
  | 189 => (⟨8, by decide⟩, ⟨29, by decide⟩)
  | 190 => (⟨8, by decide⟩, ⟨30, by decide⟩)
  | 191 => (⟨8, by decide⟩, ⟨32, by decide⟩)
  | 192 => (⟨8, by decide⟩, ⟨33, by decide⟩)
  | 193 => (⟨8, by decide⟩, ⟨36, by decide⟩)
  | 194 => (⟨8, by decide⟩, ⟨38, by decide⟩)
  | 195 => (⟨8, by decide⟩, ⟨39, by decide⟩)
  | 196 => (⟨8, by decide⟩, ⟨42, by decide⟩)
  | 197 => (⟨8, by decide⟩, ⟨45, by decide⟩)
  | 198 => (⟨9, by decide⟩, ⟨28, by decide⟩)
  | 199 => (⟨9, by decide⟩, ⟨29, by decide⟩)
  | 200 => (⟨9, by decide⟩, ⟨30, by decide⟩)
  | 201 => (⟨9, by decide⟩, ⟨34, by decide⟩)
  | 202 => (⟨9, by decide⟩, ⟨35, by decide⟩)
  | 203 => (⟨9, by decide⟩, ⟨36, by decide⟩)
  | 204 => (⟨9, by decide⟩, ⟨40, by decide⟩)
  | 205 => (⟨9, by decide⟩, ⟨41, by decide⟩)
  | 206 => (⟨9, by decide⟩, ⟨42, by decide⟩)
  | 207 => (⟨9, by decide⟩, ⟨46, by decide⟩)
  | 208 => (⟨10, by decide⟩, ⟨31, by decide⟩)
  | 209 => (⟨10, by decide⟩, ⟨32, by decide⟩)
  | 210 => (⟨10, by decide⟩, ⟨33, by decide⟩)
  | 211 => (⟨10, by decide⟩, ⟨34, by decide⟩)
  | 212 => (⟨10, by decide⟩, ⟨35, by decide⟩)
  | 213 => (⟨10, by decide⟩, ⟨36, by decide⟩)
  | 214 => (⟨10, by decide⟩, ⟨43, by decide⟩)
  | 215 => (⟨10, by decide⟩, ⟨44, by decide⟩)
  | 216 => (⟨10, by decide⟩, ⟨45, by decide⟩)
  | 217 => (⟨10, by decide⟩, ⟨46, by decide⟩)
  | 218 => (⟨11, by decide⟩, ⟨37, by decide⟩)
  | 219 => (⟨11, by decide⟩, ⟨38, by decide⟩)
  | 220 => (⟨11, by decide⟩, ⟨39, by decide⟩)
  | 221 => (⟨11, by decide⟩, ⟨40, by decide⟩)
  | 222 => (⟨11, by decide⟩, ⟨41, by decide⟩)
  | 223 => (⟨11, by decide⟩, ⟨42, by decide⟩)
  | 224 => (⟨11, by decide⟩, ⟨43, by decide⟩)
  | 225 => (⟨11, by decide⟩, ⟨44, by decide⟩)
  | 226 => (⟨11, by decide⟩, ⟨45, by decide⟩)
  | 227 => (⟨11, by decide⟩, ⟨46, by decide⟩)
  | 228 => (⟨12, by decide⟩, ⟨27, by decide⟩)
  | 229 => (⟨12, by decide⟩, ⟨28, by decide⟩)
  | 230 => (⟨12, by decide⟩, ⟨31, by decide⟩)
  | 231 => (⟨12, by decide⟩, ⟨37, by decide⟩)
  | 232 => (⟨13, by decide⟩, ⟨37, by decide⟩)
  | 233 => (⟨13, by decide⟩, ⟨38, by decide⟩)
  | 234 => (⟨13, by decide⟩, ⟨40, by decide⟩)
  | 235 => (⟨13, by decide⟩, ⟨43, by decide⟩)
  | 236 => (⟨14, by decide⟩, ⟨31, by decide⟩)
  | 237 => (⟨14, by decide⟩, ⟨32, by decide⟩)
  | 238 => (⟨14, by decide⟩, ⟨34, by decide⟩)
  | 239 => (⟨14, by decide⟩, ⟨43, by decide⟩)
  | 240 => (⟨15, by decide⟩, ⟨28, by decide⟩)
  | 241 => (⟨15, by decide⟩, ⟨29, by decide⟩)
  | 242 => (⟨15, by decide⟩, ⟨34, by decide⟩)
  | 243 => (⟨15, by decide⟩, ⟨40, by decide⟩)
  | 244 => (⟨16, by decide⟩, ⟨27, by decide⟩)
  | 245 => (⟨16, by decide⟩, ⟨29, by decide⟩)
  | 246 => (⟨16, by decide⟩, ⟨32, by decide⟩)
  | 247 => (⟨16, by decide⟩, ⟨38, by decide⟩)
  | 248 => (⟨17, by decide⟩, ⟨37, by decide⟩)
  | 249 => (⟨17, by decide⟩, ⟨39, by decide⟩)
  | 250 => (⟨17, by decide⟩, ⟨41, by decide⟩)
  | 251 => (⟨17, by decide⟩, ⟨44, by decide⟩)
  | 252 => (⟨18, by decide⟩, ⟨31, by decide⟩)
  | 253 => (⟨18, by decide⟩, ⟨33, by decide⟩)
  | 254 => (⟨18, by decide⟩, ⟨35, by decide⟩)
  | 255 => (⟨18, by decide⟩, ⟨44, by decide⟩)
  | 256 => (⟨19, by decide⟩, ⟨28, by decide⟩)
  | 257 => (⟨19, by decide⟩, ⟨30, by decide⟩)
  | 258 => (⟨19, by decide⟩, ⟨35, by decide⟩)
  | 259 => (⟨19, by decide⟩, ⟨41, by decide⟩)
  | 260 => (⟨20, by decide⟩, ⟨27, by decide⟩)
  | 261 => (⟨20, by decide⟩, ⟨30, by decide⟩)
  | 262 => (⟨20, by decide⟩, ⟨33, by decide⟩)
  | 263 => (⟨20, by decide⟩, ⟨39, by decide⟩)
  | 264 => (⟨21, by decide⟩, ⟨43, by decide⟩)
  | 265 => (⟨21, by decide⟩, ⟨44, by decide⟩)
  | 266 => (⟨21, by decide⟩, ⟨45, by decide⟩)
  | 267 => (⟨21, by decide⟩, ⟨46, by decide⟩)
  | 268 => (⟨22, by decide⟩, ⟨40, by decide⟩)
  | 269 => (⟨22, by decide⟩, ⟨41, by decide⟩)
  | 270 => (⟨22, by decide⟩, ⟨42, by decide⟩)
  | 271 => (⟨22, by decide⟩, ⟨46, by decide⟩)
  | 272 => (⟨23, by decide⟩, ⟨34, by decide⟩)
  | 273 => (⟨23, by decide⟩, ⟨35, by decide⟩)
  | 274 => (⟨23, by decide⟩, ⟨36, by decide⟩)
  | 275 => (⟨23, by decide⟩, ⟨46, by decide⟩)
  | 276 => (⟨24, by decide⟩, ⟨38, by decide⟩)
  | 277 => (⟨24, by decide⟩, ⟨39, by decide⟩)
  | 278 => (⟨24, by decide⟩, ⟨42, by decide⟩)
  | 279 => (⟨24, by decide⟩, ⟨45, by decide⟩)
  | 280 => (⟨25, by decide⟩, ⟨32, by decide⟩)
  | 281 => (⟨25, by decide⟩, ⟨33, by decide⟩)
  | 282 => (⟨25, by decide⟩, ⟨36, by decide⟩)
  | 283 => (⟨25, by decide⟩, ⟨45, by decide⟩)
  | 284 => (⟨26, by decide⟩, ⟨29, by decide⟩)
  | 285 => (⟨26, by decide⟩, ⟨30, by decide⟩)
  | 286 => (⟨26, by decide⟩, ⟨36, by decide⟩)
  | 287 => (⟨26, by decide⟩, ⟨42, by decide⟩)
  | 288 => (⟨27, by decide⟩, ⟨46, by decide⟩)
  | 289 => (⟨28, by decide⟩, ⟨45, by decide⟩)
  | 290 => (⟨29, by decide⟩, ⟨44, by decide⟩)
  | 291 => (⟨30, by decide⟩, ⟨43, by decide⟩)
  | 292 => (⟨31, by decide⟩, ⟨42, by decide⟩)
  | 293 => (⟨32, by decide⟩, ⟨41, by decide⟩)
  | 294 => (⟨33, by decide⟩, ⟨40, by decide⟩)
  | 295 => (⟨34, by decide⟩, ⟨39, by decide⟩)
  | 296 => (⟨35, by decide⟩, ⟨38, by decide⟩)
  | 297 => (⟨36, by decide⟩, ⟨37, by decide⟩)
  | _ => (⟨0, by decide⟩, ⟨0, by decide⟩)

def edgeEndpoints (i : Fin 298) : Fin 47 × Fin 47 := edgeEndpointsNat i.val

def edgeVarTree : OTree Nat :=
  .n (.n (.n (.o8 0 40 0 51 58 62 0 0) (.o8 35 41 44 52 0 0 0 0) (.o8 36 42 45 53 59 0 0 0) (.o8 37 43 46 54 0 63 0 0) (.o8 38 0 47 55 0 0 0 0) (.o8 39 0 48 56 60 0 0 0) (.o8 0 0 49 0 61 0 0 0) (.o8 0 0 50 57 0 0 0 0)) (.n (.o8 40 0 0 0 226 0 0 0) (.o8 69 0 0 0 227 0 0 0) (.o8 0 0 0 0 0 231 0 0) (.o8 125 0 0 223 0 0 0 0) (.o8 151 0 0 0 228 0 0 0) (.o8 176 0 0 224 0 232 0 0) (.o8 199 0 0 225 229 0 0 0) (.o8 0 0 0 0 230 0 0 0)) (.n (.o8 0 0 0 0 281 0 0 0) (.v 76) .e (.o8 131 0 0 279 0 0 0 0) (.v 157) (.o8 182 0 0 280 0 0 0 0) (.o8 0 0 0 0 282 0 0 0) .e) (.n (.v 51) (.v 80) (.o8 0 0 0 0 0 313 0 0) (.v 136) (.v 162) (.o8 0 0 0 0 0 314 0 0) (.o8 206 0 0 0 311 0 0 0) (.o8 0 0 0 0 312 0 0 0)) (.n (.q 58 226 281) (.o8 0 0 0 315 0 328 0 0) (.p 114 244) .e (.v 165) .e (.p 0 272) (.v 217)) (.n (.v 62) (.o8 0 239 0 0 329 0 0 0) .e (.p 144 256) .e (.p 192 269) (.q 0 0 303) (.p 221 278)) .e .e) (.n (.n (.o8 35 69 76 80 0 0 0 0) (.o8 0 70 0 81 87 91 0 0) (.o8 64 71 0 82 0 0 0 0) (.o8 65 72 0 83 88 0 0 0) (.o8 66 0 0 84 0 92 0 0) (.o8 67 73 77 0 89 0 0 0) (.o8 0 74 78 85 0 0 0 0) (.o8 68 75 79 86 90 0 0 0)) (.n (.o8 41 0 0 0 0 239 0 0) (.o8 70 0 0 0 0 240 0 0) (.o8 98 0 0 0 236 241 0 0) (.o8 0 0 0 0 237 0 0 0) (.o8 152 0 0 233 238 0 0 0) (.o8 177 0 0 234 0 0 0 0) (.o8 200 0 0 235 0 242 0 0) .e) (.n (.v 44) (.o8 0 0 0 0 0 285 0 0) (.v 105) (.v 132) (.o8 158 0 0 0 0 286 0 0) (.o8 0 0 0 0 283 0 0 0) .e (.o8 0 0 0 0 284 0 0 0)) (.n (.o8 52 0 0 0 315 0 0 0) (.o8 81 0 0 0 316 0 0 0) .e (.v 137) (.o8 0 0 0 0 317 0 0 0) (.o8 187 0 0 0 0 318 0 0) (.v 207) .e) (.n (.o8 0 227 0 0 0 329 0 0) (.o8 87 0 0 316 0 0 0 0) (.q 115 245 288) .e (.q 166 0 297) .e .e .e) (.n (.o8 0 0 0 0 328 0 0 0) (.q 91 240 285) .e (.q 145 257 294) .e (.v 193) (.q 0 0 304) .e) .e .e) (.n (.n (.o8 36 0 0 0 114 0 0 0) (.o8 64 98 105 0 115 0 0 0) (.o8 0 99 106 0 0 119 0 0) (.o8 93 100 107 111 0 0 0 0) (.o8 94 101 0 0 116 0 0 0) (.o8 95 102 108 112 0 120 0 0) (.o8 96 103 109 113 117 0 0 0) (.o8 97 104 110 0 118 0 0 0)) (.n (.o8 42 0 0 0 244 0 0 0) (.o8 71 0 0 0 245 0 0 0) (.o8 99 0 0 0 246 0 0 0) (.o8 126 0 0 0 247 249 0 0) (.o8 0 0 0 0 248 250 0 0) (.o8 178 0 0 0 0 251 0 0) (.o8 201 0 0 0 0 252 0 0) (.o8 0 0 0 243 0 0 0 0)) (.n (.v 45) (.o8 0 0 0 0 288 0 0 0) (.v 106) (.o8 133 0 0 0 289 0 0 0) (.o8 0 0 0 0 0 290 0 0) (.v 183) .e (.o8 0 0 0 287 0 0 0 0)) (.n (.v 53) (.v 82) (.o8 0 0 0 0 0 322 0 0) .e (.o8 163 0 0 0 321 0 0 0) (.o8 188 0 0 319 0 0 0 0) (.o8 208 0 0 320 0 0 0 0) .e) (.n (.v 59) (.p 0 236) (.p 0 246) (.v 141) (.v 167) .e (.p 0 273) (.o8 218 277 307 0 330 0 0 0)) (.n (.o8 0 231 0 313 0 0 0 0) (.p 0 241) (.o8 119 0 0 322 0 0 0 0) (.p 146 258) .e (.v 194) (.q 0 0 305) (.o8 0 0 0 327 0 0 0 0)) .e .e) (.n (.n (.o8 37 125 131 136 0 144 0 0) (.o8 65 0 132 137 0 145 0 0) (.o8 93 126 133 0 141 146 0 0) (.o8 0 127 0 0 142 0 0 0) (.o8 121 128 134 138 143 0 0 0) (.o8 122 129 135 139 0 0 0 0) (.o8 123 130 0 140 0 147 0 0) (.v 124)) (.n (.o8 43 0 0 0 0 256 0 0) (.o8 72 0 0 0 0 257 0 0) (.o8 100 0 0 0 0 258 0 0) (.o8 127 0 0 0 0 259 0 0) (.o8 153 0 0 0 0 260 0 0) (.o8 0 0 0 0 253 261 0 0) (.o8 202 0 0 0 254 262 0 0) (.o8 0 0 0 0 255 0 0 0)) (.n (.v 46) (.o8 0 0 0 0 0 294 0 0) (.v 107) (.o8 0 0 0 0 293 0 0 0) (.o8 159 0 0 291 0 0 0 0) (.v 184) (.o8 0 0 0 292 0 0 0 0) .e) (.n (.q 54 223 279) (.v 83) (.v 111) .e (.q 0 263 295) .e (.o8 209 0 0 0 0 323 0 0) (.v 213)) (.n .e (.p 88 237) (.q 0 247 289) (.q 142 0 293) (.v 168) .e (.o8 0 0 0 0 331 0 0 0) (.q 0 0 308)) (.n (.v 63) .e (.p 0 249) (.p 0 259) (.v 170) (.q 195 270 299) (.o8 0 274 0 326 0 0 0 0) (.v 222)) .e .e) (.n (.n (.o8 38 151 157 162 165 0 0 0) (.o8 66 152 158 0 166 0 0 0) (.o8 94 0 0 163 167 0 0 0) (.o8 121 153 159 0 168 170 0 0) (.o8 0 154 160 0 169 171 0 0) (.o8 148 155 0 0 0 172 0 0) (.o8 149 0 161 0 0 173 0 0) (.o8 150 156 0 164 0 0 0 0)) (.n .e .e (.v 101) (.o8 128 0 0 263 0 0 0 0) (.o8 154 0 0 264 0 0 0 0) (.o8 179 0 0 0 266 0 0 0) .e (.o8 0 0 0 265 0 0 0 0)) (.n (.v 47) (.o8 0 0 0 0 297 0 0 0) .e (.o8 134 0 0 295 0 0 0 0) (.v 160) (.v 185) (.o8 0 0 0 296 0 0 0 0) (.o8 0 0 0 0 298 0 0 0)) (.n (.v 55) (.p 84 233) .e (.q 138 0 291) (.p 0 264) (.o8 0 0 0 0 0 324 0 0) (.v 210) (.p 214 275)) (.n (.p 0 228) (.o8 0 238 0 317 0 0 0 0) (.o8 116 248 0 321 0 0 0 0) (.v 143) (.v 169) (.o8 0 0 0 0 332 0 0 0) .e (.q 0 0 309)) (.n .e (.q 92 0 286) (.q 0 250 290) (.p 0 260) (.v 171) (.o8 196 0 300 325 0 0 0 0) .e .e) .e .e) (.n (.n (.o8 39 176 182 0 0 192 0 0) (.o8 67 177 0 187 0 193 0 0) (.o8 95 178 183 188 0 194 0 0) (.o8 122 0 184 0 0 195 0 0) (.o8 148 179 185 0 0 196 0 0) (.o8 0 0 0 0 189 197 0 0) (.o8 174 180 0 0 190 198 0 0) (.o8 175 181 186 0 191 0 0 0)) (.n (.o8 0 0 0 0 0 269 0 0) (.v 73) (.v 102) (.o8 129 0 0 0 0 270 0 0) (.v 155) (.o8 0 0 0 0 267 0 0 0) (.o8 0 0 0 0 268 0 0 0) .e) (.n (.v 48) (.v 77) (.v 108) (.o8 135 0 0 0 0 299 0 0) (.o8 0 0 0 0 0 300 0 0) (.o8 0 0 0 0 0 301 0 0) (.o8 203 0 0 0 0 302 0 0) .e) (.n (.q 56 224 280) (.p 0 234) (.o8 112 0 0 319 0 0 0 0) (.v 139) (.o8 0 0 0 0 0 325 0 0) .e .e (.p 215 276)) (.n (.v 60) (.q 89 0 283) .e (.p 0 253) (.o8 0 266 0 0 332 0 0 0) (.p 189 267) (.v 212) (.v 219)) (.n (.o8 0 232 0 314 0 0 0 0) (.o8 0 0 0 318 0 0 0 0) (.p 120 251) (.p 0 261) (.o8 172 0 0 324 0 0 0 0) (.q 197 0 301) .e .e) .e .e) (.n (.n (.o8 0 199 0 206 0 0 0 0) (.o8 0 200 0 207 0 0 0 0) (.o8 96 201 0 208 0 0 0 0) (.o8 123 202 0 209 0 0 0 0) (.o8 149 0 0 210 0 0 0 0) (.o8 174 0 203 0 212 0 0 0) (.q 0 0 204) (.o8 0 0 205 211 0 0 0 0)) (.n (.o8 0 0 0 0 272 0 0 0) (.v 74) (.o8 103 0 0 0 273 0 0 0) (.o8 130 0 0 0 0 274 0 0) .e (.v 180) .e (.o8 0 0 0 271 0 0 0 0)) (.n (.o8 49 0 0 0 0 303 0 0) (.o8 78 0 0 0 0 304 0 0) (.o8 109 0 0 0 0 305 0 0) .e (.v 161) .e (.o8 204 0 0 0 0 306 0 0) .e) (.n (.p 0 225) (.p 85 235) (.o8 113 0 0 320 0 0 0 0) (.o8 140 0 292 0 0 326 0 0) (.q 0 0 296) .e .e .e) (.n (.o8 61 229 282 311 0 0 0 0) .e (.v 117) (.o8 0 254 0 0 331 0 0 0) .e (.p 190 268) .e (.v 220)) (.n .e (.p 0 242) (.p 0 252) (.o8 147 262 0 323 0 0 0 0) (.v 173) (.q 198 0 302) (.q 0 0 306) (.q 0 0 310)) .e .e) (.n (.n (.o8 0 0 0 0 217 221 0 0) (.v 68) (.o8 97 0 0 0 218 0 0 0) (.o8 124 0 0 213 0 222 0 0) (.o8 150 0 0 214 0 0 0 0) (.o8 175 0 0 215 219 0 0 0) (.o8 0 0 0 0 220 0 0 0) (.o8 0 0 0 216 0 0 0 0)) (.n (.o8 0 0 0 0 0 278 0 0) (.v 75) (.o8 104 0 0 0 277 0 0 0) .e (.o8 156 0 0 275 0 0 0 0) (.o8 181 0 0 276 0 0 0 0) .e .e) (.n (.v 50) (.v 79) (.o8 110 0 0 0 307 0 0 0) (.o8 0 0 0 0 308 0 0 0) (.o8 0 0 0 0 309 0 0 0) (.v 186) (.o8 205 0 0 0 0 310 0 0) .e) (.n (.v 57) (.v 86) (.o8 0 243 287 0 0 327 0 0) .e (.p 164 265) .e (.p 211 271) (.v 216)) (.n (.o8 0 230 0 312 0 0 0 0) (.q 90 0 284) (.o8 118 0 0 0 330 0 0 0) (.p 0 255) (.q 0 0 298) (.v 191) .e .e) .e .e .e)

def edgeVar (u v : Nat) : Nat := oget 0 edgeVarTree (u * 64 + v)

theorem edgeVar_symm : ∀ u v : Fin 47, edgeVar u.val v.val = edgeVar v.val u.val := by
  decide +kernel

theorem edgeVar_spec : ∀ u v : Fin 47, u.val < v.val →
    (nodeMask u.val &&& nodeMask v.val) = 0 →
    ∃ _ : 35 ≤ edgeVar u.val v.val, ∃ h2 : edgeVar u.val v.val - 35 < 298,
      edgeEndpoints ⟨edgeVar u.val v.val - 35, h2⟩ = (u, v) := by
  decide +kernel

def mapT (g : Fin 24) (T : Finset (Finset (Fin 7))) : Finset (Finset (Fin 7)) :=
  T.image (fun t => t.map (aut7Perm g).toEmbedding)

def codeBool (a : Fin 35 → Bool) : Nat :=
  ∑ i : Fin 35, if a i then 2 ^ (34 - i.val) else 0

def codeT (T : Finset (Finset (Fin 7))) : Nat :=
  codeBool (fun i => decide (candTriple i ∈ T))

theorem tail_pow_lt : ∀ k : Fin 35,
    ∑ i ∈ (univ : Finset (Fin 35)).filter (fun i => k.val < i.val), 2 ^ (34 - i.val) < 2 ^ (34 - k.val) := by
  decide +kernel

theorem lex_first_diff (a b : Fin 35 → Bool) (hle : codeBool a ≤ codeBool b)
    (k : Fin 35) (heq : ∀ j : Fin 35, j.val < k.val → a j = b j)
    (ha : a k = true) (hb : b k = false) : False := by
  let Slt := (univ : Finset (Fin 35)).filter (fun i => i.val < k.val)
  let Sgt := (univ : Finset (Fin 35)).filter (fun i => k.val < i.val)
  have hpart : ∀ f : Fin 35 → Nat,
      ∑ i : Fin 35, f i = (∑ i ∈ Slt, f i) + f k + (∑ i ∈ Sgt, f i) := by
    intro f
    have hdisj1 : Disjoint Slt (insert k Sgt) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Slt, Sgt, mem_filter, mem_univ, true_and, mem_insert] at hx1 hx2
      rcases hx2 with rfl | hx2 <;> omega
    have hunion : Slt ∪ insert k Sgt = univ := by
      ext x
      simp only [Slt, Sgt, mem_union, mem_filter, mem_univ, true_and, mem_insert, iff_true]
      by_cases h1 : x.val < k.val
      · exact Or.inl h1
      · by_cases h2 : x = k
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (by have : x.val ≠ k.val := fun h => h2 (Fin.ext h); omega))
    have hk_not : k ∉ Sgt := by simp [Sgt]
    rw [← hunion, sum_union hdisj1, sum_insert hk_not, add_assoc]
  unfold codeBool at hle
  rw [hpart, hpart] at hle
  have hpre : (∑ i ∈ Slt, if a i then 2 ^ (34 - i.val) else 0) =
      (∑ i ∈ Slt, if b i then 2 ^ (34 - i.val) else 0) := by
    apply sum_congr rfl
    intro j hj
    rw [heq j (mem_filter.mp hj).2]
  have htail_b : (∑ i ∈ Sgt, if b i then 2 ^ (34 - i.val) else 0) < 2 ^ (34 - k.val) := by
    calc _ ≤ ∑ i ∈ Sgt, 2 ^ (34 - i.val) := by
            apply sum_le_sum; intro i _; split_ifs <;> simp
         _ < 2 ^ (34 - k.val) := tail_pow_lt k
  rw [hpre] at hle
  simp only [ha, hb, ↓reduceIte, Bool.false_eq_true] at hle
  omega

inductive AxTag where
  | tri (u v w : Nat)
  | hall (nodes : List Nat)
  | degLE (a : Nat)
  | degGE (a : Nat)
  | sym (g k : Nat) (pref : List Nat)

def unionMask : List Nat → Nat
  | [] => 0
  | u :: us => nodeMask u ||| unionMask us

def checkHallNodes (c : Clause) : List Nat → Bool
  | [] => true
  | u :: us => (if u < 12 then true else memLit (2 * (u - 12)) c) && checkHallNodes c us

def checkHallPairsFrom (c : Clause) (u : Nat) : List Nat → Bool
  | [] => true
  | v :: vs =>
      (if (nodeMask u &&& nodeMask v) == 0 then
        memLit (2 * edgeVar u v + 1) c
       else true) && checkHallPairsFrom c u vs

def checkHallPairs (c : Clause) : List Nat → Bool
  | [] => true
  | u :: us => checkHallPairsFrom c u us && checkHallPairs c us

def checkSymPref (g : Nat) (c : Clause) : Nat → List Nat → Bool
  | _, [] => true
  | j, p :: ps =>
      let ok :=
        if p == 2 then aut35 g j == j
        else if p == 1 then memLit (2 * j) c
        else memLit (2 * aut35 g j + 1) c
      ok && checkSymPref g c (j + 1) ps

def checkAx (c : Clause) : AxTag → Bool
  | .tri u v w =>
      u < 47 && v < 47 && w < 47 &&
      ((nodeMask u &&& nodeMask v) == 0) &&
      ((nodeMask v &&& nodeMask w) == 0) &&
      ((nodeMask u &&& nodeMask w) == 0) &&
      memLit (2 * edgeVar u v) c &&
      memLit (2 * edgeVar v w) c &&
      memLit (2 * edgeVar u w) c
  | .hall nodes =>
      nodes.all (fun u => decide (u < 47)) &&
      nodupNat nodes &&
      (min 6 (pop7 (unionMask nodes)) < nodes.length) &&
      checkHallNodes c nodes &&
      checkHallPairs c nodes
  | .degLE a =>
      a < 7 &&
      nodupNat c &&
      (targetDeg a < c.length) &&
      c.all (fun l => l % 2 == 0 && decide (l / 2 < 35) && bitSet (tMask (l / 2)) a)
  | .degGE a =>
      a < 7 &&
      nodupNat c &&
      (15 < c.length + targetDeg a) &&
      c.all (fun l => l % 2 == 1 && decide (l / 2 < 35) && bitSet (tMask (l / 2)) a)
  | .sym g k pref =>
      g < 24 && k < 35 && pref.length == k &&
      checkSymPref g c 0 pref &&
      memLit (2 * k) c &&
      memLit (2 * aut35 g k + 1) c

def checkAxList (db : OTree Clause) : Nat → List AxTag → Bool
  | _, [] => true
  | i, tag :: rest => checkAx (oget [] db i) tag && checkAxList db (i + 1) rest

def inR (T : Finset (Finset (Fin 7))) (u : Fin 47) : Prop :=
  if u.val < 12 then True else nodeSet u ∈ T

theorem nodeSet_mem_R (T : Finset (Finset (Fin 7))) (u : Fin 47) (h : inR T u) :
    nodeSet u ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T) := by
  apply mem_insert_of_mem
  unfold inR at h
  split_ifs at h with hlt
  · exact mem_union_left T (nodeSet_base_mem u hlt)
  · exact mem_union_right _ h

noncomputable def idx (T : Finset (Finset (Fin 7))) (L : Fin 21 → Finset (Fin 7))
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (u : Fin 47) : Fin 21 :=
  if h : inR T u then Classical.choose (hcover (nodeSet u) (nodeSet_mem_R T u h)) else 0

theorem L_idx (T : Finset (Finset (Fin 7))) (L : Fin 21 → Finset (Fin 7))
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (u : Fin 47) (h : inR T u) : L (idx T L hcover u) = nodeSet u := by
  unfold idx
  rw [dif_pos h]
  exact Classical.choose_spec (hcover (nodeSet u) (nodeSet_mem_R T u h))

noncomputable def idxUniv (T : Finset (Finset (Fin 7))) (L : Fin 21 → Finset (Fin 7))
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r) : Fin 21 :=
  Classical.choose (hcover univ (mem_insert_self univ _))

theorem L_idxUniv (T : Finset (Finset (Fin 7))) (L : Fin 21 → Finset (Fin 7))
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r) :
    L (idxUniv T L hcover) = univ :=
  Classical.choose_spec (hcover univ (mem_insert_self univ _))

noncomputable def evalVar (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (v : Nat) : Bool :=
  if h1 : v < 35 then
    decide (candTriple ⟨v, h1⟩ ∈ T)
  else if h2 : v - 35 < 298 then
    let p := edgeEndpoints ⟨v - 35, h2⟩
    decide (inR T p.1 ∧ inR T p.2 ∧ G.Adj (idx T L hcover p.1) (idx T L hcover p.2))
  else false

theorem evalVar_triple (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (i : Fin 35) :
    evalVar T G L hcover i.val = decide (candTriple i ∈ T) := by
  unfold evalVar
  rw [dif_pos i.isLt]

theorem evalVar_edge (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (u v : Fin 47) (hdisj : (nodeMask u.val &&& nodeMask v.val) = 0) :
    evalVar T G L hcover (edgeVar u.val v.val) =
      decide (inR T u ∧ inR T v ∧ G.Adj (idx T L hcover u) (idx T L hcover v)) := by
  have hne : u ≠ v := by
    intro heq; subst heq
    have hd := (nodeSet_disjoint_iff u u).mpr hdisj
    have hne' : (nodeSet u).Nonempty := card_pos.mp (by have := (nodeSet_card_bounds u).1; omega)
    exact Finset.not_disjoint_iff_nonempty_inter.mpr (by simpa using hne') hd
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · obtain ⟨hge, hltE, hend⟩ := edgeVar_spec u v hlt hdisj
    unfold evalVar
    have hnot : ¬(edgeVar u.val v.val < 35) := by omega
    rw [dif_neg hnot, dif_pos hltE, hend]
  · have hdisj' : (nodeMask v.val &&& nodeMask u.val) = 0 := by rw [Nat.and_comm]; exact hdisj
    obtain ⟨hge, hltE, hend⟩ := edgeVar_spec v u hgt hdisj'
    rw [edgeVar_symm u v]
    unfold evalVar
    have hnot : ¬(edgeVar v.val u.val < 35) := by omega
    rw [dif_neg hnot, dif_pos hltE, hend]
    dsimp only
    rw [decide_eq_decide]
    exact ⟨fun ⟨h1, h2, hadj⟩ => ⟨h2, h1, hadj.symm⟩, fun ⟨h1, h2, hadj⟩ => ⟨h2, h1, hadj.symm⟩⟩

theorem checkAx_tri_sound (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (htri : G.CliqueFree 3)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (c : Clause) (u v w : Nat) (h : checkAx c (.tri u v w) = true) :
    ClauseSat (evalVar T G L hcover) c := by
  simp only [checkAx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, huv⟩, hvw⟩, huw⟩, hm1⟩, hm2⟩, hm3⟩
  let u' : Fin 47 := ⟨u, hu⟩
  let v' : Fin 47 := ⟨v, hv⟩
  let w' : Fin 47 := ⟨w, hw⟩
  by_contra hns
  have hf : ∀ l ∈ c, litSat (evalVar T G L hcover) l = false := by
    intro l hl
    cases hval : litSat (evalVar T G L hcover) l
    · rfl
    · exact absurd ⟨l, hl, hval⟩ hns
  have h1 := hf _ ((memLit_iff _ c).mp hm1)
  have h2 := hf _ ((memLit_iff _ c).mp hm2)
  have h3 := hf _ ((memLit_iff _ c).mp hm3)
  simp only [litSat, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right,
    Bool.eq_false_iff] at h1 h2 h3
  have he1 : evalVar T G L hcover (edgeVar u v) = true := by
    cases hb : evalVar T G L hcover (edgeVar u v)
    · exfalso; apply h1; simp [hb]
    · rfl
  have he2 : evalVar T G L hcover (edgeVar v w) = true := by
    cases hb : evalVar T G L hcover (edgeVar v w)
    · exfalso; apply h2; simp [hb]
    · rfl
  have he3 : evalVar T G L hcover (edgeVar u w) = true := by
    cases hb : evalVar T G L hcover (edgeVar u w)
    · exfalso; apply h3; simp [hb]
    · rfl
  rw [evalVar_edge T G L hcover u' v' huv, decide_eq_true_eq] at he1
  rw [evalVar_edge T G L hcover v' w' hvw, decide_eq_true_eq] at he2
  rw [evalVar_edge T G L hcover u' w' huw, decide_eq_true_eq] at he3
  exact htri {idx T L hcover u', idx T L hcover v', idx T L hcover w'}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨he1.2.2, he3.2.2, he2.2.2⟩)

theorem unionMask_lt_128 : ∀ nodes : List Nat,
    nodes.all (fun u => decide (u < 47)) = true → unionMask nodes < 128 := by
  intro nodes
  induction nodes with
  | nil => intro _; simp [unionMask]
  | cons u us ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : nodeMask u < 128 := nodeMask_lt_128 ⟨u, h.1⟩
      have h2 : unionMask us < 128 := ih h.2
      simp only [unionMask]
      exact Nat.or_lt_two_pow (n := 7) h1 h2

theorem bitSet_or_left (x y a : Nat) (h : bitSet x a = true) : bitSet (x ||| y) a = true := by
  simp only [bitSet, beq_iff_eq] at h ⊢
  have h1 : x.testBit a = true := by rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]; simp [h]
  have h2 : (x ||| y).testBit a = true := by rw [Nat.testBit_or, h1]; rfl
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod] at h2
  simpa using h2

theorem bitSet_or_right (x y a : Nat) (h : bitSet y a = true) : bitSet (x ||| y) a = true := by
  rw [Nat.or_comm]; exact bitSet_or_left y x a h

theorem subset_decode7_unionMask (nodes : List Nat) (u : Nat) (hu : u ∈ nodes) :
    decode7 (nodeMask u) ⊆ decode7 (unionMask nodes) := by
  induction nodes with
  | nil => cases hu
  | cons x xs ih =>
      intro a ha
      rcases List.mem_cons.mp hu with rfl | hmem
      · rw [mem_decode7] at ha ⊢
        exact bitSet_or_left (nodeMask u) (unionMask xs) a.val ha
      · have h2 := ih hmem ha
        rw [mem_decode7] at h2 ⊢
        exact bitSet_or_right (nodeMask x) (unionMask xs) a.val h2

theorem checkHallNodes_mem (c : Clause) (nodes : List Nat) (h : checkHallNodes c nodes = true)
    (u : Nat) (hu : u ∈ nodes) (hge : ¬(u < 12)) : memLit (2 * (u - 12)) c = true := by
  induction nodes with
  | nil => cases hu
  | cons x xs ih =>
      simp only [checkHallNodes, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hu with rfl | hmem
      · simp [hge] at h; exact h.1
      · exact ih h.2 hmem

theorem checkHallPairsFrom_mem (c : Clause) (u : Nat) (vs : List Nat)
    (h : checkHallPairsFrom c u vs = true) (v : Nat) (hv : v ∈ vs)
    (hdisj : (nodeMask u &&& nodeMask v) = 0) :
    memLit (2 * edgeVar u v + 1) c = true := by
  induction vs with
  | nil => cases hv
  | cons w ws ih =>
      simp only [checkHallPairsFrom, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hv with rfl | hmem
      · simpa [hdisj] using h.1
      · exact ih h.2 hmem

theorem checkHallPairs_mem (c : Clause) (nodes : List Nat) (h : checkHallPairs c nodes = true) :
    ∀ u ∈ nodes, ∀ v ∈ nodes, u ≠ v → (nodeMask u &&& nodeMask v) = 0 →
      memLit (2 * edgeVar u v + 1) c = true ∨ memLit (2 * edgeVar v u + 1) c = true := by
  induction nodes with
  | nil => intro _ hu; cases hu
  | cons x xs ih =>
      simp only [checkHallPairs, Bool.and_eq_true] at h
      intro u hu v hv hne hdisj
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd rfl hne
        · exact Or.inl (checkHallPairsFrom_mem c u xs h.1 v hv' hdisj)
      · rcases List.mem_cons.mp hv with rfl | hv'
        · have hdisj' : (nodeMask v &&& nodeMask u) = 0 := by rw [Nat.and_comm]; exact hdisj
          exact Or.inr (checkHallPairsFrom_mem c v xs h.1 u hu' hdisj')
        · exact ih h.2 u hu' v hv' hne hdisj

theorem checkAx_hall_sound (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hapart : ∀ i j, G.Adj i j → Disjoint (L i) (L j))
    (hhall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (c : Clause) (nodes : List Nat) (h : checkAx c (.hall nodes) = true) :
    ClauseSat (evalVar T G L hcover) c := by
  simp only [checkAx, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hall47, hnodup⟩, hlen⟩, hnodes⟩, hpairs⟩
  have hnd : nodes.Nodup := nodupNat_sound nodes hnodup
  have hlt47 : ∀ u ∈ nodes, u < 47 := by
    intro u hu
    have := List.all_eq_true.mp hall47 u hu
    simpa using this
  by_contra hns
  have hf : ∀ l ∈ c, litSat (evalVar T G L hcover) l = false := by
    intro l hl
    cases hval : litSat (evalVar T G L hcover) l
    · rfl
    · exact absurd ⟨l, hl, hval⟩ hns
  have hinR : ∀ u (hu : u ∈ nodes), inR T ⟨u, hlt47 u hu⟩ := by
    intro u hu
    unfold inR
    by_cases h12 : u < 12
    · simp [h12]
    · simp only [h12, ↓reduceIte]
      have hml := checkHallNodes_mem c nodes hnodes u hu h12
      have hlf := hf _ ((memLit_iff _ c).mp hml)
      simp only [litSat, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right,
        Bool.eq_false_iff] at hlf
      have hev : evalVar T G L hcover (u - 12) = true := by
        cases hb : evalVar T G L hcover (u - 12)
        · exfalso; apply hlf; simp [hb]
        · rfl
      have h35 : u - 12 < 35 := by have := hlt47 u hu; omega
      rw [evalVar_triple T G L hcover ⟨u - 12, h35⟩, decide_eq_true_eq] at hev
      have heq : 12 + (u - 12) = u := by omega
      simpa [nodeSet, candTriple, heq] using hev
  let f : Nat → Fin 21 := fun u =>
    if hu : u < 47 then idx T L hcover ⟨u, hu⟩ else 0
  have hf_eq : ∀ u (hu : u ∈ nodes), L (f u) = nodeSet ⟨u, hlt47 u hu⟩ := by
    intro u hu
    simp only [f, dif_pos (hlt47 u hu)]
    exact L_idx T L hcover ⟨u, hlt47 u hu⟩ (hinR u hu)
  have hf_inj : ∀ u ∈ nodes, ∀ v ∈ nodes, f u = f v → u = v := by
    intro u hu v hv heq
    have hL : nodeSet ⟨u, hlt47 u hu⟩ = nodeSet ⟨v, hlt47 v hv⟩ := by
      rw [← hf_eq u hu, ← hf_eq v hv, heq]
    exact congrArg Fin.val (nodeSet_inj hL)
  let J : Finset (Fin 21) := (nodes.map f).toFinset
  have hJ_card : J.card = nodes.length := by
    have hnd_map : (nodes.map f).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd]
      exact fun u hu v hv heq => hf_inj u hu v hv heq
    rw [List.toFinset_card_of_nodup hnd_map, List.length_map]
  have hJ_clique : Gᶜ.IsClique J := by
    intro x hx y hy hxy
    refine ⟨hxy, fun hadj => ?_⟩
    have hx' : x ∈ J := Finset.mem_coe.mp hx
    have hy' : y ∈ J := Finset.mem_coe.mp hy
    rw [List.mem_toFinset, List.mem_map] at hx' hy'
    obtain ⟨u, hu, rfl⟩ := hx'
    obtain ⟨v, hv, rfl⟩ := hy'
    have huv_ne : u ≠ v := fun e => hxy (congrArg f e)
    have hdisj_set : Disjoint (nodeSet ⟨u, hlt47 u hu⟩) (nodeSet ⟨v, hlt47 v hv⟩) := by
      rw [← hf_eq u hu, ← hf_eq v hv]
      exact hapart _ _ hadj
    have hdisj_m : (nodeMask u &&& nodeMask v) = 0 :=
      (nodeSet_disjoint_iff ⟨u, hlt47 u hu⟩ ⟨v, hlt47 v hv⟩).mp hdisj_set
    have hml := checkHallPairs_mem c nodes hpairs u hu v hv huv_ne hdisj_m
    have hml_uv : memLit (2 * edgeVar u v + 1) c = true := by
      rcases hml with h1 | h2
      · exact h1
      · rwa [edgeVar_symm ⟨v, hlt47 v hv⟩ ⟨u, hlt47 u hu⟩] at h2
    have hlf := hf _ ((memLit_iff _ c).mp hml_uv)
    have hdiv : (2 * edgeVar u v + 1) / 2 = edgeVar u v := by omega
    have hmod : (2 * edgeVar u v + 1) % 2 = 1 := by omega
    simp only [litSat, hdiv, hmod, Bool.eq_false_iff] at hlf
    have hev : evalVar T G L hcover (edgeVar u v) = false := by
      cases hb : evalVar T G L hcover (edgeVar u v)
      · rfl
      · exfalso; apply hlf; simp [hb]
    rw [evalVar_edge T G L hcover ⟨u, hlt47 u hu⟩ ⟨v, hlt47 v hv⟩ hdisj_m, decide_eq_false_iff_not] at hev
    apply hev
    refine ⟨hinR u hu, hinR v hv, ?_⟩
    simpa only [f, dif_pos (hlt47 u hu), dif_pos (hlt47 v hv)] using hadj
  have hbi : J.biUnion L ⊆ decode7 (unionMask nodes) := by
    intro a ha
    obtain ⟨x, hx, hax⟩ := mem_biUnion.mp ha
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [hf_eq u hu] at hax
    exact subset_decode7_unionMask nodes u hu hax
  have hum_lt : unionMask nodes < 128 := unionMask_lt_128 nodes hall47
  have hbi_card : (J.biUnion L).card ≤ pop7 (unionMask nodes) := by
    calc (J.biUnion L).card ≤ (decode7 (unionMask nodes)).card := card_le_card hbi
      _ = pop7 (unionMask nodes) := card_decode7 ⟨unionMask nodes, hum_lt⟩
  by_cases h6 : pop7 (unionMask nodes) ≤ 6
  · have hbound := hhall J hJ_clique
    rw [hJ_card] at hbound
    have : min 6 (pop7 (unionMask nodes)) = pop7 (unionMask nodes) := Nat.min_eq_right h6
    omega
  · have hge7 : 7 ≤ J.card := by
      rw [hJ_card]
      have : min 6 (pop7 (unionMask nodes)) = 6 := Nat.min_eq_left (by omega)
      omega
    let u0 := idxUniv T L hcover
    have hu0_not : u0 ∉ J := by
      intro hm
      rw [List.mem_toFinset, List.mem_map] at hm
      obtain ⟨u, hu, heq⟩ := hm
      have h7 : (L u0).card = 7 := by rw [L_idxUniv T L hcover]; decide
      rw [← heq, hf_eq u hu] at h7
      have := (nodeSet_card_bounds ⟨u, hlt47 u hu⟩).2
      omega
    have hJ'_clique : Gᶜ.IsClique ((insert u0 J : Finset (Fin 21)) : Set (Fin 21)) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
        · exact absurd rfl hxy
        · refine ⟨hxy, fun hadj => ?_⟩
          rw [List.mem_toFinset, List.mem_map] at hy'
          obtain ⟨v, hv, rfl⟩ := hy'
          have hd := hapart _ _ hadj
          rw [L_idxUniv T L hcover, hf_eq v hv] at hd
          have hne' : (nodeSet ⟨v, hlt47 v hv⟩).Nonempty :=
            card_pos.mp (by have := (nodeSet_card_bounds ⟨v, hlt47 v hv⟩).1; omega)
          obtain ⟨a, ha⟩ := hne'
          exact Finset.disjoint_left.mp hd (mem_univ a) ha
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
        · refine ⟨hxy, fun hadj => ?_⟩
          rw [List.mem_toFinset, List.mem_map] at hx'
          obtain ⟨u, hu, rfl⟩ := hx'
          have hd := hapart _ _ hadj
          rw [L_idxUniv T L hcover, hf_eq u hu] at hd
          have hne' : (nodeSet ⟨u, hlt47 u hu⟩).Nonempty :=
            card_pos.mp (by have := (nodeSet_card_bounds ⟨u, hlt47 u hu⟩).1; omega)
          obtain ⟨a, ha⟩ := hne'
          exact Finset.disjoint_left.mp hd ha (mem_univ a)
        · exact hJ_clique (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy') hxy
    have hbound := hhall (insert u0 J) hJ'_clique
    rw [card_insert_of_notMem hu0_not] at hbound
    have hle7 : ((insert u0 J).biUnion L).card ≤ 7 := by
      calc ((insert u0 J).biUnion L).card ≤ (univ : Finset (Fin 7)).card := card_le_univ _
        _ = 7 := by decide
    omega

theorem checkAx_degLE_sound (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hdeg : ∀ a : Fin 7, (Pset.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (c : Clause) (a : Nat) (h : checkAx c (.degLE a) = true) :
    ClauseSat (evalVar T G L hcover) c := by
  simp only [checkAx, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha7, hnodup⟩, hlen⟩, hall⟩
  have hnd : c.Nodup := nodupNat_sound c hnodup
  let af : Fin 7 := ⟨a, ha7⟩
  have hdegT : (T.filter (fun t => af ∈ t)).card = targetDeg a := by
    have h1 := hdeg af
    have h2 := P_deg_eq af
    change (Pset.filter (fun p => af ∈ p)).card + targetDeg a = if af = 6 then 6 else 5 at h2
    omega
  by_contra hns
  have hf : ∀ l ∈ c, litSat (evalVar T G L hcover) l = false := by
    intro l hl
    cases hval : litSat (evalVar T G L hcover) l
    · rfl
    · exact absurd ⟨l, hl, hval⟩ hns
  let g : Nat → Finset (Fin 7) := fun l =>
    if h35 : l / 2 < 35 then candTriple ⟨l / 2, h35⟩ else ∅
  have hl_prop : ∀ l ∈ c, l % 2 = 0 ∧ ∃ h35 : l / 2 < 35,
      candTriple ⟨l / 2, h35⟩ ∈ T ∧ af ∈ candTriple ⟨l / 2, h35⟩ := by
    intro l hl
    have h1 := List.all_eq_true.mp hall l hl
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨hmod, h35⟩, hbit⟩
    have hlf := hf l hl
    simp only [litSat, hmod, Bool.eq_false_iff] at hlf
    have hev : evalVar T G L hcover (l / 2) = true := by
      cases hb : evalVar T G L hcover (l / 2)
      · exfalso; apply hlf; simp [hb]
      · rfl
    rw [evalVar_triple T G L hcover ⟨l / 2, h35⟩, decide_eq_true_eq] at hev
    have hmem_a : af ∈ candTriple ⟨l / 2, h35⟩ := by
      unfold candTriple
      rw [mem_decode7]
      simpa [tMask, bitSet] using hbit
    exact ⟨hmod, h35, hev, hmem_a⟩
  have hg_inj : ∀ l1 ∈ c, ∀ l2 ∈ c, g l1 = g l2 → l1 = l2 := by
    intro l1 hl1 l2 hl2 heq
    obtain ⟨hm1, h35_1, _, _⟩ := hl_prop l1 hl1
    obtain ⟨hm2, h35_2, _, _⟩ := hl_prop l2 hl2
    simp only [g, dif_pos h35_1, dif_pos h35_2] at heq
    have hd : l1 / 2 = l2 / 2 := congrArg Fin.val (candTriple_inj heq)
    omega
  let S : Finset (Finset (Fin 7)) := (c.map g).toFinset
  have hS_card : S.card = c.length := by
    have hnd_m : (c.map g).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd]; exact hg_inj
    rw [List.toFinset_card_of_nodup hnd_m, List.length_map]
  have hS_sub : S ⊆ T.filter (fun t => af ∈ t) := by
    intro t ht
    rw [List.mem_toFinset, List.mem_map] at ht
    obtain ⟨l, hl, rfl⟩ := ht
    obtain ⟨_, h35, htT, hat⟩ := hl_prop l hl
    simp only [g, dif_pos h35, mem_filter]
    exact ⟨htT, hat⟩
  have hle := card_le_card hS_sub
  rw [hS_card, hdegT] at hle
  omega

theorem checkAx_degGE_sound (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hT3 : ∀ t ∈ T, t.card = 3)
    (hdeg : ∀ a : Fin 7, (Pset.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (c : Clause) (a : Nat) (h : checkAx c (.degGE a) = true) :
    ClauseSat (evalVar T G L hcover) c := by
  simp only [checkAx, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha7, hnodup⟩, hlen⟩, hall⟩
  have hnd : c.Nodup := nodupNat_sound c hnodup
  let af : Fin 7 := ⟨a, ha7⟩
  have hdegT : (T.filter (fun t => af ∈ t)).card = targetDeg a := by
    have h1 := hdeg af
    have h2 := P_deg_eq af
    change (Pset.filter (fun p => af ∈ p)).card + targetDeg a = if af = 6 then 6 else 5 at h2
    omega
  by_contra hns
  have hf : ∀ l ∈ c, litSat (evalVar T G L hcover) l = false := by
    intro l hl
    cases hval : litSat (evalVar T G L hcover) l
    · rfl
    · exact absurd ⟨l, hl, hval⟩ hns
  let g : Nat → Fin 35 := fun l =>
    if h35 : l / 2 < 35 then ⟨l / 2, h35⟩ else ⟨0, by decide⟩
  have hl_prop : ∀ l ∈ c, l % 2 = 1 ∧ ∃ h35 : l / 2 < 35,
      candTriple ⟨l / 2, h35⟩ ∉ T ∧ af ∈ candTriple ⟨l / 2, h35⟩ := by
    intro l hl
    have h1 := List.all_eq_true.mp hall l hl
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨hmod, h35⟩, hbit⟩
    have hlf := hf l hl
    simp only [litSat, hmod, Bool.eq_false_iff] at hlf
    have hev : evalVar T G L hcover (l / 2) = false := by
      cases hb : evalVar T G L hcover (l / 2)
      · rfl
      · exfalso; apply hlf; simp [hb]
    rw [evalVar_triple T G L hcover ⟨l / 2, h35⟩, decide_eq_false_iff_not] at hev
    have hmem_a : af ∈ candTriple ⟨l / 2, h35⟩ := by
      unfold candTriple
      rw [mem_decode7]
      simpa [tMask, bitSet] using hbit
    exact ⟨hmod, h35, hev, hmem_a⟩
  have hg_inj : ∀ l1 ∈ c, ∀ l2 ∈ c, g l1 = g l2 → l1 = l2 := by
    intro l1 hl1 l2 hl2 heq
    obtain ⟨hm1, h35_1, _, _⟩ := hl_prop l1 hl1
    obtain ⟨hm2, h35_2, _, _⟩ := hl_prop l2 hl2
    simp only [g, dif_pos h35_1, dif_pos h35_2] at heq
    have hd : l1 / 2 = l2 / 2 := congrArg Fin.val heq
    omega
  let S : Finset (Fin 35) := (c.map g).toFinset
  have hS_card : S.card = c.length := by
    have hnd_m : (c.map g).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd]; exact hg_inj
    rw [List.toFinset_card_of_nodup hnd_m, List.length_map]
  let A : Finset (Fin 35) := (univ : Finset (Fin 35)).filter (fun i => candTriple i ∈ T ∧ af ∈ candTriple i)
  have hA_card : A.card = targetDeg a := by
    have himg : A.image candTriple = T.filter (fun t => af ∈ t) := by
      ext t
      simp only [A, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨hiT, hia⟩, rfl⟩; exact ⟨hiT, hia⟩
      · rintro ⟨htT, hta⟩
        obtain ⟨i, rfl⟩ := valid_triple_mem_cand t (hT3 t htT)
        exact ⟨i, ⟨htT, hta⟩, rfl⟩
    rw [← hdegT, ← himg, card_image_of_injective A candTriple_inj]
  have hdisj_SA : Disjoint S A := by
    rw [Finset.disjoint_left]
    intro i hiS hiA
    rw [List.mem_toFinset, List.mem_map] at hiS
    obtain ⟨l, hl, rfl⟩ := hiS
    obtain ⟨_, h35, hnotT, _⟩ := hl_prop l hl
    simp only [g, dif_pos h35, A, mem_filter, mem_univ, true_and] at hiA
    exact hnotT hiA.1
  have hsub_inc : S ∪ A ⊆ (univ : Finset (Fin 35)).filter (fun i => af ∈ candTriple i) := by
    intro i hi
    simp only [mem_union] at hi
    simp only [mem_filter, mem_univ, true_and]
    rcases hi with hiS | hiA
    · rw [List.mem_toFinset, List.mem_map] at hiS
      obtain ⟨l, hl, rfl⟩ := hiS
      obtain ⟨_, h35, _, hia⟩ := hl_prop l hl
      simpa [g, dif_pos h35] using hia
    · exact (mem_filter.mp hiA).2.2
  have hle := card_le_card hsub_inc
  rw [card_union_of_disjoint hdisj_SA, hS_card, hA_card, incCount_spec af] at hle
  omega

theorem checkSymPref_get (g : Nat) (c : Clause) :
    ∀ (pref : List Nat) (start : Nat),
      checkSymPref g c start pref = true →
      ∀ j, start ≤ j → j < start + pref.length →
        aut35 g j = j ∨ memLit (2 * j) c = true ∨ memLit (2 * aut35 g j + 1) c = true := by
  intro pref
  induction pref with
  | nil => intro start _ j h1 h2; simp at h2; omega
  | cons p ps ih =>
      intro start h j h1 h2
      simp only [checkSymPref, Bool.and_eq_true] at h
      by_cases heq : j = start
      · subst heq
        by_cases hp2 : p = 2
        · simp [hp2] at h; exact Or.inl h.1
        · by_cases hp1 : p = 1
          · simp [hp1] at h; exact Or.inr (Or.inl h.1)
          · simp [hp2, hp1] at h; exact Or.inr (Or.inr h.1)
      · exact ih (start + 1) h.2 j (by omega) (by simp at h2; omega)

theorem checkAx_sym_sound (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (hmin : ∀ g : Fin 24, codeT T ≤ codeT (mapT g T))
    (c : Clause) (g k : Nat) (pref : List Nat) (h : checkAx c (.sym g k pref) = true) :
    ClauseSat (evalVar T G L hcover) c := by
  simp only [checkAx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hg24, hk35⟩, hplen⟩, hpref⟩, hmk⟩, hmgk⟩
  let gf : Fin 24 := ⟨g, hg24⟩
  let kf : Fin 35 := ⟨k, hk35⟩
  let a : Fin 35 → Bool := fun i => decide (candTriple i ∈ T)
  let b : Fin 35 → Bool := fun i => decide (candTriple (aut35Fin gf i) ∈ T)
  have hcode_le : codeBool a ≤ codeBool b := by
    have h1 := hmin (aut7Inv gf)
    unfold codeT at h1
    have hb_eq : (fun i : Fin 35 => decide (candTriple i ∈ mapT (aut7Inv gf) T)) = b := by
      funext i
      simp only [b, mapT, mem_image, decide_eq_decide]
      constructor
      · rintro ⟨t, htT, heq⟩
        have hmap : t = (candTriple i).map (aut7Perm gf).toEmbedding := by
          rw [← heq]
          ext x
          simp only [mem_map_equiv]
          change x ∈ t ↔ aut7Fun (aut7Inv (aut7Inv gf)) (aut7Fun (aut7Inv gf) x) ∈ t
          rw [aut7Inv_inv, aut7_right_inv]
        rw [← aut35_spec gf i, ← hmap]
        exact htT
      · intro hmem
        refine ⟨candTriple (aut35Fin gf i), hmem, ?_⟩
        rw [← aut35_spec gf i]
        ext x
        simp only [mem_map_equiv]
        change aut7Fun (aut7Inv gf) (aut7Fun (aut7Inv (aut7Inv gf)) x) ∈ candTriple i ↔ x ∈ candTriple i
        rw [aut7Inv_inv, aut7_left_inv]
    simpa [a, hb_eq] using h1
  by_contra hns
  have hf : ∀ l ∈ c, litSat (evalVar T G L hcover) l = false := by
    intro l hl
    cases hval : litSat (evalVar T G L hcover) l
    · rfl
    · exact absurd ⟨l, hl, hval⟩ hns
  have ha_of_mem : ∀ j : Fin 35, memLit (2 * j.val) c = true → a j = true := by
    intro j hm
    have hlf := hf _ ((memLit_iff _ c).mp hm)
    simp only [litSat, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right,
      Bool.eq_false_iff] at hlf
    rw [evalVar_triple T G L hcover j] at hlf
    cases hb : a j
    · exfalso; apply hlf; simp [a, hb]
    · rfl
  have hb_of_mem : ∀ j : Fin 35, memLit (2 * aut35 g j.val + 1) c = true → b j = false := by
    intro j hm
    have hlf := hf _ ((memLit_iff _ c).mp hm)
    have hdiv : (2 * aut35 g j.val + 1) / 2 = aut35 g j.val := by omega
    have hmod : (2 * aut35 g j.val + 1) % 2 = 1 := by omega
    simp only [litSat, hdiv, hmod, Bool.eq_false_iff] at hlf
    have hev := evalVar_triple T G L hcover (aut35Fin gf j)
    change evalVar T G L hcover (aut35 g j.val) = b j at hev
    rw [hev] at hlf
    cases hb : b j
    · rfl
    · exfalso; apply hlf; simp [hb]
  have hpre_eq : ∀ j : Fin 35, j.val < k → a j = b j := by
    intro j
    induction hj : j.val using Nat.strong_induction_on generalizing j with
    | h n ih =>
        intro hn
        have ih' : ∀ i : Fin 35, i.val < j.val → a i = b i := by
          intro i hi
          exact ih i.val (by omega) i rfl (by omega)
        have hcase := checkSymPref_get g c pref 0 hpref j.val (Nat.zero_le _) (by omega)
        rcases hcase with hfix | hmj | hmgj
        · have hf_eq : aut35Fin gf j = j := Fin.ext hfix
          simp only [a, b, hf_eq]
        · have haj : a j = true := ha_of_mem j hmj
          cases hbj : b j
          · exact False.elim (lex_first_diff a b hcode_le j ih' haj hbj)
          · exact haj
        · have hbj : b j = false := hb_of_mem j hmgj
          cases haj : a j
          · exact hbj.symm
          · exact False.elim (lex_first_diff a b hcode_le j ih' haj hbj)
  have hak : a kf = true := ha_of_mem kf hmk
  have hbk : b kf = false := hb_of_mem kf hmgk
  exact lex_first_diff a b hcode_le kf hpre_eq hak hbk

theorem checkAx_sound (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hT3 : ∀ t ∈ T, t.card = 3)
    (hdeg : ∀ a : Fin 7, (Pset.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5)
    (htri : G.CliqueFree 3)
    (hapart : ∀ i j, G.Adj i j → Disjoint (L i) (L j))
    (hhall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (hmin : ∀ g : Fin 24, codeT T ≤ codeT (mapT g T))
    (c : Clause) (tag : AxTag) (h : checkAx c tag = true) :
    ClauseSat (evalVar T G L hcover) c := by
  cases tag with
  | tri u v w => exact checkAx_tri_sound T G L htri hcover c u v w h
  | hall nodes => exact checkAx_hall_sound T G L hapart hhall hcover c nodes h
  | degLE a => exact checkAx_degLE_sound T G L hdeg hcover c a h
  | degGE a => exact checkAx_degGE_sound T G L hT3 hdeg hcover c a h
  | sym g k pref => exact checkAx_sym_sound T G L hcover hmin c g k pref h

theorem checkAxList_sound (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hT3 : ∀ t ∈ T, t.card = 3)
    (hdeg : ∀ a : Fin 7, (Pset.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5)
    (htri : G.CliqueFree 3)
    (hapart : ∀ i j, G.Adj i j → Disjoint (L i) (L j))
    (hhall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (hmin : ∀ g : Fin 24, codeT T ≤ codeT (mapT g T))
    (db : OTree Clause) :
    ∀ (tags : List AxTag) (start : Nat),
      checkAxList db start tags = true →
      ∀ i, start ≤ i → i < start + tags.length →
        ClauseSat (evalVar T G L hcover) (oget [] db i) := by
  intro tags
  induction tags with
  | nil => intro start _ i h1 h2; simp at h2; omega
  | cons tag rest ih =>
      intro start hchk i h1 h2
      simp only [checkAxList, Bool.and_eq_true] at hchk
      by_cases heq : i = start
      · subst heq
        exact checkAx_sound T G L hT3 hdeg htri hapart hhall hcover hmin
          (oget [] db i) tag hchk.1
      · exact ih (start + 1) hchk.2 i (by omega) (by simp at h2; omega)

theorem transport_H3 (g : Fin 24)
    (T : Finset (Finset (Fin 7)))
    (hTcard : T.card = 8)
    (hT3 : ∀ t ∈ T, t.card = 3)
    (hdeg : ∀ a, (Pset.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5)
    (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7))
    (htri : G.CliqueFree 3)
    (hapart : ∀ i j, G.Adj i j → Disjoint (L i) (L j))
    (hhall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r) :
    let T' := mapT g T
    let L' := fun i => (L i).map (aut7Perm g).toEmbedding
    T'.card = 8 ∧
    (∀ t ∈ T', t.card = 3) ∧
    (∀ a, (Pset.filter (fun p => a ∈ p)).card + (T'.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5) ∧
    G.CliqueFree 3 ∧
    (∀ i j, G.Adj i j → Disjoint (L' i) (L' j)) ∧
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L').card) ∧
    (∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T'), ∃ i, L' i = r) := by
  let σ := aut7Perm g
  have hPeq : Pset.image (fun p => p.map σ.toEmbedding) = Pset := aut7_preserves_P g
  have hσ6 : σ 6 = 6 := aut7_fixes_6 g
  have hσ6_iff : ∀ a : Fin 7, σ.symm a = 6 ↔ a = 6 := by
    intro a
    constructor
    · intro h
      have := congrArg σ h
      simpa [hσ6] using this
    · intro h; subst h
      apply σ.injective
      simpa using hσ6.symm
  refine ⟨?_, ?_, ?_, htri, ?_, ?_, ?_⟩
  · rw [mapT, card_image_of_injective _ (Finset.map_injective σ.toEmbedding), hTcard]
  · intro t ht
    obtain ⟨t0, ht0, rfl⟩ := mem_image.mp ht
    rw [card_map]
    exact hT3 t0 ht0
  · intro a
    have h1 : (Pset.filter (fun p => a ∈ p)).card = (Pset.filter (fun p => σ.symm a ∈ p)).card := by
      conv_lhs => rw [← hPeq]
      rw [filter_image, card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
      simp only [mem_map_equiv]
    have h2 : ((mapT g T).filter (fun t => a ∈ t)).card = (T.filter (fun t => σ.symm a ∈ t)).card := by
      rw [mapT, filter_image, card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
      simp only [mem_map_equiv]
      rfl
    rw [h1, h2, hdeg (σ.symm a)]
    simp [hσ6_iff a]
  · intro i j hadj
    exact (disjoint_map _).mpr (hapart i j hadj)
  · intro I hI
    have hbi : I.biUnion (fun i => (L i).map σ.toEmbedding) = (I.biUnion L).map σ.toEmbedding := by
      ext a
      simp only [mem_biUnion, mem_map_equiv]
    rw [hbi, card_map]
    exact hhall I hI
  · intro r hr
    rcases mem_insert.mp hr with rfl | hr1
    · obtain ⟨i, hi⟩ := hcover univ (mem_insert_self _ _)
      refine ⟨i, ?_⟩
      dsimp only; rw [hi]; ext a; simp
    · rcases mem_union.mp hr1 with hr2 | hrT'
      · rcases mem_union.mp hr2 with hrS | hrP
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp hrS
          have hne6 : a ≠ 6 := (mem_erase.mp ha).1
          have hsym_ne6 : σ.symm a ≠ 6 := mt (hσ6_iff a).mp hne6
          have hmem_erase : σ.symm a ∈ (univ : Finset (Fin 7)).erase 6 := mem_erase.mpr ⟨hsym_ne6, mem_univ _⟩
          obtain ⟨i, hi⟩ := hcover {σ.symm a} (mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨σ.symm a, hmem_erase, rfl⟩))))
          refine ⟨i, ?_⟩
          dsimp only; rw [hi]; ext x; simp [σ]
        · rw [← hPeq] at hrP
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hrP
          obtain ⟨i, hi⟩ := hcover p (mem_insert_of_mem (mem_union_left _ (mem_union_right _ hp)))
          exact ⟨i, by dsimp only; rw [hi]⟩
      · obtain ⟨t0, ht0, rfl⟩ := mem_image.mp hrT'
        obtain ⟨i, hi⟩ := hcover t0 (mem_insert_of_mem (mem_union_right _ ht0))
        exact ⟨i, by dsimp only; rw [hi]⟩

theorem mapT_comp_mem (g1 g2 : Fin 24) (T : Finset (Finset (Fin 7))) :
    ∃ g3 : Fin 24, mapT g1 (mapT g2 T) = mapT g3 T := by
  have hgrp : ∀ a b : Fin 24, ∃ c : Fin 24, ∀ x : Fin 7, aut7Fun a (aut7Fun b x) = aut7Fun c x := by
    decide +kernel
  obtain ⟨g3, hg3⟩ := hgrp g1 g2
  refine ⟨g3, ?_⟩
  ext t
  simp only [mapT, mem_image]
  constructor
  · rintro ⟨_, ⟨t0, ht0, rfl⟩, rfl⟩
    refine ⟨t0, ht0, ?_⟩
    ext x
    simp only [mem_map_equiv]
    have : (aut7Perm g2).symm ((aut7Perm g1).symm x) = (aut7Perm g3).symm x := by
      apply (aut7Perm g3).injective
      rw [Equiv.apply_symm_apply]
      show aut7Fun g3 _ = x
      rw [← hg3]
      change (aut7Perm g1) ((aut7Perm g2) ((aut7Perm g2).symm ((aut7Perm g1).symm x))) = x
      simp
    rw [this]
  · rintro ⟨t0, ht0, rfl⟩
    refine ⟨t0.map (aut7Perm g2).toEmbedding, ⟨t0, ht0, rfl⟩, ?_⟩
    ext x
    simp only [mem_map_equiv]
    have : (aut7Perm g2).symm ((aut7Perm g1).symm x) = (aut7Perm g3).symm x := by
      apply (aut7Perm g3).injective
      rw [Equiv.apply_symm_apply]
      show aut7Fun g3 _ = x
      rw [← hg3]
      change (aut7Perm g1) ((aut7Perm g2) ((aut7Perm g2).symm ((aut7Perm g1).symm x))) = x
      simp
    rw [this]

set_option maxRecDepth 4000 in
def db_0_0 : OTree Clause :=
  .n (.o8 [70,128,72] [9,17,25,27,33,39,47,51,57,59,65,69] [32,46,58,73,111] [44,42,3,5,11,13,21,23,25,27,51,53,57] [36,74,194,191,44,52,41,55,32,31,28,27,23,21,19,15,13,7,5] [187,191,189,50,38,56,36,42,52,16] [194,94,64,348,58,191,34,198,30,50,16] [64,30,40,57,46,7]) (.o8 [128,188,132] [30,40,50,52,64] [40,44,187,191,229,245,283] [73,44,56,52,46,42,54,34,28] [351,145,300,78,48,243,75,42,52] [352,189,48,40,56,50,36,80] [73,189,191,58,34,46] []) (.o8 [186,254,200] [30,32,52,54,58] [40,131,141,145,255] [199,143,129,189,56] [81,35,47,40,55,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [301,77,356,75,304,353,244,303,242,34,42,44,38,52,8] [248,145,356,134,136,242,30,36,40] []) (.o8 [250,462,292] [5,13,19,23,27,33,35,37,51,55,57,61] [16,40,137,141,143,145,435,489] [81,253,79,107,191,128,75,73,66,34,36,54,32,28] [42,54,41,47,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [35,50,52,17,7] [63,39,50,7] []) (.o8 [36,42,46,58] [3,11,19,21,25,31,33,35,39,41,43,47] [8,44,50,62,197,473] [128,190,62,48,52,36,54,32,28] [56,66,62,55,43,190,81,41,47,32,30,28,25,21,19,11,9,7,5,3] [132,186,191,189,56,30,40,36,44,50,8] [35,49,45,69,63,57,41,30,38,50] []) (.o8 [1,3,5,7,9,37,43,49,55,59,65,67,69] [3,11,19,21,25,33,37,39,43,45,47,49] [42,44,50,52,75,119,121,123,247,283,425] [61,49,3,5,7,9,37,47,59,65,67,69] [189,44,66,191,57,43,52,80,41,47,32,30,28,27,25,21,19,17,11,9,3] [42,37,17,7] [61,49,69,53,63,41,45,57] []) (.o8 [34,40,48,52,56] [28,197] [28,58,481] [62,129,296,75,81,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [27,23,3,5,7,9,11,13,15,17,19,21] [54,59,46,30,42,57,37,35,33,50,7] [187,78,73,191,64,38] []) (.o8 [1,11,13,15,41,45,49,53,57,61,63,69] [40,42,48,117] [34,38,50,62,191,225,379,391] [53,41,46,54,32,31,28,27,23,21,19,17,15,13,11,7,5] [81,189,191,36,62,54,48,38,34,50,16] [83,200,191,58,48,30,56,42,40,50,16] [48,37,7] [])
set_option maxRecDepth 4000 in
def db_0_1 : OTree Clause :=
  .n (.o8 [70,164,106] [9,25,27,29,33,39,45,47,57,59,63,65] [8,73,77,85,189,199,315] [189,78,242,75,73,44,46,56,40,36,28] [76,244,200,191,80,42,52,32] [56,36,42,52,47,33,31,16,15,13,11,7,5,3] [187,320,134,492,302,58,54,48,44,196,30,40,50,16] [40,56,44,7]) (.o8 [128,230,174] [30,42,50,52,62] [28,62,131,141,165] [78,137,135,189,191,75,73,56,62,44,36,42,54,34,28] [351,300,78,243,48,75,42,52] [82,304,354,36] [197,191,198,59,45,30,46,39,50,7] []) (.o8 [188,306,200] [30,34,50,52,60] [30,38,50,187,223] [81,191,75,73,62,56,52,42,46,36,34,28] [301,188,296,191,58,36,32] [354,307,52,297,244,188,191,34,44] [250,129,398,351,190,143,62,138,48,302,196,199,30,40,16] []) (.o8 [296,350,300] [5,13,19,23,27,33,35,51,55,57,59,61] [16,62,399,401,445] [189,352,199,191,32] [53,54,79,191,81,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [251,242,187,191,60,56,40,42,44,50,80] [37,58,47,30,50,7] []) (.o8 [36,42,54,58] [3,11,19,21,25,31,33,35,41,43,45,47] [16,40,50,247,253,269,401,403,425,489] [350,165,248,133,143,296,137,141,52,40,36,28] [76,189,56,80] [186,83,198,50,8] [34,348,61,198,190,45,37,47,50,7] []) (.o8 [1,3,5,7,9,43,47,49,55,59,65,67,69] [6,12] [8,38,433] [61,59,3,5,7,37,47,43,49,55,65,69] [69,45,67,63,55,43,52,40,47,32,30,39,51,65,27,25,17,9,7,5,3] [191,189,66,56,48,30,50,38,8] [33,57,19,23,27,61,55,37,59,31] []) (.o8 [34,44,52,56,62] [297,307,357] [16,50,52,141,143,179] [243,77,143,128,79,431,469,296,194,56,48,34,42,62,74,191,54,28] [76,189,81,48,42,34,56,50,16] [254,237,121,54,86,200,50] [200,186,123,80,195,302,348,34,52,36,38,16] []) (.o8 [8,38,44,50,62] [40,42,48,247,287] [42,48,54,77,299,333,339] [81,34,62,52,46,54,32,28] [39,35,57,41,53,47,33,31,25,23,27,19,13,11,5,3] [305,298,46,30,50,16] [188,128,190,34] [])
set_option maxRecDepth 4000 in
def db_0_2 : OTree Clause :=
  .n (.o8 [72,198,84] [9,25,27,29,33,39,45,57,59,63,65,69] [46,73,87,195,201] [188,194,54,196] [131,286,171,141,357,143,135,243,48,36,52] [194,50,38,34,57,36,42,52,47,33,16,27,9] [190,64,48,58,34,199,30,40,50,16] []) (.o8 [130,262,152] [38,42,50,52,54] [34,44,129,133,189,225,335] [134,200,303,139,75,56,36,42,54] [79,75,191,86,42,46,32,250] [188,50,38,36,8] [190,199,30,34,46,40,50,16] []) (.o8 [190,380,234] [30,36,50,54,56] [50,197,199] [441,391,248,403,348,171,243,137,300,145,141,143,353,139,135,62,56,52,42,46,36,28] [79,48,58,62,80,36,52,40,32,28] [187,191,48,54,34,44,50,38,52,8] [352,187,62,58,138,48,199,30,36,40,50,16] []) (.o8 [298,400,304] [30,32,36,40,44] [30,32,62,131,135,167,169,245,277,391] [143,76,190,128,75,73,44,62,34,36,54,32,28] [189,75,36,48,66,62,56,79,191,81,32,30,28] [187,191,60,56,30,40,42,44,50,8] [63,45,190,37,47,30,50,7] []) (.o8 [36,42,58,68] [3,11,19,21,25,31,33,37,39,41,45,47] [28,42,46,75,107,249,285] [76,136,296,143,306,75,141,52] [353,128,77,189,86,451,79,36,48,56,191,66,62,139,32,30,28] [132,186,296,191,189,298,62,30,36,44,50,8] [198,190,45,37,47,50,7] []) (.o8 [16,34,40,44,52] [16,28] [8,42,455] [45,69,11,13,15,17,35,41,61,67,53] [242,73,79,245,306,191,75,480,58,40,466,32,250] [188,245,38,30,50] [35,49,41,19,25,31,33,47,43] []) (.o8 [40,44,48,60,62] [58,60,68] [28,32,40,52,54,327,331,489] [133,143,82,193,137,141,79,243,296,431,189,73,469,384,56,34,246,66,42,460,54,32] [78,77,16,191,112,54,42,38,34,198,50] [61,30,57,42,36,44,35,41,33,50,7] [190,54,48,52,44,36,38,50,16] []) (.o8 [16,38,44,50,56] [36,48,77,299,339] [16,34,431,449,469] [34,75,190,81,52,46,54,32,28] [56,69,67,61,44,37,49,50,47,16,9,7,5,3] [35,37,42,39,50,7] [188,78,54,194,200,30] [])
set_option maxRecDepth 4000 in
def db_0_3 : OTree Clause :=
  .n (.o8 [74,252,84] [17,25,27,29,33,39,45,47,59,63,65,69] [36,42,75,77,243,281,333] [40,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [243,62,48,56,36,75,191,42,81,52,32,28] [194,44,50,40,35,57,36,42,52,33,31,16,27,19,13,5] [72,198,58,16] []) (.o8 [132,304,140] [40,42,50,54,62] [44,56,189,191,297,335,385] [76,82,137,135,191,189,74,73,56,44,36,454,42,460,54,34,196] [79,191,75,42,46,32,28] [41,44,33,38,43,36,52,8,7] [139,190,198,31,34,46,37,43,39,7] []) (.o8 [194,430,224] [32,34,52,54,56] [38,251,255] [441,280,471,171,189,300,187,130,145,141,143,353,139,135,191,62,56,52,42,46,36,34,28] [199,72,79,190,58,32] [353,357,304,242,187,190,137,348,54,34,44,38,8] [190,84,194,58,200,196,30,36,50] []) (.o8 [302,454,332] [30,34,36,38,48] [30,32,34,48,62,391,519] [86,143,76,34] [56,43,55,79,191,81,41,47,32,30,28,25,23,21,19,15,11,9,7,5,3] [55,43,37,44,35,39,17,7] [56,45,37,47,30,50,7] []) (.o8 [36,46,54,58] [3,11,19,21,25,31,33,37,41,43,45,49] [28,42,52,62,249,441,445] [76,489,116,106,52,40,54,32,28] [189,79,48,34,58,191,66,62,80,32,30,28] [187,302,145,128,133,296,77,189,191,30,48,40,36,62,50,8] [188,198,191,34,58,42,52,38,50,16] []) (.o8 [16,34,40,52,56] [6,9] [54,131,141,143,181,247,253,401,403] [63,69,11,13,15,17,35,49,67,41,57] [54,66,69,45,53,41,46,32,28,17,15,13,11] [352,247,288,297,137,320,141,145,73,252,242,189,48,42,30,56,44,16] [43,35,37,31,19,25,45,41,33] []) (.o8 [44,48,52,62,66] [46,48,68] [46,40,3,5,11,13,21,23,25,27,51,55,57,59] [62,81,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [75,141,320,129,77,194,83,131,197,54,42,16] [191,62,60,30,42,36,44,50,16] [194,190,54,34,48,52,46,38,50,16] []) (.o8 [16,38,46,50,64] [36,48,133,171,299,339] [42,54,245,253,355,357,383,491] [72,198,54,196] [76,73,189,82,64,198,50] [197,132,129,242,187,56,50,16] [45,47,35,7] [])
set_option maxRecDepth 4000 in
def db_0_4 : OTree Clause :=
  .n (.o8 [76,304,82] [28,30,42,52,54] [30,36,54,77,109] [299,82,143,77,141,86,52,36,54,34] [243,34,62,57,36,75,191,42,81,45,47,52,41,32,31,28,27,25,21,19,17,11,9,3] [4] [73,189,199,48,58,30,46,16] []) (.o8 [134,352,138] [7,15,21,23,29,31,41,43,53,63,65,67] [56,129,139,143,199] [56,44,52,55,41,34,31,28,23,21,15,7] [84,191,86,34,46,32] [30,34,43,38,37,52,8,7] [81,63,65,190,198,47,36,39,7] []) (.o8 [198,490,230] [34,36,50,52,58] [32,353,357] [302,195,129,252,142,353,139,78,75,62,52,454,42,46,36,34,250] [72,84,86,32] [405,353,48,44,8] [194,129,252,354,251,242,187,191,63,59,133,44,196,199,30,47,35,36,40,39,7] []) (.o8 [326,642,338] [30,36,38,44,48] [42,3,5,11,13,21,23,25,27,51,53,55] [128,191,73,44,62,66,34,36,54,32,28] [188,245,194,58,191,32,30,250,196] [136,153,56,44,50,8] [306,237,242,189,298,54,48,200,30,38,50] []) (.o8 [36,48,54,68] [3,11,19,21,25,31,33,41,43,45,47,49] [28,42,46,351,377] [199,303,32] [53,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [191,30,48,40,36,56,62,50,8] [190,399,196,42,348,16] []) (.o8 [16,34,44,52,66] [71] [42,46,62,129,175,177,193,231] [45,57,11,13,15,17,41,67,53,49,69] [352,302,30,250] [244,128,191,189,54,48,42,30,56,44,50,16] [56,63,35,7,19,27,29,33,39,42,36,41] []) (.o8 [1,11,13,15,17,35,41,45,57,63,67,69] [8,68] [38,48,52,131,135,141,173,245,287,355,381,477] [79,48,137,243,296,74,42,52,54] [34,67,56,41,53,47,33,31,16,15,13,11,7,5,3] [357,242,137,128,78,73,441,86,198,30,52,404,456,48,46,42,50] [198,60,42,34,52,46,38,50,16] []) (.o8 [16,44,46,50,56] [133,137,143,299,301,403] [8,50,54,189,199,237,315] [75,81,45,37,43,52,40,46,54,32,31,28,25,21,19,17,15,13,11,3] [56,36,55,42,34,39,50,40,53,31,16,15,21,7] [54,37,42,39,50,7] [40,56,45,35,7] [])
set_option maxRecDepth 4000 in
def db_0_5 : OTree Clause :=
  .n (.o8 [78,356,84] [28,40,52,54,62] [54,301,305] [302,80,75,54,250] [75,191,42,81,47,41,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [188,79,191,50,38,36,8] [197,188,53,48,198,30,35,37,39,50,7] []) (.o8 [136,426,166] [7,15,21,23,31,39,41,43,51,55,65,67] [16,129,135,145,191,201,371] [75,73,44,62,58,52,42,36,34,28] [113,79,77,36,34] [191,189,348,34,56,42,50,38,52,8] [73,193,125,64,56,242,189,348,187,36,40] []) (.o8 [242,302,250] [5,13,19,23,27,31,33,35,53,55,57,59] [36,34,5,7,13,15,19,21,27,29,39,43] [129,143,135,139,190,62,56,42,46,34,28] [81,46,40,55,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [353,190,298,48,44,50,38,8] [58,63,30,39,50,7] []) (.o8 [350,442,384] [32,34,36,40,44] [32,56,139,143,145,169,513] [81,134,348,79,143,75,62,52,128,191,36,54,32,28] [75,136,86,129,200,356,419,247,36,62,48,52,79,191,81,32,30,28] [352,356,297,131,250,189,191,56,54,48,30,40,44,50,8] [198,190,45,33,36,59,47,30,38,7] []) (.o8 [42,46,54,60] [3,11,19,21,25,31,35,37,39,43,47,49] [34,42,52,60,175] [132,76] [130,405,401,73,356,280,77,79,296,36,48,164,191,52,75,32,30,28] [128,297,132,460,54,77,178,79,191,189,42,44,40,34,50,139] [188,197,191,198,48,58,52,36,38,50,16] []) (.o8 [16,40,44,52,56] [48,135,349] [16,62,135,141,145,355,371,391,519] [45,63,11,13,15,35,41,67,57,49,69] [69,45,67,63,42,52,41,30,51,27,25,23,21,17,15,13,11,9,7,5,3] [252,297,128,191,189,54,48,42,30,56,44,50,16] [49,37,35,19,25,45,39,33,31] []) (.o8 [1,11,13,15,17,35,41,57,61,63,67,69] [68,137,139,399] [30,48,54,75,109,247,287,419] [34,44,67,43,52,37,47,54,32,65,9,7,5,3] [305,198,189,191,36,38,50] [72,301,198,56] [190,60,16,40,36,46,38,50] []) (.o8 [16,44,50,58,62] [50,54,73,75,121,187,237] [30,44,50,52,60,335,493] [84,78,164,60,62,42,36,191,81,44,52,32,28] [34,53,47,33,31,15,13,11,9,7,5,3] [42,39,50,7] [192,141,137,175,200,196,42,145] [])
set_option maxRecDepth 4000 in
def db_0_6 : OTree Clause :=
  .n (.o8 [80,452,116] [30,38,42,50,54] [36,301,307] [188,75,72,54,196] [43,45,47,52,41,55,32,31,28,25,23,21,19,15,11,9,7,5,3] [50,42,36,52,17,7] [48,198,30,35,37,39,50,7] []) (.o8 [140,466,168] [7,15,21,23,39,41,43,51,55,63,65,67] [30,34,131,133,167,243,279] [186,226,243,327,441,300,194,77,75,62,56,52,42,36,28] [36,34,47,52,40,32,39,51,65,27,25,17,9] [248,278,357,497,244,34,48] [299,130,321,76,242,403,75,187,143,73,58,50,16] []) (.o8 [244,352,250] [5,13,19,23,27,31,33,37,51,55,59,61] [34,46,62,135,139,145,177,353,391,449,519] [43,55,41,34,33,31,28,25,23,21,19,15,11,7,3] [189,245,143,248,246,480,58,191,139,474,46,52,40,32,250] [35,38,52,17,7] [138,63,198,30,39,50,7] []) (.o8 [376,644,388] [34,36,38,46,48] [28,56,62,199,499] [79,143,75,62,48,52,128,191,36,54,32,28] [354,348,66,78] [136,300,189,56,194] [45,47,30,50,7] []) (.o8 [46,48,54,60] [3,11,19,21,25,31,37,39,41,43,45,49] [36,42,48,52,405,441,509] [168,110] [128,277,131,135,143,428,136,352,73,303,79,296,36,164,62,191,52,75,32,30,28] [44,50,39,17,7] [49,69,41,67,53,45,63,57] []) (.o8 [16,40,48,52,62] [54,75,77,243] [30,40,42,44,50,379,507] [49,63,11,13,15,45,69,35,57,67,61] [299,60] [191,189,54,48,42,30,56,44,50,16] [32,39,7,19,23,25,27,29] []) (.o8 [1,11,13,15,17,41,45,49,57,61,63,69] [52,54,77,123,299] [42,40,3,5,11,13,21,23,25,27,51,55] [296,355,134,131,52,32,250] [77,243,302,249,199,194,189,79,191,66,54,44,36,16] [191,48,62,56,30,36,42,50,16] [35,50,7] []) (.o8 [28,32,44,46,62] [28,73,75,107,187,195,249] [8,48,54,56,403,443,497] [243,56,66,42,75,36,191,81,44,52,32,28] [196,242,189,44,54,56,36,42,50,40,16] [83,350,223,76,242,191,58,54,187,30,50] [357,244,78,30,42,36] [])
set_option maxRecDepth 4000 in
def db_0_7 : OTree Clause :=
  .n (.o8 [84,492,118] [30,40,42,50,52] [52,62,187,189,235,243,341] [191,81,75,73,44,56,52,46,42,54,34,28] [131,248,305,351,141,135,405,145,300,243,68,62,34,36,356,139,42,52,28] [189,30,44,56,62,42,36,52,8] [190,250,198,58,30,34,46,50,16] []) (.o8 [144,510,180] [30,32,34,54,56] [34,40,52,135,381] [280,139,252,143,128,81,191,75,73,62,56,52,42,46,36,34,28] [79,299,189,193,76,58,36,191,81,52,40,32,28] [135,297,188,191,34,44] [45,200,138,30,198,47,39,50,7] []) (.o8 [246,404,254] [5,13,19,23,27,31,33,53,55,57,59,61] [28,52,56,243,253,289,327] [298,195,134,306,79,191,141,399,75,44,66,34,54,32,196] [76,193,248,129,399,79,243,190,80,52,32] [242,196,352,48,56,30,42,44,50,52,8] [63,30,39,50,7] []) (.o8 [8,36,48,54] [3,11,19,21,25,31,33,35,37,39,43,49] [44,62,353,355,391,473,519] [143,75,129,191,62,44,48,52,36,54,32,28] [244,296,189,136,73,145,300,129,200,419,247,77,62,36,48,52,78,466,32,30,250,196] [56,54,48,30,40,44,50,8] [190,37,30,50,7] []) (.o8 [1,3,5,7,9,37,43,47,49,55,65,67,69] [3,11,19,21,25,33,35,37,39,43,45,47] [28,42,52,131,135,141,165,175,245,355,377,381] [61,43,3,5,7,9,37,47,67,59,55,65] [87,73,136,79,188,36,48,164,62,191,52,109,75,32,30,28] [37,39,17,7] [55,61,51,19,23,27,59,35,33,37] []) (.o8 [16,44,48,52,62] [44,129,135,191] [36,46,451,495] [79,143,34,42,296,75,54] [56,66,69,52,41,46,32,30,28,17,15,13,11] [140,248,254,79,137,145,54,48,42,30] [69,40,61,45,47,50,7] []) (.o8 [1,11,13,15,35,41,45,53,57,63,67,69] [52,54,66,181] [30,36,50,58,243,281,291] [76,351,296,306] [79,244,242,304,36,54,34] [189,73,191,187,194,84,60,58,30,44,42,50] [40,47,37,7] []) (.o8 [28,32,46,56,62] [64,249,251] [34,38,50,52,243,279,329] [84,141,74,52] [57,36,5,42,35,53,33,31,23,27,19,13] [60,34,47,37,43,40,39,7] [355,296,77,78,30,42] [])
def db0 : OTree Clause := .n db_0_0 db_0_1 db_0_2 db_0_3 db_0_4 db_0_5 db_0_6 db_0_7

set_option maxRecDepth 4000 in
def db_1_0 : OTree Clause :=
  .n (.o8 [70,130,74] [9,17,25,27,33,39,47,51,59,63,65,69] [32,36,58,77,111] [41,37,35,33,31,39,51,27,25,23,21,19,13,11,5,3] [56,37,42,44,47,52,41,55,32,31,28,25,23,21,19,15,11,7,3] [194,189,348,50,38,56,36,42,52,16] [399,195,58,198,16] [188,77,58,129,62,30,40,46,7]) (.o8 [128,190,134] [30,40,50,52,66] [40,62,187,191,229,245,391] [46,42,54,41,34,33,31,28,27,25,23,21,19,13,11,5,3] [191,77,36,353,75,139,42,45,47,52,41,55,32,31,28,27,25,23,21,19,17,15,13,11,9,7,3] [303,354,189,40,56,50,36,8] [58,30,34,46,40,50,16] []) (.o8 [186,278,224] [30,32,52,54,60] [40,135,141,145,355] [280,252,143,81,191,75,73,62,56,52,42,46,36,34,28] [79,143,137,87,300,198,306,133,191,48,480,58,139,52,32,196] [249,356,75,198,353,244,191,42,44,52,139] [108,141,145,245,143,129,401,94,192,44,187,191,30,198,40,50,16] []) (.o8 [252,492,282] [5,13,19,23,27,33,35,37,51,55,59,61] [16,50,62,499] [298,134,306,253,79,191,128,399,75,44,66,34,54,32,196] [247,66] [44,50,52,17,7] [39,50,7] []) (.o8 [36,42,46,60] [3,11,19,21,25,31,33,35,39,41,43,49] [8,44,50,60,62,239,463] [82,76,143,52] [53,81,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [191,189,56,30,40,43,36,44,50,8,7] [30,50,7] []) (.o8 [1,3,5,7,9,37,43,49,59,61,65,67,69] [3,11,19,21,25,33,37,41,43,45,47,49] [8,137,139,141,143,145,153] [61,59,3,5,7,9,37,47,67,55,65,69] [44,66,191,57,43,52,80,41,47,32,30,28,27,25,21,19,17,15,13,11,9,3] [302,191,186,301,246,60,30,44,38,8] [67,49,63,41,69,61,57,45] []) (.o8 [34,40,48,52,62] [28,251] [34,36,54,66,113] [75,191,81,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [27,21,3,5,7,9,11,13,15,17,19] [191,129,73,46,44] [194,198,64,34,48,52,36,38,50,16] []) (.o8 [1,11,13,15,41,45,49,53,57,63,67,69] [42,48,66] [34,38,50,54,62,279,469] [36,52,41,46,54,32,31,28,23,21,17,15,13,11,7] [139,62,16] [200,191,58,48,30,56,42,40,50,16] [45,35,40,37,7] [])
set_option maxRecDepth 4000 in
def db_1_1 : OTree Clause :=
  .n (.o8 [70,166,108] [9,25,27,29,33,39,45,47,57,59,63,69] [58,77,85,301] [77,75,73,54,44,46,56,40,36,28] [59,57,37,44,47,52,41,55,32,31,28,27,23,21,19,15,13,9,7,5,3] [357,244,242,34,36,42] [129,58,54,48,44,199,30,40,50,16] [56,35,7]) (.o8 [128,236,180] [30,42,50,52,66] [16,62,139,141] [77,244,79,75,36,54] [145,243,191,58,62,48,34,80,42,52,32,28] [77,356,301,297,36] [250,196,191,198,59,45,30,46,40,39,7] []) (.o8 [188,330,228] [30,34,50,54,56] [30,50,189,191,223,297,379] [82,194,187,243,288,128,252,143,80,78,75,62,56,52,42,46,36,34,28] [84,79,191,48,58,62,80,36,52,40,32,28] [304,188,187,191,34,44,38,52] [190,62,58,138,48,199,30,40,50,16] []) (.o8 [296,352,302] [5,13,19,23,27,33,35,53,55,57,59,61] [30,36,427,471] [188,200,75,73,54,32,28] [54,79,191,81,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [189,401,303,297,247,242,79,56,30,40,42,44,50,8] [35,53,36,33,45,57,69,63,58,47,43,41,7] []) (.o8 [36,42,54,60] [3,11,19,21,25,31,33,35,41,43,45,49] [30,40,50,56,297,331,379,385] [138,247,52,460,54,250] [189,79,58,48,56,191,80,32] [76,191,189,55,62,49,30,43,36,44,50,8,7] [348,61,198,190,45,37,47,50,7] []) (.o8 [1,3,5,7,9,43,47,55,59,61,65,67,69] [8,14] [38,50,487,507] [69,43,3,5,7,37,47,67,59,55,65,49] [36,45,63,52,47,32,30,39,51,65,27,25,17,9] [187,302,190,189,351,246,56,48,30,50,38,194,80] [43,49,41,19,25,33,45,31,47] []) (.o8 [34,44,52,56,66] [62,73,75,127,187,193,247] [16,40,44,141,145,473] [242,296,42,54,32,250] [250,297,244,278,469,189,194,191,38,34,478,56,16] [190,189,52,54,30,48,46,44,50,16] [61,45,47,50,7] []) (.o8 [16,32,38,44,50] [66,83,401] [34,54,56,243,247,253,279,289,299,403] [62,43,37,52,41,46,54,32,31,28,25,21,19,11,3] [62,38,35,50,41,53,47,33,31,16,27,19,13,11,5,3] [188,304,46,138,198,56,42,40,50] [190,58,16,64,34,52,40,46] [])
set_option maxRecDepth 4000 in
def db_1_2 : OTree Clause :=
  .n (.o8 [72,200,86] [9,25,27,29,33,39,47,51,57,59,63,69] [46,81,87] [73,54,44,46,56,52,40,36,28] [404,171,355,296,189,141,84,78,243,77,62,48,56,36,75,42,52,32,28] [41,34,57,36,42,52,47,33,15,13,11,9,7,5,3] [72,64,196,16] []) (.o8 [130,276,168] [38,42,50,52,62] [32,34,129,135,169,191,225] [191,75,73,56,62,44,36,42,54,34,28] [351,78,81,42,46,28] [45,33,36,52,17,7] [250,191,199,30,46,40,50,16] []) (.o8 [190,382,236] [30,36,50,54,58] [50,251,253] [194,384,440,248,403,302,243,187,137,189,297,245,145,143,350,80,77,75,56,52,42,34,28] [62,80,36,35,47,40,55,32,31,28,27,25,23,21,19,13,11,5,3] [250,302,54,80] [187,62,58,138,48,199,30,36,40,50,16] []) (.o8 [298,404,306] [30,32,36,42,44] [32,34,133,139,143,169,303,449] [128,75,73,44,62,66,34,36,54,32,28] [400,417,399,62,56,32,28] [191,60,56,30,40,42,44,50,8] [45,190,37,47,30,50,7] []) (.o8 [36,42,60,64] [3,11,19,21,25,31,33,37,39,41,45,49] [36,46,56,85,125,403,443,495] [79,403,296,143,80,75,401,141,68,52,40,36,54,32,250] [128,77,189,86,451,79,36,48,56,191,66,62,139,32,30,28] [191,189,60,62,30,40,43,36,44,50,8,7] [40,52,37,47,50,7] []) (.o8 [16,34,40,44,60] [20,22] [44,42,38,3,5,11,13,21,23,25,27,53,57] [63,45,11,13,15,17,35,41,69,57,61] [243,300,136,305,75,52,30] [56,37,17,7] [49,37,47,19,25,39,33,35,43] []) (.o8 [40,44,52,56,62] [58,129,133,183,189,193,299] [28,32,40,44,46,377] [354,132,77,143,400,137,79,243,296,431,44,34,246,66,42,54,32] [81,196,191,48,54,42,38,34,56,50,16] [129,187,191,62,42,44] [48,47,50,7] []) (.o8 [16,38,44,50,58] [34,36,79,113,349] [56,137,139,143,399,403,443] [82,356,76,355,145,52,40] [198,189,194,84,58,54,42,34,50] [56,47,65,55,67,30,34,37,40,50,7] [351,398,137,135,191,145,200,44,46] [])
set_option maxRecDepth 4000 in
def db_1_3 : OTree Clause :=
  .n (.o8 [74,254,86] [17,25,27,29,33,39,47,51,57,59,65,69] [30,36,75,79,109,245,281] [242,300,195,188,73,62,28] [56,36,75,191,42,81,45,47,52,41,55,32,31,28,25,23,21,19,15,11,7,3] [39,36,42,47,33,31,15,13,11,9,7,5,3] [189,187,250,75,73,58,50] []) (.o8 [132,306,144] [40,42,52,54,64] [32,34,56,189,225] [301,79,73,56,62,44,36,42,54,34,28] [298,302,137,129,195,188,139] [304,354,79,191,189,50,38,36,52,194] [190,198,37,39,50,7] []) (.o8 [194,434,228] [32,34,52,54,58] [28,353,355,377] [302,194,471,171,288,189,300,187,130,145,141,143,80,77,135,191,75,62,56,52,42,46,36,34,28] [79,190,77,58,36,32] [303,187,48,54,34,44,50,38,52,8] [129,187,66,58,44,199,30,36,40,50,16] []) (.o8 [302,456,338] [30,34,38,44,48] [28,30,447] [134,139,87,143,133,190,129,75,73,112,66,34,54,32,28] [44,62,53,57,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [378,178,79,48,438] [188,109,419,200,244,194,192,54,48,34,30] []) (.o8 [36,46,54,66] [3,11,19,21,25,31,33,37,41,43,47,49] [34,36,42,52,349,381] [296,143,75,247,81,401,134,52,40,36,54,32,28] [243,79,48,34,58,191,66,62,80,32,30,28] [186,128,200,30,40,50] [198,191,34,58,42,52,38,50,16] []) (.o8 [16,34,40,52,62] [14,7,9,17] [34,42,54,131,175,181,247,279] [63,49,11,13,15,17,35,41,61,67,69] [81,191,60,34,62,246,46,32,30,28] [244,288,297,137,145,73,196,252,191,242,189,54,48,42,30,478,56,44,16] [49,43,33,19,25,39,35,31,45] []) (.o8 [1,11,13,15,17,35,41,45,49,53,57,69] [46,129,135,177,191,193,349] [40,48,52,60] [81,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [79,191,48,54,42,38,34,56,50,16] [30,44,41,39,50,7] [190,54,34,48,52,46,38,50,16] []) (.o8 [16,38,46,50,68] [34,36,135,171,349] [42,54,491,511] [34,69,59,37,67,43,52,40,46,54,32,65,9,7,5,3] [187,73,191,189,64,138,198,56,36,34,50,40] [56,37,42,39,50,7] [40,44,47,7] [])
set_option maxRecDepth 4000 in
def db_1_4 : OTree Clause :=
  .n (.o8 [76,306,86] [28,30,42,52,62] [36,42,54,77,333] [77,137,128,78,86,75,189,62,52,36,54,34,28] [36,75,191,42,81,45,47,52,41,55,32,31,28,27,25,23,21,19,17,15,13,11,9,7,3] [2] [58,30,35,37,39,50,7] []) (.o8 [134,354,140] [7,15,21,23,29,31,41,43,55,63,65,67] [16,133,139,143,303,321] [57,59,42,47,36,55,33,31,39,51,65,27,25,23,19,17,13,9,5] [72,75,194,81,62,28] [34,43,45,33,38,52,17,7] [190,30,198,47,36,39,7] []) (.o8 [198,496,232] [34,36,50,52,60] [30,243,253,305] [252,142,80,78,75,62,56,52,42,46,36,34,28] [82,78,145,40] [353,244,79,48,60,30,44,50,38,52,8] [195,63,59,81,57,47,39,7] []) (.o8 [348,398,352] [30,36,38,46,48] [42,32,30,7,9,15,17,21,23,25,27,45,47] [191,73,44,62,66,34,36,54,32,28] [44,52,57,55,79,191,81,41,47,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [153,143,245,134,145,196,189,242,56,30,40,44,50,8] [129,269,354,131,197,187,44,191,16] []) (.o8 [36,48,58,64] [3,11,19,21,25,31,35,37,39,41,43,45] [28,32,52,56,399,403,417,421,459] [191,44,68,52,40,36,54,32,28] [76,79,299,296,68,36,62,52,80,32,30,250,196] [79,135,190,48,56,62,438,50,194] [45,37,47,50,7] []) (.o8 [16,34,48,52,56] [68,73,193] [16,46,135,137,145,177,351,371] [61,45,11,13,15,17,41,53,49,63,69] [111,141,145,73,395,344,239,349,405,135,77,189,355,60,66,474,46,466,32,30,196] [77,350,125,78,297,404,436,137,143,73,191,189,348,56,44,16] [41,34,7,19,27,29,39] []) (.o8 [1,11,13,15,17,35,41,45,61,63,67,69] [16,68,95] [16,34,38,48,52,145,173,509] [44,74,42,191,81,63,52,41,37,47,54,32,31,39,51,65,250,196,27,25,21,19,17,11,9,3] [67,56,41,53,47,33,31,16,15,13,11,7,5,3] [196,403,137,128,73,441,145,198,52,48,46,16] [37,50,7] []) (.o8 [16,44,46,50,58] [60,133,137,143,301] [8,38,44,50,201,507] [81,45,37,43,52,40,46,54,32,31,28,25,21,19,17,15,13,11,3] [198,191,58,138,189,42,34,50,40] [138,458,191,52,58,46,34,40] [296,370,352,56,16] [])
set_option maxRecDepth 4000 in
def db_1_5 : OTree Clause :=
  .n (.o8 [78,370,94] [28,40,52,54,66] [42,75,83,249] [77,306,355,79,75,36,54] [84,243,74,52] [250,352,80,42] [188,53,48,198,30,35,37,39,50,7] []) (.o8 [136,428,168] [7,15,21,23,31,39,41,43,51,63,65,67] [44,129,139,145,201] [73,44,62,58,52,42,36,34,28] [143,305,377,134,449,169,296,139,34,52,32,28] [189,348,34,56,42,50,38,52,8] [45,53,59,187,200,197,138,30,47,39,50,7] []) (.o8 [242,306,254] [5,13,19,23,27,31,33,35,53,55,57,61] [28,42,46,73,107,195,231] [143,75,73,62,56,52,42,46,36,34,28] [76,72,56] [188,200,190,30,50] [243,251,196,81,198,30,46,36,40,50,16] []) (.o8 [350,444,390] [32,34,36,42,44] [28,32,56,62,201,513,519] [296,377,306,134,79,143,75,48,52,141,36,54,28] [62,45,52,57,43,55,79,191,81,41,47,32,30,28,27,25,21,19,17,11,9,7,5,3] [145,353,356,131,141,250,56,48,40,44,50,8] [190,45,47,30,50,7] []) (.o8 [42,46,54,68] [3,11,19,21,25,31,35,37,41,43,45,47] [28,32,46,60,62,239,463,645] [134,78] [247,277,83,128,84,245,86,401,302,77,296,348,62,191,52,80,32,30,28] [56,191,189,42,37,44,40,34,50,33,17,7] [197,191,198,48,58,52,36,38,50,16] []) (.o8 [16,40,44,52,60] [0] [16,42,137,141,143,145,175,491,595] [63,45,11,13,15,35,41,67,53,57,61] [42,52,41,46,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [297,128,191,189,54,48,42,30,56,44,50,16] [49,35,37,19,25,39,33,47,41] []) (.o8 [1,11,13,15,17,35,45,49,57,63,67,69] [16,68,137] [30,48,54,77,109,299,339,419] [128,139,165,79,194,143,58,296,191,32,28] [186,194,198,54] [191,56,30,52,48,46,42,50,16] [138,198,194,191,40,36,52,46,38,50] []) (.o8 [16,44,50,58,64] [50,58,73,75,121,187,291] [8,44,50,56,129,139,153,179] [78,164,60,62,42,36,191,81,44,52,32,28] [82,76,145,252,242,54,36,42,40] [56,47,37,39,50,7] [350,193,141,137,304,254,175,244,371,75,78,189,73,187,441,77,52,62,42,86,56,16] [])
set_option maxRecDepth 4000 in
def db_1_6 : OTree Clause :=
  .n (.o8 [80,458,122] [30,38,50,52,54] [36,351,357] [75,72,46,54,34,28] [280,471,405,403,401,135,130,376,62,34,36,42,52,28] [186,128,251,62,42,8] [250,54,73,138,46,40] []) (.o8 [140,470,170] [30,32,34,36,52] [34,40,131,133,243,279,331] [164,141,129,132,142,306,350,81,77,191,75,73,62,56,52,42,46,36,28] [62,37,34,47,43,52,40,55,28,9,7,5,3] [250,305,143,333,302,244,401,307,34,48,56,42,438,50,52,80] [303,76,242,58,50] []) (.o8 [244,356,252] [5,13,19,23,27,31,33,37,51,57,59,61] [34,42,62,135,141,145,175,355,391,469,519] [47,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [134,403,350,143,399,386,58,139] [38,52,17,7] [190,57,59,63,198,45,30,36,39,7] []) (.o8 [398,446,418] [34,36,40,42,44] [28,30,32,245,255,277,377] [143,75,62,48,52,128,191,36,54,32,28] [56,66,62,55,43,78,191,81,41,47,32,30,28,25,21,19,11,9,7,5,3] [244,137,131,141,252,249,348,30] [61,47,30,50,7] []) (.o8 [46,48,54,66] [3,11,19,21,25,31,37,39,41,45,47,49] [36,32,5,7,13,15,19,21,27,29,41,43] [178,120] [87,136,352,73,303,79,296,36,48,164,62,191,52,109,75,32,30,28] [42,37,50,39,17,7] [35,49,67,69,63,61,45,57] []) (.o8 [16,40,48,52,68] [42,75,79,245] [30,40,44,50,56,379,385] [63,69,11,13,15,45,67,53,57,35,61] [191,60,48,62,52,46,32,30,28] [189,54,48,42,30,56,44,50,16] [35,37,41,45,19,25,39,33,47] []) (.o8 [1,11,13,15,17,41,49,53,57,61,63,69] [54,66,77,299,345] [16,46,399,405] [191,81,43,52,40,37,47,54,32,31,28,27,25,21,19,17,11,9,7,5,3] [189,81,79,191,66,54,44,36,38,34,50,16] [56,30,42,41,39,50,7] [138,198,194,246,34,36,52,46,38,50,16] []) (.o8 [28,32,44,46,68] [8,73,75,83,187,197,263] [30,44,48,56,135,145,167,385,513] [79,242,77,42,75,36] [242,189,44,54,56,36,42,50,40,16] [145,79,58,54,48,44,198,30,40,50,16] [230,595,141,137,128,42,145,198,16] [])
set_option maxRecDepth 4000 in
def db_1_7 : OTree Clause :=
  .n (.o8 [84,498,126] [30,40,42,50,54] [50,52,56,189,235] [81,75,73,44,56,52,46,42,54,34,28] [296,141,78,405,401,145,300,243,68,62,34,36,356,75,139,42,52,28] [77,196,303,306,188,44,56,52,8] [191,198,58,34,46,16] []) (.o8 [144,514,182] [30,32,34,54,58] [34,52,243,245,279,297,381] [139,252,143,128,81,191,75,73,62,56,52,42,46,36,34,28] [76,58,66,36,191,81,52,40,32,28] [304,354,307,244,187,188,191,34,42,44,52,80] [63,53,250,138,30,198,47,39,50,7] []) (.o8 [248,428,276] [5,13,19,23,27,31,35,37,51,55,57,59] [28,42,52,62,247,401,417] [133,299,449,303,79,139,143,191,128,73,34,36,32] [137,405,297,305,193,129,143,399,246,480,58,79,243,355,190,139,46,52,40,32] [352,187,48,56,30,42,44,50,52,8] [30,39,50,7] []) (.o8 [8,36,48,66] [3,11,19,21,25,31,33,35,37,39,45,47] [8,44,50,62,129,139,153,179] [75,129,191,62,44,48,52,36,54,32,28] [82,245,133,189,136,194,73,145,129,200,419,247,77,62,36,48,52,78,191,466,32,30,250,196] [37,44,35,50,39,17,7] [48,198,191,60,46,30,16] []) (.o8 [1,3,5,7,9,37,43,47,49,59,61,65,67] [3,11,19,21,25,33,35,37,39,43,45,49] [34,44,46,56,177] [61,59,3,5,7,9,37,47,43,69,55,65] [186,198,305,188,30] [39,17,7] [61,57,19,23,27,33,51,35,37,59] []) (.o8 [16,44,48,56,60] [16,129,139] [36,52,137,139,143,171,399,403,441,451,459] [165,62,141,28] [69,52,41,46,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [56,37,44,41,39,50,7] [40,61,45,47,50,7] []) (.o8 [1,11,13,15,35,41,45,57,61,63,67,69] [52,60,66] [30,36,40,50,305,331,471,489] [189,191,300,306,75,58,54,32,28] [251,244,242,38,34,50] [198,191,60,58,30,44,42,50,16] [53,47,37,7] []) (.o8 [28,32,46,56,68] [8,64] [34,38,50,52,62,279] [302,145,296,132,44] [36,42,35,53,47,33,31,16,15,13,11,7,5,3] [52,59,34,47,37,39,50,7] [187,77,30,62,42,56,46,7] [])
def db1 : OTree Clause := .n db_1_0 db_1_1 db_1_2 db_1_3 db_1_4 db_1_5 db_1_6 db_1_7

set_option maxRecDepth 4000 in
def db_2_0 : OTree Clause :=
  .n (.o8 [70,132,76] [9,17,25,27,39,45,47,51,57,59,63,65] [32,36,46,79,111] [42,40,28,27,25,23,21,13,11,5,3] [58,77,74,73,81,28] [189,348,50,38,56,36,42,52,16] [94,64,16,348,58,191,34,198,30,50] [77,58,199,129,62,30,40,46,7]) (.o8 [128,194,136] [30,40,50,54,62] [44,62,187,191,245,283,391] [399,139,445,304,443,143,198,77,125,137,141,189,73,56,62] [79,376,199,190,243,77,36,75,42,32,28] [187,191,302,189,50,38,36] [138,250,190,46,40] []) (.o8 [186,280,226] [30,32,52,56,60] [40,245,255,355] [252,143,81,191,75,73,62,56,52,42,46,36,34,28] [76,191,48,58,80,36,52,32,28] [356,75,198,304,353,244,303,242,191,34,42,44,38,52,8] [63,53,138,30,198,47,39,50,7] []) (.o8 [252,494,284] [5,13,19,23,27,33,35,37,51,57,59,61] [62,75,81,83,127,247,251,399,401] [134,449,303,253,79,139,143,191,128,399,75,73,44,66,34,36,54,32,196] [128,66,348,48,81,196] [50,52,17,7] [40,30,50,7] []) (.o8 [36,42,46,66] [3,11,19,21,25,31,33,35,39,41,45,47] [40,349,351,355,401,405,435] [76,143,81,129,62,52,54,28] [63,57,55,43,52,190,81,41,47,30,28,27,25,23,21,17,15,13,11,9,7] [78,135,356,36,44,80] [48,33,56,45,37,47,31,7] []) (.o8 [1,3,5,7,9,37,47,49,55,59,65,67,69] [3,11,19,21,25,35,37,39,41,43,45,47] [34,44,139,143,145,449,493] [61,59,3,5,7,9,47,43,49,55,65,67] [191,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [253,186,246,30,44,50,8] [67,35,45,41,61,57,53,63] []) (.o8 [34,40,52,56,62] [32,189,191,297] [34,131,135,141,143,245,253,279,355,357,469] [72,62,74] [20,13,11,5,3] [190,247,60,52,46,30,42,44,50,16] [187,189,80,73,191,64,36,38,50] []) (.o8 [1,11,13,15,41,45,49,57,61,63,67,69] [42,131,135,175,245,247,349] [34,38,48,54,353,383,449,457,461,511] [42,52,41,46,54,32,28,17,15,13,11] [188,81,196,62,54] [399,58,56,16] [198,190,251,30,200] [])
set_option maxRecDepth 4000 in
def db_2_1 : OTree Clause :=
  .n (.o8 [70,168,110] [9,25,27,29,33,39,45,47,57,59,65,69] [58,81,85] [303,139,189,133,56] [191,44,47,41,55,32,31,28,27,25,23,21,19,15,13,11,9,7,5,3] [134,131,75,253,356,42,52] [35,47,37,39,50,7] [40,35,7]) (.o8 [130,242,132] [30,42,50,54,62] [28,62,139,141,165] [135,81,191,75,73,56,62,44,36,42,54,34,28] [243,191,58,62,48,34,80,42,52,32,28] [353,191,189,34,48,62,50,38,36,52,8] [78,242,85,145,34,40] []) (.o8 [188,332,230] [30,34,50,54,58] [38,50,189,191,297,329,379] [302,443,187,243,131,128,252,143,191,75,73,62,56,52,42,46,36,34,28] [122,72,58,62,80,52,32,28] [55,31,34,43,57,33,37,52,8,7] [250,191,58,138,48,199,30,40,50,16] []) (.o8 [296,354,304] [5,13,19,23,27,33,37,53,55,57,59,61] [16,40,50,453,489,507] [171,133,135,296,34,36] [56,67,37,52,44,55,47,32,30,28,9,7,5,3] [351,356,188,303,75,353,79,56,42,44,50,8] [58,47,30,50,7] []) (.o8 [36,42,54,64] [3,11,19,21,25,31,33,35,41,43,47,49] [16,48,351,353,371,457] [76,143,79,139,296,137,81,75,141,52,40,36,28] [302,352,245,30,250] [350,133,296,77,191,60,44,194] [53,57,61,45,47,50,7] []) (.o8 [1,3,5,7,9,43,49,55,59,61,65,67,69] [8,16] [38,48,52,56,129,139,173,233,235,457,459] [61,43,3,5,7,37,47,67,59,55,65,69] [56,37,68,67,55,43,52,40,47,32,30,65,9,7,5,3] [78,66,348,38,80] [35,49,33,19,25,41,45,31,47] []) (.o8 [34,44,52,62,66] [62,66,129,193,241] [16,44,46,437] [143,82,128,79,243,431,469,296,194,56,48,34,42,62,74,191,54,28] [469,79,77,189,194,191,112,54,42,38,34,56,50,16] [78,145,94,44,16] [40,45,47,50,7] []) (.o8 [16,32,38,46,50] [131,137,141,247,249,401] [34,42,54,62,247,279,401,469] [191,81,34,139,44,46,54,32,28] [42,63,35,69,57,41,53,47,33,31,25,23,27,19,15,13,11,5,3] [250,248,135,46,138,40] [138,194,191,64,40,46] [])
set_option maxRecDepth 4000 in
def db_2_2 : OTree Clause :=
  .n (.o8 [72,224,112] [9,25,27,29,33,39,47,51,57,59,65,69] [46,195,201] [40,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [128,73,84,243,62,48,56,36,75,191,42,81,52,32,28] [34,57,36,42,52,47,33,15,13,11,9,7,5,3] [58,47,37,39,50,7] []) (.o8 [130,280,170] [38,42,50,52,64] [34,56,129,135,191,225,385] [134,376,139,190,62,28] [195,81,46] [301,296,77,302,305,141,44,36,52] [353,138,191,196,199,30,34,46] []) (.o8 [190,388,238] [30,36,50,56,58] [28,303,305,327] [302,128,252,143,191,75,73,62,56,52,42,46,36,34,28] [191,189,87,300,44,80,32] [246,399,254,186,44,8] [128,401,247,141,186,194] []) (.o8 [298,416,326] [30,32,36,44,48] [30,32,48,62,135,145,167,169,391,519] [76,133,296,82,143,79,34,54] [297,143,188,245,129,36,62,56,79,30,250] [132,304,306,242,40] [53,35,198,190,37,47,30,50,7] []) (.o8 [36,42,60,66] [3,11,19,21,25,31,33,37,39,41,47,49] [34,36,46,56,113,125] [78,80,128,191,44] [168,145,428,48,66,466] [189,60,62,30,40,43,36,44,50,8,7] [43,41,45,37,47,31,7] []) (.o8 [16,34,40,44,66] [22,24] [48,56,73,77,79,125,189,191,233,297,339,385] [45,69,11,13,15,17,35,41,67,57,61] [191,48,480,58,68,52,40,466,32,30,250,196] [37,17,7] [43,36,7,19,27,29,41,39] []) (.o8 [40,44,52,56,66] [44,73,79,119,191,193,349] [54,58,461,481] [143,82,193,137,141,79,243,296,431,189,73,469,384,56,44,34,246,66,42,460,54,32] [139,56,16] [357,79,242,30,42,36] [47,50,7] []) (.o8 [16,38,44,50,62] [36,60,79,349,389] [34,137,143,145,403,405,431] [79,349,169,73,76,189,44,40,46,32,196] [78,76,34] [190,129,398,194,94,192,58,30,34,42,40,50,16] [122,167,304,297,143,78,52,86,30] [])
set_option maxRecDepth 4000 in
def db_2_3 : OTree Clause :=
  .n (.o8 [74,268,94] [17,25,27,29,33,39,47,51,59,63,65,69] [30,54,75,79,109,245,383] [188,73,62,52,44,46,36,54,34,28] [63,57,36,42,45,47,41,55,31,39,51,65,27,25,23,21,17,15,9,7] [44,189,194,50,38,36,42,52,16] [250,198,52,48,58,30,46,40,50,16] []) (.o8 [132,314,152] [7,15,21,23,29,31,39,41,55,63,65,67] [34,44,56,189,225,335] [252,391,187,354,175,181,356,79,143,137,135,191,74,73,62,44,42,54,196] [62,61,37,46,55,32,31,28,27,23,19,13,5] [353,44,50,38,36,52,8] [197,198,37,39,50,7] []) (.o8 [194,440,234] [32,34,52,54,60] [38,353,355] [441,445,391,403,348,171,243,137,300,145,141,143,353,139,135,62,56,52,42,46,36,28] [47,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [187,48,54,34,44,50,38,52,8] [187,66,58,44,199,30,36,40,50,16] []) (.o8 [304,472,334] [30,34,38,46,48] [30,34,66,75,77,109,113,243,279,345] [139,143,190,129,75,73,44,66,34,36,54,32,28] [36,34,58,45,69,66,53,57,41,32,30,17,15,13,11] [141,255,427,145,137,447,167,252,30,40,139] [357,242,189,237,86,73,244,54,34,30,38,50] []) (.o8 [36,46,54,68] [3,11,19,21,25,31,33,37,41,45,47,49] [28,46,56,443,495,513] [188,75,81,54,196] [79,48,34,58,191,66,62,80,32,30,28] [79,189,191,30,48,40,36,56,62,50,8] [138,305,188,302,191,34,58,42,52,38] []) (.o8 [16,34,40,52,68] [4,9] [54,137,141,143,181,401,403] [63,69,11,13,15,17,35,61,53,57,41] [78,296,80,46,32] [74,247,193,288,404,137,141,73,252,242,189,30,56] [35,49,43,19,25,41,33,45,31] []) (.o8 [1,11,13,15,17,35,41,45,49,57,67,69] [44,46,129,177,193] [40,48,351,355,435,477] [62,191,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [191,48,54,42,38,34,56,50,16] [44,41,39,50,7] [48,37,50,7] []) (.o8 [16,38,50,56,58] [34,60,135,349,389] [38,44,48,75,79,115,119,245,283,287] [82,76,243,52] [186,194,191,138,198,42,50,40] [190,198,46,34,42,40,50,16] [371,145,44,16] [])
set_option maxRecDepth 4000 in
def db_2_4 : OTree Clause :=
  .n (.o8 [76,320,94] [28,30,42,52,66] [36,42,54,79,383] [81,73,62,52,44,46,36,54,34,28] [189,77,84,58,56] [12,7] [138,352,250,40] []) (.o8 [134,356,142] [7,15,21,23,29,39,43,51,55,63,65,67] [56,133,139,143,303] [59,42,47,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [164,243,73,303,189,77,81,62,46,52,32,28] [43,45,33,38,52,17,7] [48,55,53,58,63,36,43,40,39,7] []) (.o8 [200,508,234] [34,36,50,54,56] [30,245,255,355] [128,253,132,142,139,77,75,73,62,56,42,46,36,28] [84,191,66,81,46,40,32,28] [187,191,48,60,30,44,50,38,52,8] [187,63,47,39,50,7] []) (.o8 [348,400,354] [30,36,40,42,44] [42,32,30,3,5,7,9,11,13,15,17,21,23,25,27,51,57,59] [128,302,200,243,190,194,74,44,62,66,34,36,54,28] [49,45,52,43,41,47,32,30,39,25,21,19,11,3] [306,141,137,152,143,403,145,404,251,242,40,8] [128,198,60,81,48,200,30] []) (.o8 [36,48,58,66] [3,11,19,21,25,31,35,37,39,41,43,47] [28,42,455] [128,81,190,40,36,32,196] [128,198,187,253,136,73,107,52,75,28] [189,190,48,36,56,62,50,8] [43,41,33,44,37,47,31,7] []) (.o8 [16,34,48,52,62] [68,129,193] [16,56,137,143,403,443] [45,49,11,13,15,17,41,57,61,63,67] [73,60,34,62,66,46,32,30,28] [247,141,288,196,252,297,245,137,145,143,73,304,191,242,189,54,48,42,30,478,56,44,16] [18,7] []) (.o8 [1,11,13,15,17,35,41,49,53,61,67,69] [129,137,139,193,195,399] [16,34,303,307,321,449] [74,42,3,191,81,63,52,41,37,47,54,32,31,39,51,65,250,196,27,25,21,19,17,11,9] [34,56,41,53,47,33,31,16,15,13,11,7,5,3] [242,128,78,73,441,56,30,52,48,46,42,50,16] [48,50,7] []) (.o8 [16,44,46,50,62] [60,137,143,403] [34,38,44,50,52,225,235] [191,80,46,54,32,28] [62,189,57,55,42,34,50,40,53,33,31,16,27,19,13,5] [37,42,39,50,7] [188,320,297,77,129,30,62,42,194,138,198,7] [])
set_option maxRecDepth 4000 in
def db_2_5 : OTree Clause :=
  .n (.o8 [78,376,106] [28,40,52,62,66] [42,83,87] [242,133,306,190,62,34,196] [243,194,48,56,36,74,191,52,32] [302,352,79,36,80] [190,250,53,404,198,59,30,35,46,37,40,33,7] []) (.o8 [136,432,172] [7,15,21,23,31,39,41,51,53,63,65,67] [16,135,139,145,353,371] [42,47,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [79,191,164,80,36,34,46,52,32,28] [78,356,301,34] [56,44,53,63,30,39,50,7] []) (.o8 [242,314,262] [5,13,19,23,27,31,33,35,53,55,59,61] [52,75,83,85,123,247,253,401,403] [252,75,73,62,56,52,42,46,36,34,28] [84,72,56,139] [356,187,48,60,30,44,50,38,52,8] [188,138,63,198,30,39,50,7] []) (.o8 [352,458,380] [32,34,36,42,46] [28,32,467] [188,143,52,128,196] [79,191,81,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [297,131,307,250,189,191,56,54,48,30,40,44,50,8] [56,198,45,47,30,50,7] []) (.o8 [42,46,58,60] [3,11,19,21,25,31,35,37,41,45,47,49] [36,48,135,143,145,171,357,497] [138,80] [128,192,73,302,77,79,189,36,48,62,191,52,80,32,30,28] [57,31,42,37,50,39,17,7] [188,196,198,58,52,36,38,50,16] []) (.o8 [16,40,44,52,62] [64,73,75,187] [16,52,56,62,141,479] [63,45,11,13,15,35,41,69,53,57,61] [44,52,41,46,32,30,28,17,15,13,11] [128,191,189,54,48,42,30,56,44,50,16] [49,47,35,19,25,31,39,33,45] []) (.o8 [1,11,13,15,17,35,45,49,61,63,67,69] [16,193,195,399] [16,46,48,95] [403,399,137,139,165,79,133,143,58,48,296,28] [76,244,242,304,79,54,34] [37,42,41,39,50,7] [201,189,128,198,191,36,52,46,38,50] []) (.o8 [16,46,50,56,58] [50,54,73,77,121,189,237] [30,40,44,50,129,167,179,223,229] [62,42,75,36,191,81,44,52,55,32,31,28,27,23,19,13,5] [76,145,40,252,242,54,36,42] [190,73,194,58,54,200,198,30,50] [176,132,130,189,73,187,77,196,42,198,46,36] [])
set_option maxRecDepth 4000 in
def db_2_6 : OTree Clause :=
  .n (.o8 [82,466,110] [30,38,50,52,62] [52,56,129,131,187,235,289] [62,52,28,44,46,36,54,34] [340,145,135,141,306,355,296,62,353,139] [253,130,141,143,137,132,303,296,30,42,8] [53,198,30,35,37,39,50,7] []) (.o8 [140,474,176] [30,32,34,36,56] [30,52,131,135,167,245,381] [141,129,132,142,306,350,81,77,191,75,73,62,56,52,42,46,36,28] [34,47,43,52,40,55,32,31,28,27,25,23,21,17,15,9,7,5,3] [305,84,333,302,244,401,307,34,48,56,42,438,50,38,52,80] [48,251,84,58,196,191,30,198,39,50,7] []) (.o8 [244,364,262] [5,13,19,23,27,31,33,37,53,55,57,59] [34,42,46,62,135,145,175,177,391,519] [48,37,46,42,55,34,33,31,51,27,23,19,13,5] [84,248,400,79,34,246,58,191,139,46,52,40,32,28] [43,44,35,50,39,37,52,8,7] [63,198,30,39,50,7] []) (.o8 [400,466,420] [34,36,40,42,46] [28,36,451,471,641] [75,62,44,48,52,128,191,36,54,32,28] [53,191,81,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [191,56,54,48,30,40,44,50,8] [190,243,81,200,36,30,50] []) (.o8 [46,48,58,60] [3,11,19,21,25,33,35,37,39,41,43,45] [16,50,52,187,197,235,269] [49,43,3,5,7,9,37,47,67,59,55,65] [128,86,428,136,352,192,73,303,77,79,299,296,36,164,62,191,52,75,32,30,28] [37,50,39,17,7] [35,49,45,67,41,57,63,69] []) (.o8 [16,40,48,56,62] [75,83,249] [30,50,447,507] [45,63,11,13,15,41,53,57,49,61,67] [62,67,69,43,52,41,46,32,30,28,17,15,13,11,9,7,5,3] [140,134,54,42,30] [49,35,45,19,25,39,33,41,37] []) (.o8 [1,11,13,15,17,41,49,53,57,63,67,69] [54,60,66] [16,46,48,405] [79,137,139,351,297,165,76,143,58,48,52,54,32,28] [81,79,191,66,54,44,36,38,34,50,16] [47,57,36,42,45,41,39,7] [198,194,246,34,36,52,46,38,50,16] []) (.o8 [28,32,44,56,58] [75,81,83,249,251] [44,50,56,187,191,245,283,289,379,385] [42,75,36,191,81,44,52,41,55,32,31,28,27,23,21,19,15,13,7,5] [72,191,44,198,36] [79,58,54,48,44,198,30,40,50,16] [297,187,77,30,62,42,56,46,7] [])
set_option maxRecDepth 4000 in
def db_2_7 : OTree Clause :=
  .n (.o8 [86,506,120] [30,40,42,50,62] [52,56,62,189,235,341] [191,80,73,44,46] [297,195,135,300,68,34,191,139,32] [76,303,306,56,36,139] [198,58,30,34,46,50,16] []) (.o8 [164,640,170] [30,32,36,52,54] [40,52,243,245,297,331,381] [252,143,128,81,191,75,73,62,56,52,42,46,36,34,28] [79,139,248,246,165,400,77,143,194,58,44,36,191,52,40,32,28] [297,143,354,307,244,188,191,34,44,52] [53,250,138,30,198,47,39,50,7] []) (.o8 [248,430,278] [5,13,19,23,27,31,35,37,51,57,59,61] [34,52,355,357,381,469,509] [134,449,303,79,403,139,143,191,128,399,75,73,44,66,34,36,54,32,196] [84,34,66,58,79,190,80,46,52,40,32,28] [242,187,48,56,30,42,44,50,52,8] [58,39,50,7] []) (.o8 [8,36,60,66] [3,11,19,21,25,31,33,35,37,39,45,49] [44,349,351,353,399,405,437] [191,41,36,47,54,32,31,28,25,23,21,19,17,15,13,11,7,3] [191,81,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [42,36,44,35,33,17,7] [197,243,82,198,191,46,30,38,50,16] []) (.o8 [1,3,5,7,9,37,43,47,49,59,65,67,69] [3,11,19,21,25,33,35,37,39,43,47,49] [28,54,461] [69,43,3,5,7,9,37,47,67,59,55,65] [67,191,55,43,52,80,41,47,30,28,27,25,23,21,19,17,15,11,9,7,5,3] [42,37,35,17,7] [31,55,51,19,23,27,61,35,33,59] []) (.o8 [16,44,52,56,60] [52,131,133,243] [58,137,139,143,183,399,403] [244,82,296,75,54,32,250] [67,63,57,49,45,43,52,41,32,30,39,51,65,23,21,17,15,13,11,7] [54,48,30,42,57,37,35,33,50,7] [42,61,45,47,50,7] []) (.o8 [1,11,13,15,35,41,49,53,57,61,63,69] [52,54,243,247,299] [36,58,451,515] [143,299,350,76,399,188,191,75,139,58,44,52,54,28] [198,81,189,191,36,196,62,54,38,34,50] [191,60,58,30,44,42,50,16] [47,37,7] []) (.o8 [28,32,46,58,62] [28,64] [16,34,50,58,68,225,449] [296,132,56,36,74,191,42,44,52,32,28] [42,35,53,47,33,31,16,15,13,11,7,5,3] [190,198,47,37,39,50,7] [186,141,128,52,198] [])
def db2 : OTree Clause := .n db_2_0 db_2_1 db_2_2 db_2_3 db_2_4 db_2_5 db_2_6 db_2_7

set_option maxRecDepth 4000 in
def db_3_0 : OTree Clause :=
  .n (.o8 [70,134,78] [9,17,25,27,39,45,47,51,57,59,65,69] [36,58,189,191,227,297,387] [37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [191,81,44,47,41,55,32,31,28,27,25,23,21,19,15,13,11,9,7,5,3] [244,133,305,352,50,38,81,36,52] [58,198,47,37,39,50,7] [351,398,268,95,302,243,79,30,46,16]) (.o8 [128,196,140] [30,40,50,54,64] [16,129,131,141,187,197,269] [139,445,304,443,175,131,245,143,198,77,145,125,137,141,135,189,73,56,62,44,42,250] [34,300,73,302,59,376,190,36,139,42,45,47,52,41,55,32,31,28,27,25,23,21,17,15,9,7] [128,141,186,200,40] [190,198,30,34,46,40,50,16] []) (.o8 [186,286,232] [30,32,54,56,60] [34,133,143,145,307] [131,253,143,129,194,75,62,52] [189,133,137,84,296,79,77,191,48,58,32] [75,198,8,304,353,244,303,242,191,34,42,44,38,52] [53,138,30,198,47,39,50,7] []) (.o8 [252,496,286] [5,13,19,23,27,33,35,37,53,55,57,59] [16,50,133,141,143,179,305,321] [139,143,191,128,75,73,44,62,66,34,36,54,32,28] [189,129,44,56,191,32] [52,17,7] [190,73,198,58,30,38,50] []) (.o8 [36,42,46,68] [3,11,19,21,25,31,33,35,39,41,47,49] [42,48,58,79,81,351,353,387,455,457] [77,81,75,190,36,54,32,28] [349,48] [189,56,30,40,43,36,44,50,8,7] [56,61,45,37,47,50,7] []) (.o8 [1,3,5,7,9,37,47,49,59,61,65,67,69] [3,11,19,21,25,35,37,39,41,43,47,49] [38,44,50,52,187,235,283] [61,59,3,5,7,9,47,43,49,55,65,69] [296,451,36,68,66,44,77,189,199,190,139,32,28] [189,246,60,30,44,50,38,8] [49,59,7,9,43,67,65,69,55,61] []) (.o8 [34,40,52,56,66] [189,199,303] [34,54,62,66,131,141,181,279,469] [76,143,82,79,296,34,54] [51,41,53,47,33,31,29,25,23,15,13,11,7,5,3] [189,30,42,37,44,41,39,50,7] [198,64,34,48,52,36,38,50,16] []) (.o8 [1,11,13,15,41,45,53,57,61,63,67,69] [40,42,131,175,247] [34,38,48,62,353,391,449,457,519] [75,81,191,34,46,54,32,28] [62,54,48,43,38,34,50,41,47,33,31,16,19,21,11,3] [191,58,48,30,56,42,40,50,16] [188,190,251,30,200] [])
set_option maxRecDepth 4000 in
def db_3_1 : OTree Clause :=
  .n (.o8 [70,178,120] [9,25,27,29,33,39,45,47,57,63,65,69] [58,195,199] [189,78,75,73,54,44,46,56,52,40,36,28] [142,36,353,139,44,32] [244,242,194,50,38,34,57,36,42,52,47,33,16,27,9] [74,141,86,40] [35,7]) (.o8 [130,244,134] [38,40,42,50,52] [62,187,197,251] [242,300,244,42,54,34] [242,58,42,32,250] [187,352,191,189,34,50,38] [56,72,196,198,53,37,39,50,7] []) (.o8 [188,338,232] [30,34,50,56,58] [32,38,50,189,329] [443,187,243,131,128,252,143,191,75,73,62,56,52,42,46,36,34,28] [133,246,399,245,356,351,145,296,243,248,48,480,58,139,52] [188,187,191,54,34,44,38,52,194] [129,178,391,371,297,201,188,191,62,133,138,30,40,50,16] []) (.o8 [296,370,320] [5,13,19,23,27,35,37,51,53,55,59,61] [38,3,5,11,13,21,23,25,27,51] [191,128,75,73,44,62,66,34,36,54,32,28] [42,55,41,47,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [242,187,191,60,56,30,40,42,44,50,8] [56,69,34,48,37,47,30,50,7] []) (.o8 [36,42,54,66] [3,11,19,21,25,31,33,35,41,45,47,49] [30,40,42,48,353,447,453,455,457] [143,79,296,137,247,81,75,401,141,52,40,36,54,32,28] [79,58,48,34,56,191,66,62,80,32,30,28] [302,351,79,298,62,36,44,50,8] [41,49,45,37,47,31,7] []) (.o8 [1,3,5,7,37,43,47,49,55,59,61,65,69] [8,22] [34,48,137,143,145,431,497] [61,59,3,5,7,47,43,49,55,65,67,69] [200,81,48,58,68,52,32,30,250,196] [251,186,129,77,189,145,246,56,48,50,38,194] [43,35,47,45,19,25,41,33,31] []) (.o8 [34,44,52,66,68] [62,68,129,193] [36,54,471,511] [128,79,56,48,34,42,62,74,191,81,54,32,28] [355,250,86,79,42,38] [37,44,41,39,50,7] [45,47,50,7] []) (.o8 [16,32,38,50,56] [66,131,137,141,249] [16,58,133,143,183,299,321,403] [81,34,139,44,52,46,54,32,28] [69,41,53,47,33,31,16,15,13,11,7,5,3] [130,252,248,242,60] [34,40,37,7] [])
set_option maxRecDepth 4000 in
def db_3_2 : OTree Clause :=
  .n (.o8 [72,228,116] [9,25,27,29,33,39,47,51,57,63,65,69] [8,351,353,365] [43,54,41,36,35,33,31,39,25,21,19,11,3] [247,391,299,355,352,348,78,243,77,62,56,75,42,52,32,28] [41,39,35,36,42,52,47,33,31,16,15,13,11,7,5,3] [47,37,39,50,7] []) (.o8 [130,284,176] [38,42,50,52,66] [32,44,56,129,169] [75,73,56,62,44,36,42,54,34,28] [78,191,34,81,42,46,32,28] [353,249,186,191,44,50,38,36,52,80] [303,199,50] []) (.o8 [192,400,196] [30,36,52,54,56] [50,303,305] [128,252,143,191,75,73,62,56,52,42,46,36,34,28] [76,58,44,66,80,36,52,40,32,28] [84,180,247,506,201,262,141,252,199,54,44,50,52,8] [201,82,186,268,252,191,62,58,138,348,199,30,36,40,50,16] []) (.o8 [298,422,328] [30,32,40,44,46] [32,34,62,143,145,169,403,405,421,499,519] [81,164,143,134,191,75,73,66,34,36,54,32,28] [296,376,352,305,28] [242,187,357,197,298,56,40,42,50,8] [35,198,190,37,47,30,50,7] []) (.o8 [36,42,60,68] [3,11,19,21,25,31,33,37,39,43,45,47] [52,137,141,143,401,403,441] [143,79,80,75,128,191,68,52,40,36,54,32,28] [189,79,36,48,56,191,66,62,80,32,30,28] [30,44,35,50,39,17,7] [190,58,45,37,47,50,7] []) (.o8 [16,34,40,44,68] [26,28] [16,50,131,141,143,179,253,269] [63,45,11,13,15,17,35,41,69,67,57] [193,68] [44,17,7] [55,51,7,29,67,39,43,63,65,23] []) (.o8 [40,44,52,60,62] [44,48,73,79,119,191,233] [30,54,427,511] [142,128,79,243,189,56,44,34,454,66,42,131,191,460,54,32] [469,77,189,79,191,112,54,42,38,34,56,50,16] [244,370,134,141,62,16] [37,53,50,7] []) (.o8 [16,38,44,50,64] [34,36,48,113] [34,54,56,137,141,143,181,431,443,469,479] [73,76,60,75,81,44,52,40,46,54,32,28] [242,300,76,54,42,34] [198,68,58,30,34,42,40,50,16] [301,350,297,143,78,54,52,86,42,30] [])
set_option maxRecDepth 4000 in
def db_3_3 : OTree Clause :=
  .n (.o8 [74,278,112] [17,25,27,29,33,39,47,57,59,63,65,69] [36,54,75,79,245,281,383] [190,186,255,196] [79,243,62,57,36,75,191,42,81,45,47,52,41,32,31,28,27,25,21,19,17,11,9,3] [45,41,67,63,35,57,36,42,47,33,31,25,19,15,21,13,11,3] [188,196,371,78,191,198,52,30,46,16] []) (.o8 [132,326,164] [7,15,21,23,29,31,39,43,53,55,65,67] [32,34,44,191,225] [79,73,56,62,44,36,42,54,34,28] [191,34,37,42,46,52,41,55,32,31,28,27,23,21,19,15,13,7,5] [187,352,191,189,50,38,36] [52,31,34,37,43,40,39,7] []) (.o8 [196,468,224] [32,36,52,54,56] [28,38] [128,143,191,75,73,62,56,52,42,46,36,34,28] [56,34,43,52,40,55,31,28,23,21,15,7] [34,44,33,38,37,52,8,7] [58,47,39,50,7] []) (.o8 [304,474,336] [30,34,40,42,44] [28,62,66,75,83,107,127] [138,190,129,73,62,36,32,28] [34,58,45,66,62,53,57,43,79,191,81,41,47,32,30,28,25,21,19,17,15,13,11,3] [357,427,145,137,447,167,297,196,252,242,191,30,40,44,139] [53,198,57,48,34,45,191,37,59,30,50,7] []) (.o8 [36,46,58,64] [3,11,19,21,25,31,33,39,41,43,45,47] [28,42,52,441,491,509] [75,247,81,401,134,191,52,40,36,54,32,28] [34,58,45,57,191,66,62,43,53,80,41,47,32,30,28,25,21,19,17,15,13,11,3] [187,132,302,189,62,50,139] [188,194,302,196,191,34,58,42,52,38,16] []) (.o8 [16,34,40,56,62] [20,3,5,11,13,23] [16,34,56,143,145,513] [63,69,11,13,15,17,35,67,57,41,61] [76,400,72,80,60,246,32] [124,167,78,145,48,42,30,478,56,44] [38,51,23,25,27] []) (.o8 [1,11,13,15,17,35,41,45,49,61,63,69] [44,48,129,193,233] [8,60,399,403,463] [191,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [196,190,54,42,81,198] [354,477,78,48,42] [40,37,50,7] []) (.o8 [16,38,50,56,64] [34,48,60] [38,44,50,52,131,173,179,283] [44,37,43,52,40,46,54,32,31,28,27,23,19,13,9,7,5,3] [187,191,189,64,56,36,34,50,40,16] [84,145,191,198,46,34] [56,47,35,7] [])
set_option maxRecDepth 4000 in
def db_3_4 : OTree Clause :=
  .n (.o8 [76,326,106] [28,30,42,54,66] [30,36,42,245,281] [201,353,46] [244,252,32,250] [12] [190,250,188,53,404,198,30,35,37,39,50,7] []) (.o8 [134,364,152] [7,15,21,23,29,39,43,53,55,63,65,67] [16,56,133,143,321] [357,200,131,244,73,58,52,42,36,34] [165,75,194,62,28] [78,75,242,354,77,34,42] [188,194,200,36] []) (.o8 [200,510,236] [5,13,19,23,27,31,33,35,37,53,57,59] [30,253,255] [131,243,107,129,253,300,77,75,73,62,56,52,42,46,36,28] [177,399,246,139,193,137,135,400,129,245,191,145,46,40] [353,191,48,60,30,44,50,38,52,8] [83,53,249,63,59,44,57,47,35,40,39,7] []) (.o8 [348,402,356] [30,36,40,42,46] [28,32,62,73,77,81,107,111,127,189,303,327,341] [73,44,62,66,34,36,54,32,28] [34,67,52,43,55,47,32,30,65,9,7,5,3] [128,237,222,77,189,56,54,30,40,44,50] [198,60,54,48,44,191,30,38,50,16] []) (.o8 [36,48,66,68] [3,11,19,21,25,31,35,37,39,41,45,47] [28,52,56,459,479] [302,398,52,54,250] [244,405,401,73,302,79,189,107,36,48,62,191,52,75,32,30,28] [35,50,39,17,7] [37,47,50,7] []) (.o8 [16,34,48,52,68] [66,75,247] [36,52,56,137,143,171,403,441,443] [45,49,11,13,15,17,41,57,61,63,69] [49,62,66,69,45,53,41,46,32,30,28,17,15,13,11] [251,252,297,128,191,189,54,48,42,30,56,44,50,16] [26,19,7] []) (.o8 [1,11,13,15,17,35,41,49,57,61,63,69] [16,129,137,193,195] [16,46,48,351,371] [42,191,81,63,52,41,37,47,54,32,31,28,27,25,21,19,17,11,9,3] [49,35,56,50,41,47,33,31,16,19,21,11,3] [73,189,191,56,30,52,48,46,42,50,16] [138,189,355,356,194,190,60,40,46,38,50] []) (.o8 [16,44,46,56,58] [48,79,87,351] [8,38,48,54,355,365,383,477,511] [54,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [69,63,57,45,36,42,39,47,33,29,25,27,9] [188,145,187,191,129,194,94,56,36,40,50,16] [130,132,297,370,30,62,138,16] [])
set_option maxRecDepth 4000 in
def db_3_5 : OTree Clause :=
  .n (.o8 [78,380,122] [28,42,52,54,62] [42,245,255,355] [128,143,200,357,190,34] [56,36,74,191,42,81,45,47,52,41,55,32,31,28,25,23,21,19,15,11,7,3] [352,189,79,34,191,50,38,42,36,80] [197,53,48,198,30,35,37,39,50,7] []) (.o8 [136,438,178] [7,15,21,23,31,39,41,51,55,63,65,67] [44,135,139,145,353] [47,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [191,399,164,80,36,34,46,52,32,28] [248,130,79,244,48] [255,145,356,134,131,30,40] []) (.o8 [242,320,268] [5,13,19,23,27,31,33,35,53,57,59,61] [28,62,75,83,107,127,247,401,417] [128,253,142,190,75,73,62,56,42,46,36,34,28] [79,36,66,56,191,75,139,46,40,32,28] [130,425,304,121,75,136,252,247,187,73,145,152,193,60,30,44,50,38,52,8] [201,302,458,52,94,129,252,191,138,30,46,36,40,16] []) (.o8 [352,460,382] [32,34,40,46,48] [36,399,401,403,405,451,471] [134,79,143,75,62,48,52,128,191,36,54,32,28] [42,53,41,47,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [189,242,187,191,56,54,48,30,40,44,50,8] [53,35,57,45,47,30,50,7] []) (.o8 [42,48,54,58] [3,11,19,21,25,31,35,39,41,43,45,47] [28,42,52,243,249,301,305,327,333,441] [140,82] [73,302,79,189,68,36,48,62,191,52,80,32,30,28] [189,56,42,37,44,40,34,50,33,17,7] [187,75,189,191,73,58,36,38,50] []) (.o8 [16,40,44,52,68] [58,73,77,189] [34,42,54,133,175,181,299,333] [63,57,11,13,15,35,41,69,67,53,45] [49,55,59,57,67,69,45,43,52,41,32,30,65,17,15,13,11,9,7,5,3] [137,497,143,145,196,141,129,48,44,16] [49,37,43,19,25,39,33,47,45] []) (.o8 [1,11,13,15,17,35,45,57,61,63,67,69] [16,68,195] [16,48,137,141,143,145,477,497] [243,134,165,248,76,143,58,48,296,52,54,32,28] [187,189,191,246,36,38,34,50] [129,79,189,191,48,56,36,42,50,16] [198,194,60,40,36,52,46,38,50,16] []) (.o8 [16,46,50,56,62] [50,58,64,73,121] [8,44,48,145,153,405] [76,56,42,75,36,191,81,44,52,32,28] [296,320,302,44,16] [188,58,54,48,44,198,30,40,50,16] [297,129,30,62,42,56,46,7] [])
set_option maxRecDepth 4000 in
def db_3_6 : OTree Clause :=
  .n (.o8 [82,468,112] [30,38,50,52,64] [50,56,62,129,179] [46,36,43,54,41,34,33,31,28,25,23,21,19,15,11,7,3] [84,243,68,62,34,191,77,36,353,75,139,42,52,32,28] [191,201,189,30,44,56,62,42,36,8] [198,30,35,37,39,50,7] []) (.o8 [140,480,182] [30,32,34,36,60] [34,52,131,135,245,279,381] [357,81,191,75,73,62,56,52,42,46,36,34,28] [56,62,35,47,43,52,40,32,31,28,25,21,19,11,3] [353,191,34,48,56,42,50,38,52,8] [301,79,403,299,76,44,143,194,191,36] []) (.o8 [244,370,268] [5,13,19,23,27,31,33,37,53,55,57,61] [34,52,56,62,135,381,385,391] [33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [136,300,243,248,52] [242,250,334,30,42,44,50,52] [130,83,242,252,60,81,251] []) (.o8 [404,506,424] [3,11,19,21,25,31,33,35,37,39,41,43] [28,56,62,479,499] [143,296,137,74,48,52,141,36] [42,52,41,47,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [357,297,187,189,190,56,54,30,40,50,80] [198,243,81,200,44,36,30,50] []) (.o8 [46,48,60,66] [3,11,19,21,25,33,35,37,39,41,43,47] [38,42,52,247,255,401,405,423,509] [49,59,3,5,7,9,37,47,43,69,55,65] [187,129,145,136,280,201,73,79,36,48,164,62,191,75,32,30,28] [79,302,189,42,36,56,62,50,8] [49,59,7,9,47,61,67,43,55,65] []) (.o8 [16,40,48,56,68] [36,77,79,297] [36,52,56,133,135,143,171,297,357,381,385] [45,63,11,13,15,41,53,57,49,61,69] [67,69,52,41,46,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [242,268,250,56,16] [49,41,35,19,25,31,39,33,37] []) (.o8 [1,11,13,15,35,41,45,49,53,57,63,69] [54,131,133,181,243,247,299] [16,38,433,487] [130,351,297,165,248,76,355,84,58,48,52,40,54,32,28] [139,44,16] [57,36,42,45,41,39,7] [138,302,194,246,191,34,36,52,46,38,50] []) (.o8 [28,32,44,56,62] [64,75,83,249] [16,44,50,56,187,193,247,269,283,289,425] [43,44,52,41,55,32,31,28,27,23,21,19,15,13,7,5] [189,44,54,56,36,42,50,40,16] [35,198,47,37,39,50,7] [244,252,78,30,42,36] [])
set_option maxRecDepth 4000 in
def db_3_7 : OTree Clause :=
  .n (.o8 [86,508,122] [30,40,42,50,64] [50,52,56,243,289] [352,80,75,42,250] [243,68,62,34,191,77,36,353,75,139,42,52,32,28] [191,188,44,56,62,42,36,52,8] [250,190,199,58,30,46,50] []) (.o8 [186,242,188] [30,32,36,52,56] [30,40,52,245,381] [244,391,231,348,355,139,141,86,135,73,62,52,42,46,28] [128,77,194,58,52,196] [130,254,353,244,44,139] [250,138,30,198,47,39,50,7] []) (.o8 [248,436,282] [5,13,19,23,27,31,35,51,55,57,59,61] [28,399,401,403,405,417] [133,135,449,303,79,139,143,191,128,73,34,36,32] [76,34,399,66,79,243,190,75,80,46,52,32,196] [356,75,304,198,243,353,79,191,48,42,44,52,139] [45,65,63,59,31,46,35,43,40,39,7] []) (.o8 [8,42,48,54] [3,11,19,21,25,31,33,35,37,39,47,49] [8,50,439] [194,79,128,190,48] [79,66,48,56,189,243,199,81,30,196] [357,242,191,189,56,30,40,43,36,44,50,8,7] [66,198,191,298,46,30,38,50,16] []) (.o8 [1,3,5,7,9,37,43,47,55,59,61,65,67] [3,11,19,21,25,33,35,37,39,45,47,49] [40,3,5,7,9,11,13,15,17,21,23,25,27,31,33,51,57] [61,43,3,5,7,9,37,47,67,55,65,69] [200,135,192,73,36,189,79,44,66,191,109,75,139,466,32,30,250,196] [44,37,35,17,7] [61,55,19,23,27,33,57,35,37,51] []) (.o8 [16,44,52,56,62] [40,131,135,245] [28,32,52,58,62,235,459] [43,62,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [191,80,73,46,32,30,196] [59,55,48,57,37,44,35,33,7] [190,198,64,348,36,38,16] []) (.o8 [1,11,13,15,35,41,49,53,57,63,67,69] [40,75,79,117,245,247,349] [16,58,62,133,141,183,299,305,321,341,401,481] [76,79,188,191,198,306,75,139,58,48,44,52,54,32,28] [187,302,189,191,38,34,50] [30,35,44,37,42,39,50,7] [61,53,48,37,7] []) (.o8 [28,32,46,58,68] [32,36,73,77,111,189,227] [40,48,54,133,181,299,331,339] [132,56,36,74,191,42,44,52,32,28] [53,47,33,31,15,13,11,9,7,5,3] [84,187,250,94,64,58,198,50,16] [56,45,35,7] [])
def db3 : OTree Clause := .n db_3_0 db_3_1 db_3_2 db_3_3 db_3_4 db_3_5 db_3_6 db_3_7

set_option maxRecDepth 4000 in
def db_4_0 : OTree Clause :=
  .n (.o8 [70,138,80] [9,17,25,27,39,45,47,51,57,63,65,69] [32,46,58,189,337] [48,43,56,52,40,36,33,31,39,51,65,27,25,23,21,17,15,9,7] [81,44,47,41,55,32,31,28,27,25,23,21,19,15,13,11,9,7,5,3] [194,188,50,38,138,198,36,52] [198,47,37,39,50,7] [58,199,129,62,30,40,46,7]) (.o8 [128,198,142] [30,40,50,54,66] [62,129,139,141,197] [402,175,131,356,252,135,42] [131,391,62,193,48,135,187,254,300,86,73,355,243,353,75,139,52,196] [191,189,48,40,56,50,38,36,8] [138,78,250,46,40] []) (.o8 [188,296,190] [30,34,36,50,52] [34,135,143,145,357] [280,350,471,141,130,143,137,441,234,356,145,135,191,62,56,52,36,34,250] [188,194,296,191,58,36,32] [187,189,191,34,42,44,50,38,52,8] [138,30,198,47,39,50,7] []) (.o8 [254,512,288] [5,13,19,23,27,33,35,37,53,55,57,61] [30,40,135,143,145,167,357,489] [79,107,81,143,224,191,128,75,73,66,34,36,54,32,28] [188,54,81,32,30,196] [48,42,37,35,33,17,7] [42,30,50,7] []) (.o8 [36,42,48,54] [3,11,19,21,25,31,33,35,39,43,45,47] [42,48,83,401,477] [81,75,129,190,62,52,36,54,32,28] [81,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [191,301,188,56,36,44,80] [53,69,57,61,45,47,50,7] []) (.o8 [1,3,5,7,9,37,47,55,59,61,65,67,69] [3,11,19,21,25,35,39,41,43,45,47,49] [8,38,42,255,263] [61,59,3,5,7,9,47,43,49,55,67,69] [44,190,55,43,52,80,41,47,30,28,27,25,23,21,19,17,15,11,9,7,5,3] [30,44,34,41,50,38,53,8,17] [57,51,37,19,23,27,59,55,33,35] []) (.o8 [34,40,52,56,68] [191,201,353] [44,193,195,201,399,405,437] [244,377,348,469,279,34,42,62,54,28] [44,67,56,41,53,47,33,31,16,15,13,11,7,5,3] [48,188,30,42,57,37,44,35,33,50,7] [190,302,196,348,34,38,16] []) (.o8 [8,32,38,44,50] [40,48,131,247,287] [16,34,38,50,62,449,469] [81,191,34,62,46,54,32,28] [67,63,61,43,38,69,57,50,41,53,31,16,15,21,13,11,7] [166,269,187,75,243,302,297,188,77,247,401,385,193,197,353,320,48,30,56,42,40,50,16] [190,30,58,54,44,52,40,46,16] [])
set_option maxRecDepth 4000 in
def db_4_1 : OTree Clause :=
  .n (.o8 [72,186,74] [9,25,27,29,33,39,45,47,59,63,65,69] [8,301,303,315] [78,75,73,54,44,46,56,52,40,36,28] [36,190,80,44,52,41,55,32,31,28,27,23,21,19,15,13,7,5] [190,194,50,36,42] [188,190,64,194,48,34,196,30,40,16] [19,27,7]) (.o8 [130,248,136] [38,40,50,52,54] [16,62,197] [402,127,198,187,252,75,73,62] [47,41,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [301,152,137,254,296,77,225,303,191,348,34,62,50,38,36,52,8] [138,187,196,191,198,53,59,37,39,50,7] []) (.o8 [190,348,192] [30,34,50,56,60] [30,38,50,243,329] [187,243,131,128,252,143,191,75,73,62,56,52,42,46,36,34,28] [132,300,296,79,48] [351,143,122,353,79,48,34,44,38,52,8] [243,187,251,191,62,194,58,138,348,302,196,30,36,40,50,16] []) (.o8 [296,376,326] [30,32,34,40,46] [16,46,79,95,349,351,371] [194,79,139,135,190,75,44,34,36,54,32,28] [75,58,48,34,246,62,79,191,81,32,30,28] [196,188,298,30,44,50,8] [53,57,69,61,33,63,45,37,59,30,50,7] []) (.o8 [36,42,54,68] [3,11,19,21,25,31,33,35,43,45,47,49] [16,58,399,403] [142,139,189,128,191,44,36,32] [34,56,191,66,62,55,43,80,41,47,32,30,28,25,21,19,11,9,7,5,3] [473,238,60,62,30,40,44,50,8] [61,198,190,45,37,47,50,7] []) (.o8 [1,3,5,7,37,43,47,49,55,59,65,67,69] [8,28] [34,38,48,52,56,145,173,509,513] [69,45,11,13,15,17,35,41,53,57,49] [81,48,58,68,52,32,30,250,196] [302,129,190,189,145,351,246,56,48,30,50,38,194,80] [49,37,45,19,25,39,33,35,43] []) (.o8 [34,48,52,56,68] [62,66,68] [30,42,44,50,52,283,473] [186,194,42,54,32] [250,84,86,225,79,189,191,54,42,38,34,478,56,50] [56,44,41,39,50,7] [40,47,50,7] []) (.o8 [16,32,38,50,58] [66,137,141,401] [16,40,191,197,229,353,355,371,453] [143,200,145,350,76,357,399,190,34,139,66,52,196] [42,45,38,68,41,53,47,33,31,25,23,27,19,13,11,5,3] [78,189,304,187,60,46,30,138,56,42,40,50] [40,37,7] [])
set_option maxRecDepth 4000 in
def db_4_2 : OTree Clause :=
  .n (.o8 [72,234,122] [9,25,27,29,33,39,47,57,59,63,65,69] [46,351,353] [54,41,3,36,35,33,31,39,25,21,19,11] [189,164,355,441,129,73,357,243,77,62,48,56,36,75,191,42,52,32,28] [51,40,39,57,36,42,52,47,33,29,25,23,27,13,11,9,5,3] [352,250,458,52,30,40] []) (.o8 [130,290,182] [38,42,50,54,62] [34,44,56,129,225] [76,200,134,189,74,56,62,36,34,28] [191,34,81,42,46,52,32,28] [191,246,34,44,50,38,36,52,8] [138,302,191,196,199,30,34,46] []) (.o8 [192,402,198] [32,34,36,52,54] [28,50] [284,125,443,85,356,130,198,129,252,135,191,56,46,36] [189,84,79,191,248,400,77,58,44,246,139,36,52,40,32,28] [191,48,54,34,44,50,38,52,8] [58,138,48,47,39,50,7] []) (.o8 [300,432,328] [30,32,40,46,48] [32,34,139,143,145,169,449] [76,449,303,139,143,134,191,129,75,62,66,34,36,54,32,28] [297,306,188,245,129,36,62,56,79,30,250] [145,201,353,190,44,139] [49,44,37,47,30,50,7] []) (.o8 [36,46,48,54] [3,11,19,21,25,31,33,37,39,43,45,49] [42,52,62,137,141,175,401,441,445] [75,128,191,44,68,52,40,36,54,32,28] [252,142,198,62] [44,35,50,39,17,7] [138,302,250,52] []) (.o8 [16,34,40,48,52] [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] [16,38,131,141,145,173,255,269] [63,45,11,13,15,17,35,41,67,61,69] [47,27,25,23,21,19,17,15,13,11,9,7,5,3] [56,17,7] [49,45,47,19,25,39,33,35,43] []) (.o8 [40,48,52,56,62] [44,46,73,119,193] [34,46,66,79,87,113,349,395,405,523] [128,79,243,194,56,44,34,454,66,42,74,191,460,54,32,196] [75,431,385,250,73,83,77,189,79,197,191,48,54,42,34,56,16] [134,391,356,79,191,189,62,60,42,44,16] [48,36,41,53,45,63,57,46,38] []) (.o8 [16,38,44,50,68] [36,48,60] [50,56,139,141,143,179,479] [76,60,75,81,44,52,40,46,54,32,28] [186,194,200,42] [188,196,191,138,194,58,30,34] [61,37,7] [])
set_option maxRecDepth 4000 in
def db_4_3 : OTree Clause :=
  .n (.o8 [74,282,118] [17,25,27,29,33,45,47,57,59,63,65,69] [30,42,54,75,109] [129,255,131,73,62,44,46,196] [84,247,398,34,78,243,36,75,42,52,32] [194,44,50,38,36,42,52,16] [81,76,78,58,30,46] []) (.o8 [132,328,172] [7,15,21,23,29,31,39,43,53,63,65,67] [32,44,56,191,385] [193,231,451,175,296,201,306,125,245,303,77,135,191,189,131,73,56,62,44,36,42,34,28] [244,77,243,350,75,46,32,28] [130,254,186,44,139] [138,198,37,39,50,7] []) (.o8 [196,470,226] [32,36,52,54,58] [32,189,199,303] [131,132,300,129,253,143,200,62,52,42] [72,79,190,84,58,32] [31,35,43,57,33,38,37,52,8,7] [135,141,245,355,40] []) (.o8 [304,476,338] [30,34,40,42,46] [28,30,48,58,66,75,107,109,287,291,643] [75,73,44,62,66,34,36,54,32,28] [53,79,191,81,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [297,352,196,252,189,242,191,56,54,48,30,40,44,50,8] [52,45,37,47,30,50,7] []) (.o8 [36,46,58,66] [3,11,19,21,25,31,33,39,41,43,45,49] [36,42,471,491] [74,134,52,36,54,32,250] [191,53,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [186,78,200,189,348,30,40,56,62,438,50,194] [69,61,45,37,47,50,7] []) (.o8 [16,34,40,56,66] [24,3,5,11,13,21,23,27] [16,50,56,479] [63,69,11,13,15,17,45,67,57,35,49] [353,405,349,243,77,240,421,72,296,109,80,34,66,46,32,30,250] [247,288,252,302,191,242,189,54,48,42,30,478,56,44,16] [40,53,23,25,27,38] []) (.o8 [1,11,13,15,17,35,41,45,53,57,67,69] [44,48,68] [34,32,5,7,13,15,19,21,27,29,41] [53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [75,141,320,129,77,79,131,197,190,54,42,16] [129,78,232,73,187,193,189,194,86,56,30,52,404,48,42,50,16] [194,190,42,34,46,38,50,16] []) (.o8 [16,38,50,56,68] [34,36,297,299,349] [50,52,139,141,143,179,459] [76,56,296,189,191,46] [195,64,81] [188,85,194,191,46,34] [58,57,44,47,7] [])
set_option maxRecDepth 4000 in
def db_4_4 : OTree Clause :=
  .n (.o8 [76,330,116] [28,30,52,54,62] [36,42,54,245,281,383] [307,357,350,36] [78,302,84,34,32] [10] [131,135,287,48,40] []) (.o8 [134,376,164] [7,15,21,23,31,39,41,43,51,53,55,65] [16,56,139,143] [140,134,75,42] [75,191,81,36,34,66,62,46,52,32,28] [301,141,131,244,303,242,77,34,42,38,52,8] [58,187,200,250,81,198,36,50,16] []) (.o8 [200,522,240] [5,13,19,23,27,31,33,35,37,55,57,59] [30,305,307] [187,130,175,490,141,243,327,107,234,129,253,137,350,191,75,73,62,52,42,46,28] [72,296,300,191,66,56,81,46,40,28] [188,352,186,297,298,30,44,50,38,8] [131,243,63,47,39,50,7] []) (.o8 [348,416,376] [30,36,40,44,46] [28,56,62,189,303,327,341] [75,350,355,72,62,54,32,28] [128,200,68,48,81] [145,297,196,252,189,242,191,56,54,48,30,40,44,50,8] [187,189,302,191,30,38,50] []) (.o8 [42,46,48,54] [3,11,19,21,25,31,35,37,39,41,45,49] [32,46,60,73,111,193,239,421] [81,190,68,52,36,54,32,28] [166,128,198,245,136,73,428,79,36,191,52,75,466,32,30,196] [297,231,128,333,460,54,77,178,79,191,189,42,44,50,139] [53,45,47,50,7] []) (.o8 [16,34,48,56,66] [66,131,247] [16,36,52,56,143,171,403,593] [63,61,11,13,15,17,53,57,41,49,69] [69,45,43,53,41,46,32,30,28,27,23,21,19,17,15,13,11,7,5] [351,141,247,131,252,245,137,145,242,54,48,42] [51,63,7,23,39,65,31,67,43,55] []) (.o8 [1,11,13,15,17,35,41,49,57,61,67,69] [8,129,139,153,193,399] [34,48,52,54,357,381,383,497,509,511] [43,63,52,41,37,47,54,32,31,39,51,65,27,25,23,21,19,17,15,11,9,7,3] [56,41,53,47,33,31,16,15,13,11,7,5,3] [242,306,300,42] [194,190,60,40,36,46,38,50,16] []) (.o8 [16,44,50,56,58] [48,87,405] [8,38,44,50,473,507] [53,41,55,31,39,51,65,27,25,23,21,15,13,11,7,5,3] [68,57,36,55,42,53,33,31,23,27,19,13,5] [189,187,194,136,138,56,36,40,50] [143,297,370,129,30,52,62,42,194,86,56,7] [])
set_option maxRecDepth 4000 in
def db_4_5 : OTree Clause :=
  .n (.o8 [78,384,124] [28,42,52,54,66] [42,249,255] [255,107,350,190,75,73,28] [243,398,194,34,62,36,74,191,42,52,32,28] [38,33,42,36,52,8,17,27] [190,196,198,30] []) (.o8 [138,446,166] [7,15,21,23,31,39,43,51,55,63,65,67] [16,44,135,145,371] [252,128,357,81,78,75,73,62,56,52,42,46,36,34,28] [76,190,107,80,36,34,66,46,52,32,28] [143,79,253,250,314,303,244,34,48,56,42,50,52,8] [68,57,304,242,370,44,53,59,187,131,138,191,30,198,35,36,40,33,7] []) (.o8 [242,334,282] [5,13,19,23,27,31,33,35,55,57,59,61] [36,42,52,75,123,247,281] [75,73,62,56,52,42,46,36,34,28] [76,86,80,32] [187,48,60,30,44,50,38,52,8] [78,136,83,252,251,81,36,40] []) (.o8 [352,462,388] [32,34,42,44,46] [32,36,429,451] [304,82,79,296,75,36,54,32,250] [56,54,43,53,135,191,81,41,47,32,30,28,25,23,21,19,15,11,7,3] [85,301,54] [35,198,45,47,30,50,7] []) (.o8 [42,48,54,60] [3,11,19,21,25,31,35,39,41,43,47,49] [28,42,52,62,245,355,377,381,391] [142,84] [302,79,189,68,36,48,62,191,52,80,32,30,28] [42,37,44,50,39,17,7] [198,48,58,40,52,36,38,50,16] []) (.o8 [16,40,44,56,60] [46,73,79,191] [34,40,42,54,175,181] [63,45,11,13,15,35,41,67,57,61,69] [296,78,60,348] [404,401,306,73,196,129,189,48,42,478,56,200,44] [43,41,31,19,25,37,45,49,33] []) (.o8 [1,11,13,15,17,41,45,49,53,57,61,69] [16,68,399] [16,40,48,56,143,145,489,497,513] [76,194,58,48,44,75,191,81,52,54,32,28] [87,134,141,321,133,249,199,186,189,79,66,36,16] [321,143,56,16] [194,60,40,36,52,46,38,50,16] []) (.o8 [16,46,50,56,64] [50,54,58,189,237] [30,40,44,48,145,167,405,419] [79,243,77,384,56,42,75,36,52,32,28] [302,196,242,189,44,54,56,36,42,50,40,16] [250,76,242,58,54,50] [140,244,243,75,132,30,42,36] [])
set_option maxRecDepth 4000 in
def db_4_6 : OTree Clause :=
  .n (.o8 [82,472,118] [30,38,50,52,66] [52,56,62,129,235] [36,43,54,41,34,33,31,28,27,25,23,21,19,17,15,11,9,7,3] [79,300,243,77,36,75,42,32,250] [250,333,302,77,42,450,36,80] [53,30,35,37,39,50,7] []) (.o8 [142,486,172] [30,32,34,52,54] [34,40,52,131,279] [249,243,441,327,107,252,189,300,77,75,62,56,52,42,46,36,28] [76,62,36,81,52,32,28] [248,497,75,143,513,357,243,244,79,34,48,56,42,50,38,52,80] [134,403,66,44,75,187,143,194,73,58,196,191,30,36,40,50,16] []) (.o8 [244,384,288] [5,13,19,23,27,31,33,37,53,55,59,61] [62,137,139,141,399,401,445] [42,34,41,36,54,32,17,15,13,11] [79,34,66,58,191,80,46,52,40,32,28] [79,201,190,48,44,8] [198,30,39,50,7] []) (.o8 [8,36,42,48] [3,11,19,21,25,31,33,35,37,39,41,47] [34,5,7,13,15,19,21,27,29,39,41] [67,128,191,41,36,47,54,32,31,28,25,23,21,19,17,15,13,11,7,3] [54,43,52,41,47,32,30,28,27,25,17,15,13,11,9,7,5,3] [134,356,189,190,56] [47,30,50,7] []) (.o8 [46,54,66,68] [3,11,19,21,25,33,35,37,39,41,43,49] [16,50,52,253,269] [61,49,3,5,7,9,37,47,43,55,65,67] [73,303,77,79,189,68,36,48,62,191,52,109,75,139,32,30,28] [302,189,42,36,56,62,40,34,50,8] [59,49,7,9,47,69,43,55,61,67] []) (.o8 [16,40,52,56,62] [77,85,301] [16,52,137,141,143,145,441,509] [45,57,11,13,15,41,67,53,63,49,69] [76,129,86,56,30,196] [129,304,250,197,191,54,42,30,56,44,16] [55,35,57,19,23,27,33,59,37,53] []) (.o8 [1,11,13,15,35,41,45,49,57,61,67,69] [54,66,131,133,181,243,345] [42,38,3,5,11,13,21,23,25,27,53,55] [242,248,58,250] [191,66,54,44,36,38,34,50,16] [42,41,39,50,7] [194,66,34,36,52,46,38,50,16] []) (.o8 [28,32,44,56,68] [28,81,83,107] [16,44,56,493,513] [59,34,37,44,47,52,41,55,32,31,28,27,23,21,19,15,13,9,7,5,3] [54,56,36,42,35,39,50,40,47,33,31,16,19,21,11,3] [48,79,194,53,55,58,250,190,198,30,43,40,39,7] [226,593,137,143,128,196,145,7] [])
set_option maxRecDepth 4000 in
def db_4_7 : OTree Clause :=
  .n (.o8 [86,512,124] [30,40,42,50,66] [50,52,62,243,341] [128,353,200,190,139,44] [242,77,36,356,75,42,32,250] [42,36,52,17,7] [188,254,245,190,196,30] []) (.o8 [186,244,190] [30,32,36,52,58] [30,34,40,297,331] [143,128,81,191,75,73,62,56,52,42,46,36,34,28] [75,165,77,143,194,58,44,66,36,191,52,40,32,28] [353,307,187,188,191,298,34,42,44,50,38,52,8] [63,53,69,45,252,59,196,81,198,47,36,43,40,39,7] []) (.o8 [248,442,288] [5,13,19,23,27,31,37,51,53,57,59,61] [34,36,403,405,431] [79,403,164,139,143,191,128,75,73,44,66,34,36,54,32,28] [82,58,46,466,32,196] [187,48,56,30,42,44,50,52,8] [198,138,63,39,50,7] []) (.o8 [8,42,48,60] [3,11,19,21,25,31,33,35,37,41,43,45] [8,36,451] [79,297,143,75,128,190,62,48,52,36,54,32,28] [56,54,43,53,199,355,81,41,47,32,30,28,25,23,21,19,15,11,7,3] [132,242,296,40] [198,37,30,50,7] []) (.o8 [1,3,5,7,9,37,43,47,55,59,61,65,69] [3,11,19,21,25,33,35,37,41,43,45,47] [40,38,3,5,11,13,21,23,25,27,53] [43,69,3,5,7,9,37,47,67,59,65,61] [201,471,192,36,296,79,246,191,80,32,30,28] [37,35,17,7] [51,57,19,23,27,31,59,61,33,35] []) (.o8 [34,40,44,48,56] [34,133,135,297] [32,36,40,52,303,331,451,453,459,489] [62,128,75,191,81,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [41,27,25,23,21,19,17,15,13,11,9,7,5,3] [141,191,129,242,52,58,189,42,44,16] [355,189,250,200,191,36,38,50] []) (.o8 [1,11,13,15,35,41,49,57,61,63,67,69] [40,48,75,117,247,287] [16,48,58,62,133,183,299,321,339,341] [191,80,58,48,44,52,40,54,32,28] [469,250,62,54,38,34,50,16] [47,31,37,39,7] [53,48,37,7] []) (.o8 [28,32,46,62,68] [32,46,73,77,111,189,337] [44,48,58,133,183,299,335,339] [56,36,74,191,42,44,52,32,28] [34,56,36,52,16,15,13,11,7,5,3] [187,250,16,94,64,58,198,50] [42,57,45,46,7] [])
def db4 : OTree Clause := .n db_4_0 db_4_1 db_4_2 db_4_3 db_4_4 db_4_5 db_4_6 db_4_7

set_option maxRecDepth 4000 in
def db_5_0 : OTree Clause :=
  .n (.o8 [70,140,82] [9,17,25,27,39,45,51,57,59,63,65,69] [32,46,58,191,387] [79,303,242,77,73,46,56,36,196] [76,36,80,42,52,32,250] [191,187,133,305,201,50,38,81,36,52] [190,511,194,84,236,54,48,44,196,30,40] [59,65,57,45,46,7]) (.o8 [128,200,144] [30,40,50,62,66] [28,62,129,139,165] [77,254,145,78,137,128,135,189,75,73,56,62,44,36,42,54,34,28] [36,80,42,45,47,52,41,55,32,31,28,27,25,23,21,19,17,15,13,11,9,7,3] [189,48,40,56,50,38,36,8] [353,296,78,188,30,34,46] []) (.o8 [188,298,192] [30,34,36,50,56] [34,297,307,357] [143,81,191,75,73,62,56,52,42,46,36,34,28] [399,145,403,350,135,72,194,143,348,191,48,58,62,80,36,52,40,32,28] [244,247,401,297,131,201,249,191,34,42,44,50,38,52,8] [58,48,63,30,39,50,7] []) (.o8 [254,514,290] [5,13,19,23,27,33,35,37,53,55,59,61] [16,62,137,141,401,445] [107,81,28,143,224,191,128,75,73,66,34,36,54,32] [56,53,43,54,79,191,81,41,47,32,30,28,25,23,21,19,15,11,7,3] [244,297,77,196,252,242,79,191,60,40,42,44] [255,246,58,30,38,16] []) (.o8 [36,42,48,58] [3,11,19,21,25,31,33,35,39,43,45,49] [16,42,50,187,193,197,231,247,269,401,425,595] [79,75,190,62,48,52,36,54,32,28] [56,191,54,43,53,80,41,47,32,30,28,25,23,21,19,15,11,7,3] [56,30,40,43,36,44,50,8,7] [40,52,69,37,47,50,7] []) (.o8 [1,3,5,7,9,43,47,49,55,59,61,65,67] [3,11,19,21,25,37,39,41,43,45,47,49] [34,38,42,50,52,279,469] [69,43,3,5,7,9,47,67,59,55,65,49] [41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [44,37,17,7] [35,33,57,19,23,27,37,55,31,59] []) (.o8 [34,40,52,62,68] [30,243,245,297] [28,36,44,193,201,227,399,405,417,451,641] [247,377,133,243,348,469,296,189,279,56,34,42,62,131,54,28] [42,38,62,50,53,25,23,27,13,11,5,3] [30,42,37,44,41,39,50,7] [352,194,302,348,34,16] []) (.o8 [8,32,38,50,56] [40,42,48,175] [16,38,247,249,255,269,401,405,423,433] [191,34,62,46,54,32,28] [37,61,43,38,57,50,41,53,47,33,31,16,27,19,13,11,5,3] [47,30,56,35,37,42,39,50,7] [35,61,40,37,7] [])
set_option maxRecDepth 4000 in
def db_5_1 : OTree Clause :=
  .n (.o8 [72,188,76] [9,25,27,29,33,39,45,51,57,59,63,69] [58,301,303] [128,79,73,46,40,196] [44,47,41,55,32,31,28,27,25,23,21,19,15,13,11,9,7,5,3] [187,194,189,50,38,34,57,36,42,52,47,33,16,27,9] [301,299,189,356,190,64,194,48,58,34,196,16] [19,7]) (.o8 [130,250,138] [38,40,50,52,62] [16,62,251,269] [400,354,119,79,191,73,44,196] [36,42,46,41,55,32,31,28,23,21,17,15,13,11,7] [191,189,34,48,62,50,38,36,52,8] [198,53,30,37,39,50,7] []) (.o8 [190,350,194] [30,36,50,52,56] [30,38,50,245,379] [243,131,128,252,143,191,75,73,62,56,52,42,46,36,34,28] [79,191,48,58,62,80,36,52,40,32,28] [130,242,244,34] [129,301,188,290,178,391,297,135,321,187,191,143,62,58,133,30,36,40,50,16] []) (.o8 [296,390,340] [30,32,34,42,44] [16,58,137,143,183,403] [79,164,139,143,190,128,75,73,44,34,36,54,32,28] [34,246,69,62,56,43,55,79,191,81,41,47,32,30,28,25,21,19,11,9,7,5,3] [302,297,187,191,60,56,30,40,42,44,50,8] [33,63,45,190,37,47,30,50,7] []) (.o8 [36,42,58,60] [3,11,19,21,25,31,33,37,39,41,43,45] [28,46,56,73,77,81,107,125,189,303,327,337] [81,75,128,191,44,68,52,40,36,54,32,28] [87,79,36,48,66,109,466,32,30] [403,143,116,75,249,145,245,187,79,60,62,30,40,36,44,50,8] [56,45,37,47,50,7] []) (.o8 [1,3,5,7,37,43,47,55,59,61,65,67,69] [14,16] [8,38,48,56,201,233,457,513] [45,49,11,13,15,17,35,41,67,57,69] [76,296,80,58,32] [189,66,56,48,30,50,38,8] [49,33,35,19,25,47,41,39,45] []) (.o8 [34,48,52,62,66] [56,73,77,125,189,193,299] [16,60,301,303,321,463] [62,191,81,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [79,77,194,196,191,112,54,42,38,34,56,50,16] [54,49,30,57,42,36,35,41,50] [198,54,52,81,200,44,36,38,50] []) (.o8 [16,32,38,50,62] [34,48,77,79,113,297,339] [34,299,301,307,403,405,431] [41,46,54,32,31,28,27,25,23,21,19,17,15,13,11,7,5,3] [34,41,53,47,33,31,16,15,13,11,7,5,3] [30,56,35,37,42,39,50,7] [53,37,7] [])
set_option maxRecDepth 4000 in
def db_5_2 : OTree Clause :=
  .n (.o8 [74,242,76] [9,25,27,29,33,45,47,57,59,63,65,69] [8,46] [43,41,36,35,33,31,28,25,23,21,19,15,11,7,3] [73,84,243,62,48,56,36,75,191,42,81,52,32,28] [76,143,242,36,42,52] [190,198,52,58,30,46,40,50,16] []) (.o8 [132,296,134] [40,42,50,52,54] [34,44,56,133,335] [402,252,356,175,134,74,36,42,54,34] [56,35,37,42,46,41,55,32,31,28,25,23,21,19,15,11,7,3] [190,50,38,36,8] [200,78,128,196,30,34,40,50] []) (.o8 [192,404,200] [32,34,36,52,56] [28,187,191,201,245,255,377] [468,189,356,198,129,252,191,75,73,62,56,52,42,46,36,34,28] [84,79,191,248,400,77,58,44,246,139,36,52,40,32,28] [188,190,54,50,38,194] [63,59,48,45,57,47,35,36,40,39,7] []) (.o8 [300,436,334] [30,32,42,44,48] [28,32,58,62,201,515,519] [139,143,134,191,129,75,73,62,66,34,36,54,32,28] [73,222,75,36,62,79,191,81,32,30,28] [87,351,42] [190,37,47,30,50,7] []) (.o8 [36,46,48,58] [3,11,19,21,25,31,33,37,39,43,47,49] [34,52,56,62,143,403,499] [128,191,44,68,52,40,36,54,32,28] [188,245,56,191,62,139,32,30,28] [37,45,35,39,17,7] [188,194,250,200,198,34,58,52,16] []) (.o8 [16,34,40,48,56] [2,5] [34,42,48,54,247,279,287] [61,49,11,13,15,17,35,53,41,67,69] [42,53,41,46,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [30,62,57,45,36,34,41,50,38,53,69,17] [35,49,33,19,25,43,45,31,47] []) (.o8 [40,48,52,56,66] [44,48,73,119,193,233] [46,135,139,145,177,349,353,399,405] [129,296,189,56,44,191] [250,189,79,191,48,54,42,38,34,56,50,16] [269,141,62,138,16] [53,50,7] []) (.o8 [16,38,46,50,56] [48,60,133,135,297,339,389] [34,40,44,50,56,179] [242,355,190,40,32,250] [189,191,187,194,84,58,44,54,42,34,50] [30,37,42,39,50,7] [37,7] [])
set_option maxRecDepth 4000 in
def db_5_3 : OTree Clause :=
  .n (.o8 [74,288,124] [28,30,40,52,54] [30,42,77,79,109,297,333] [190,255,194,46,28] [194,300,78,62,75,191,42,81,32,28] [36,42,47,33,31,15,13,11,9,7,5,3] [198,52,48,58,30,46,40,50,16] []) (.o8 [132,332,174] [7,15,21,23,29,31,39,53,55,63,65,67] [32,34,44,297,335] [73,56,62,44,36,42,54,34,28] [62,230,199,195,355,34,37,42,46,52,55,32,31,28,27,23,19,13,5] [33,36,52,17,7] [198,37,39,50,7] []) (.o8 [196,476,232] [32,36,52,54,60] [32,191,201,353] [143,191,75,73,62,56,52,42,46,36,34,28] [139,403,165,248,169,399,143,58,34,145,52,40,32,28] [188,187,191,348,60,30,44,50,38,52,8] [242,355,63,47,39,50,7] []) (.o8 [306,518,340] [30,34,40,44,46] [28,30,48,58,62,66,107,109,127,643] [134,143,111,400,128,431,296,191,246,73,34,36,32] [62,44,52,43,55,47,32,30,28,9,7,5,3] [352,196,252,189,242,191,56,54,48,30,40,44,50,8] [357,461,180,131,141,457,86,252,73,243,255,133,200,353,189,136,94,54,48,34,30,38,50,16] []) (.o8 [36,46,60,66] [3,11,19,21,25,31,33,39,41,43,47,49] [34,52,141,143,145,469,509] [81,401,134,191,68,52,40,36,54,32,28] [58,77,189,199,190,32] [302,297,189,191,30,48,40,36,56,62,50,8] [61,45,37,47,50,7] []) (.o8 [16,34,40,56,68] [18,5,7,13,15,21] [34,42,48,54,113] [69,49,11,13,15,17,45,35,61,67,63] [189,109,80,191,60,34,62,66,46,466,32,30,250,196] [302,191,189,54,48,42,30,56,44,50,16] [34,42,57,38,53,50,41,69,25,23,27] []) (.o8 [1,11,13,15,17,35,41,45,53,61,67,69] [44,46,191,193,349] [16,48,58,64,95] [62,52,41,37,47,54,32,31,28,25,21,19,11,9,7,5,3] [194,77,189,79,190,48,54,42,56,50,16] [306,77,133,252,287,143,137,242,404,48,42] [198,128,200,190,34] []) (.o8 [16,38,50,58,62] [34,36,48,299,339] [38,44,139,141,145,173,473] [75,191,81,45,37,43,52,40,46,54,32,31,28,25,21,19,17,15,13,11,3] [191,189,64,56,36,42,34,50,40,16] [59,55,37,42,39,50,7] [54,59,57,42,47,7] [])
set_option maxRecDepth 4000 in
def db_5_4 : OTree Clause :=
  .n (.o8 [76,334,118] [28,30,52,54,66] [30,36,42,297,333] [242,296,306,355] [56,48,34,37,75,42,81,47,52,55,32,28,9,7,5,3] [20] [194,60,143,128,188] []) (.o8 [134,378,178] [7,15,21,23,31,39,41,43,51,53,63,65] [56,189,199,303] [134,75,73,62,58,52,42,36,34,28] [191,81,36,34,66,62,46,52,32,28] [353,191,189,348,34,56,42,50,38,52,8] [195,45,59,197,47,39,7] []) (.o8 [242,296,244] [5,13,19,23,27,31,33,35,37,55,59,61] [30,355,357] [243,327,107,129,253,132,142,200,350,77,191,75,73,62,56,52,42,46,36,28] [140,137,399,139,400,246,135,245,191,145,474,46,40,196] [244,352,186,298,48,44,50,38,52,8] [243,63,47,39,50,7] []) (.o8 [348,424,378] [30,36,40,44,48] [30,32,56,62,189,223,341] [34,41,36,54,32,31,28,23,21,17,15,13,11,7] [244,167,136,145,129,200,419,247,299,296,36,62,48,52,32,30,250] [297,196,252,189,242,191,56,54,48,30,40,44,50,8] [37,47,30,50,7] []) (.o8 [42,46,48,58] [3,11,19,21,25,31,35,37,39,41,47,49] [34,42,52,75,77,113,123,243,279,333] [36,47,54,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [128,198,245,136,86,192,73,428,200,243,77,79,299,189,36,164,62,191,52,75,32,30,28] [128,132,333,302,460,54,77,178,79,191,189,42,44,40,34,50,139] [56,40,61,52,47,50,7] []) (.o8 [16,40,44,48,52] [60,77,299] [16,36,52,137,143,145,171,441,509,593] [63,69,11,13,15,17,49,53,67,41,57] [53,41,27,25,23,21,19,17,15,13,11,9,7,5,3] [74,141,247,131,252,193,137,73,304,242,189,54,478,56] [55,42,23,25,27,51,53] []) (.o8 [1,11,13,15,17,35,41,49,57,63,67,69] [68,129,137,139,195] [16,34,38,46,48,371] [72,42,54,32,196] [49,63,54,45,69,57,41,53,15,13,11] [243,297,352,189,198,30,50] [248,304,189,306,350,143,135,128,60,40,50] []) (.o8 [16,44,50,56,62] [135,137,145,349,351,405] [44,50,129,139,143,179,193,199,399,403,425,493] [82,76,36,52,32,250] [36,55,42,34,39,50,40,53,47,33,31,16,15,21,13,9,7,5] [47,42,39,50,7] [201,129,30,62,42,56,46,7] [])
set_option maxRecDepth 4000 in
def db_5_5 : OTree Clause :=
  .n (.o8 [78,390,126] [28,52,54,62,66] [42,351,355] [349,145,84,79,80,44,46,36,34] [36,74,191,42,81,45,47,52,41,55,32,31,28,27,25,23,21,19,17,15,13,11,9,7,3] [62,50,39,33,49,42,52,8,7] [62,53,48,30,35,37,39,50,7] []) (.o8 [138,450,170] [7,15,21,23,39,41,43,51,53,55,63,65] [16,44,139,145] [128,357,81,78,75,73,62,56,52,42,46,36,34,28] [144,248,79,355,190,62,46] [303,244,307,187,354,188,34,48,56,42,50,52,8] [53,197,138,30,198,47,39,50,7] []) (.o8 [242,338,286] [5,13,19,23,27,31,33,37,51,53,59,61] [28,42,46,62,107,127,417,445] [73,62,56,52,42,46,36,34,28] [56,191,80,46,43,52,40,55,32,31,28,25,23,21,19,15,11,7,3] [33,38,52,17,7] [68,83,242,251,196,191,81,63,30,39,50,7] []) (.o8 [354,478,384] [32,36,38,42,48] [30,32,36,48,79,87,109,111] [351,137,135,79,48] [54,53,191,81,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [242,187,191,56,54,48,30,40,44,50,8] [62,34,47,30,50,7] []) (.o8 [42,48,54,68] [3,11,19,21,25,31,35,39,41,45,47,49] [32,36,42,48,52,381,509] [144,86] [128,136,86,200,192,73,303,77,79,299,189,36,164,62,191,52,109,75,32,30,28] [56,49,30,43,37,34,50,8,7] [190,194,196,348,58,36,38,16] []) (.o8 [16,40,44,56,66] [73,81,195] [34,40,42,44,50,379,507] [61,63,11,13,15,35,53,57,41,49,69] [78,194,86,191,60,48,62,52,32,30,196] [252,244,196,129,191,242,189,54,48,42,30,478,56,44,16] [55,49,7,9,69,43,37,67,65,59] []) (.o8 [1,11,13,15,17,41,45,49,53,57,67,69] [52,75,77,123,243,247,299] [30,40,48,54,255,287,477,511] [77,84,58,189,75,54,32,250] [134,141,321,76,249,199,186,189,79,66,36,34,16] [79,189,191,48,62,56,36,42,50,16] [40,50,7] []) (.o8 [16,46,50,58,62] [50,54,58,243,291] [30,44,50,56,139,143,167,179,447,493] [188,128,77,194,52,196] [76,304,242,54,36,42] [307,129,145,79,58,54,48,44,198,30,40,50,16] [136,78,130,189,77,30,42,194,56] [])
set_option maxRecDepth 4000 in
def db_5_6 : OTree Clause :=
  .n (.o8 [82,478,124] [30,38,50,54,62] [56,62,131,133,243,289,341] [43,54,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [131,141,248,305,351,194,135,405,145,243,68,62,34,36,356,139,42,52,28] [201,189,30,44,56,62,42,36,8] [30,35,37,39,50,7] []) (.o8 [142,490,174] [30,32,34,52,56] [30,40,133,135,167,297,331] [248,513,288,107,252,128,81,78,75,73,62,56,42,46,36,34,28] [60,62,35,47,43,52,40,31,39,25,21,19,11,3] [187,191,34,48,56,42,50,38,52,8] [58,138,30,198,47,39,50,7] []) (.o8 [244,386,290] [5,13,19,23,27,31,33,37,53,57,59,61] [46,137,139,145,177,399,405] [133,171,404,296,79,143,34,36] [191,46,40,55,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [187,243,364,354,197,190,48,30,44,50,8] [190,138,199,30,46,36,40,50,16] []) (.o8 [8,36,42,54] [3,11,19,21,25,31,33,35,37,39,41,49] [16,44,133,143,145,307,321,335,493] [66,35,41,36,47,54,31,39,25,21,19,11,3] [56,55,43,52,41,47,32,30,28,25,21,19,11,9,7,5,3] [356,242,189,190,56,54,48,40,50,8] [61,37,30,50,7] []) (.o8 [1,3,5,7,9,37,43,47,49,55,59,65,67] [3,11,19,21,25,33,35,37,39,41,45,47] [16,60,399,403,463] [69,43,3,5,7,9,37,47,67,55,65,49] [79,189,68,36,48,62,191,52,80,32,30,28] [79,132,77,189,42,36,40,50,8] [49,59,7,9,43,47,67,55,65,69] []) (.o8 [16,40,52,56,66] [79,87,351] [36,52,137,141,143,145,171,441,471,509] [45,49,11,13,15,41,57,61,63,67,69] [84,86,191,348,66,46,32,30] [252,356,84,42] [53,33,47,31,9,7] []) (.o8 [1,11,13,15,35,41,45,49,57,63,67,69] [52,54,131,181,247] [30,52,141,143,145,167,509] [195,81,58] [199,189,190,138,38,34,50] [41,39,50,7] [50,7] []) (.o8 [28,32,44,58,62] [64,81,83] [16,30,141,143,145,167,401,403,405,419,591] [76,143,34,42,52] [44,55,56,35,50,40,53,33,31,16,27,19,13,5] [49,58,34,47,37,39,50,7] [75,83,127,252,288,187,137,143,73,62,42,56,16] [])
set_option maxRecDepth 4000 in
def db_5_7 : OTree Clause :=
  .n (.o8 [86,518,126] [30,40,42,52,54] [52,56,62,243,289,341] [135,353,190,139,75,44,56,52,46,42,54,34,28] [34,191,77,36,353,75,139,42,45,47,52,41,55,32,31,28,27,25,23,21,17,15,9,7] [51,40,33,39,52,25,47,59,65,69,29,17,27] [190,58,30,34,46,40,50,16] []) (.o8 [186,246,192] [30,32,36,54,56] [52,131,141,143,253] [252,142,128,356,81,78,75,73,62,56,52,42,46,36,34,28] [36,191,81,35,47,40,55,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [307,187,188,191,298,34,42,44,50,38,52,8] [53,45,138,30,198,47,39,50,7] []) (.o8 [250,448,278] [5,13,19,23,27,31,37,51,55,57,59,61] [28,46,475] [81,242,78,107,191,73,54,32,28] [73,137,193,300,77,399,58,79,139,46,40,196] [297,132,243,196,247,252,131,201,249,191,348,30,42,44,8] [45,63,59,31,46,36,43,40,39,7] []) (.o8 [8,48,54,60] [3,11,19,21,25,31,33,35,37,41,43,47] [30,40,44,50,60,62,473,483] [194,128,190,48,36,32] [54,53,81,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [301,143,252,133,242,137,55,49,43,8,7] [72,186,196,46,16] []) (.o8 [1,3,5,7,9,37,43,47,55,59,65,67,69] [3,11,19,21,25,33,35,39,41,45,47,49] [8,44,50,73,75,119,121,187,193,247,263,283,425] [49,59,3,5,7,9,37,43,69,55,65,67] [73,68,36,189,44,66,191,52,80,32,30,28] [42,36,38,53,8,27] [51,57,19,23,27,59,61,33,35,55] []) (.o8 [34,40,44,52,56] [50,187,189,243] [28,52,62,459,499] [79,34,42,296,75,54,32,250] [69,67,63,35,49,45,52,32,30,17,15,13,11] [191,129,242,52,58,189,42,44,16] [197,191,198,64,36,38,50,16] []) (.o8 [1,11,13,15,35,45,49,57,61,63,67,69] [42,48,75,247,287] [16,44,50,129,143,179,193,199,403,425,493] [47,54,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [83,249,54] [35,44,37,42,39,50,7] [40,48,37,7] []) (.o8 [9,17,25,27,33,39,45,47,51,59,65,69] [36,46,73,77,189,227,337] [16,44,48,137,437] [296,243,62,60,36,74,191,42,44,52,28] [54,41,35,36,42,52,33,31,25,23,27,19,13,11,5,3] [250,194,94,64,348,58,191,198,30,50,16] [63,65,57,45,46,7] [])
def db5 : OTree Clause := .n db_5_0 db_5_1 db_5_2 db_5_3 db_5_4 db_5_5 db_5_6 db_5_7

set_option maxRecDepth 4000 in
def db_6_0 : OTree Clause :=
  .n (.o8 [70,142,84] [9,17,25,27,39,47,51,57,59,63,65,69] [32,36,46,297,337] [190,198,189,78,242,73,44,46,56,40,36] [78,191,80,44] [190,77,72,188,36] [83,477,76,283,252,242,187,134,191,426,58,54,48,44,30,40,50,16] [30,57,45,46,7]) (.o8 [128,222,166] [30,40,52,54,64] [62,131,139,141,251] [76,78,135,34] [76,200,191,34,356,75,80,42,52,32] [56,33,50,38,43,36,52,25,8,19] [138,250,191,46,40] []) (.o8 [188,300,194] [30,34,36,50,60] [30,32,187,191,223,245,277] [252,142,129,300,194,77,75,62,56,52,42,46,36,28] [194,84,79,191,48,58,62,80,36,52,40,32,28] [191,424,298,34,42,44,50,38,52,8] [30,198,47,39,50,7] []) (.o8 [268,592,280] [5,13,19,23,27,33,35,37,53,57,59,61] [30,40,141,143,145,167,489] [143,191,128,75,73,44,62,66,34,36,54,32,28] [59,57,53,43,54,41,47,30,51,27,25,23,21,17,15,13,11,9,7,5,3] [297,77,196,252,242,79,191,60,40,42,44] [198,190,58,30,38,50,16] []) (.o8 [36,42,48,64] [3,11,19,21,25,31,33,35,39,43,47,49] [16,56,58,193,399] [75,190,62,44,48,52,36,54,32,28] [57,54,53,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [136,350,191,44,194] [35,67,69,61,45,37,47,50,7] []) (.o8 [1,3,5,7,9,43,47,49,55,59,61,65,69] [4,8] [34,42,50,52,60,333,491] [61,43,3,5,7,9,47,67,59,55,65,69] [69,37,67,55,43,52,40,47,65,9,7,5,3] [242,302,191,189,66,56,48,30,50,38,8] [53,33,35,19,23,27,31,57,59,37] []) (.o8 [34,40,52,66,68] [243,253,305] [28,32,36,44,201,227,451,641] [254,246,48,74] [34,62,67,56,41,53,47,33,31,16,15,13,11,7,5,3] [42,37,44,41,39,50,7] [194,302,196,64,348,34,52,36,38,50,16] []) (.o8 [8,32,38,50,62] [40,48,66] [30,38,50,255,507] [76,86,34,52,54,32,250] [54,36,43,38,34,69,57,50,41,53,47,33,31,16,19,15,21,13,11,7,3] [190,46,138,198,42,40,50] [42,64,40,7] [])
set_option maxRecDepth 4000 in
def db_6_1 : OTree Clause :=
  .n (.o8 [72,190,78] [9,25,27,29,33,39,45,51,57,59,65,69] [8,58] [75,73,54,44,46,56,52,40,36,28] [76,62,36,75,42,81,52,32,28] [194,189,50,38,34,57,36,42,52,47,33,16,27,9] [242,300,302,64] [7]) (.o8 [130,252,142] [38,40,50,52,64] [32,34,129,133,169,189,225] [81,191,75,73,56,62,44,36,42,54,34,28] [165,139,62,28] [189,34,48,62,50,38,36,52,8] [250,190,199,30,46,40,50,16] []) (.o8 [190,354,196] [30,36,50,52,58] [28,187,189,199,243,253,327] [131,128,252,143,191,75,73,62,56,52,42,46,36,34,28] [191,48,58,62,80,36,52,40,32,28] [143,131,122,353,244,79,48,54,34,44,50,38,52,8] [188,290,178,391,141,401,350,247,297,135,321,187,191,143,62,194,58,133,30,36,40,50,16] []) (.o8 [296,394,344] [30,32,34,44,46] [30,36,52,243,247,281,299,419] [242,355,246,34,36,32,250] [137,141,145,348,48,66] [297,187,191,60,56,30,40,42,44,50,8] [53,35,69,57,242,63,45,41] []) (.o8 [36,42,58,64] [3,11,19,21,25,31,33,37,39,41,43,47] [28,46,56,62,73,81,107,125,127] [76,247,180,137,79,403,296,143,80,75,141,52,40,36,54,32,250] [192,403,200,73,451,79,36,191,399,66,466,32,196] [187,77,191,189,60,62,30,40,36,44,50,8] [53,45,37,47,50,7] []) (.o8 [1,3,5,7,43,47,49,55,59,61,65,67,69] [16,22] [34,42,52,243,247,279,299,333] [45,49,11,13,15,17,35,41,61,63,69] [200,192,72,48] [353,296,191,188,30,38] [35,41,37,47,19,25,39,33,43] []) (.o8 [40,44,48,52,56] [56,58,73,125,193] [30,42,44,46,50,60,447,455,463] [72,44,42,191,196] [250,352,278,469,191,54,38,34,198,16] [296,143,354,134,52] [78,356,94,44,36,16] []) (.o8 [16,32,38,50,68] [48,60,77,79,297,339,389] [16,58,299,301,321,403] [36,63,52,40,46,54,32,39,51,65,27,25,17,9] [41,53,47,33,31,16,15,13,11,7,5,3] [56,35,37,42,39,50,7] [58,61,37,7] [])
set_option maxRecDepth 4000 in
def db_6_2 : OTree Clause :=
  .n (.o8 [74,244,78] [17,25,27,29,33,39,45,47,51,59,65,69] [30,36,75,77,109,243,281] [46,42,55,36,35,33,31,51,27,23,19,13,5] [84,243,62,48,56,36,75,191,42,81,52,32,28] [44,189,194,50,40,35,57,36,42,52,33,31,16,27,19,13,5] [188,194,200,287,250,94,48,58,30,40,16] []) (.o8 [132,300,136] [40,42,50,52,62] [34,44,56,135,385] [191,134,73,56,62,44,36,42,54,34,28] [35,37,42,46,41,55,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [34,44,38,43,36,52,8,7] [199,30,37,39,50,7] []) (.o8 [192,418,222] [32,34,36,52,58] [38,191,201,353] [140,252,143,191,75,73,62,56,52,42,46,36,34,28] [128,198,188,52,196] [134,301,306,364,354,351,137,8] [59,45,47,39,50,7] []) (.o8 [300,444,340] [30,32,44,46,48] [28,32,48,58,62,233,457,643] [143,134,191,129,75,73,62,66,34,36,54,32,28] [75,36,48,66,62,56,79,191,81,32,30,28] [30,40,42,37,44,35,50,33,17,7] [53,69,63,57,35,45,41,30] []) (.o8 [36,46,48,64] [3,11,19,21,25,31,33,37,39,45,47,49] [34,56,139,143,145,449,513] [141,296,143,75,247,81,401,134,52,40,36,54,32,28] [56,191,66,62,55,43,80,41,47,32,30,28,25,21,19,11,9,7,5,3] [42,36,62,45,35,50,33,39,25,8,19] [194,250,200,198,34,58,42,52,50,16] []) (.o8 [16,34,40,48,62] [10,3,5,13] [34,38,42,50,54,279,469] [63,49,11,13,15,17,35,57,41,61,69] [44,53,46,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [17,19,7,27] [35,37,45,43,19,25,39,33,47] []) (.o8 [40,48,52,56,68] [46,48,73,193,233] [66,135,141,145,349,355,395,401,405,523] [191,81,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [251,197,198,50] [79,191,62,60,30,42,36,44,50,16] [40,48,37,50,7] []) (.o8 [16,38,46,50,58] [34,36,133,171,299] [8,56,399,403,443] [75,81,44,37,52,40,46,54,32,31,28,27,23,19,13,5] [191,58,44,54,42,34,50,40,16] [188,54,138,198,56,46,42,40,50] [49,40,45,47,35,7] [])
set_option maxRecDepth 4000 in
def db_6_3 : OTree Clause :=
  .n (.o8 [76,296,78] [28,30,40,52,62] [30,54,77,79,109,297,383] [74,73,62,44,46,28] [34,78,243,62,57,36,75,191,42,81,45,47,52,32,28,27,25,17,9] [34,39,37,52,47,33,31,16,15,13,11,7,5,3] [78,354,244,251,352,48,46,40,16] []) (.o8 [132,336,176] [7,15,21,23,29,31,41,43,53,55,63,65] [32,34,56,297,385] [36,47,42,54,41,34,33,31,28,27,25,21,19,17,11,9,3] [42,46,41,55,32,31,28,27,25,23,21,19,17,15,13,11,7,5,3] [34,40,38,43,36,52,8,7] [48,57,53,31,34,46,37,33,7] []) (.o8 [196,482,238] [34,36,50,52,54] [32,199,201] [398,285,177,333,302,86,353,139,78,75,62,52,42,46,34,250] [34,81,46,40,55,32,31,28,27,25,23,21,15,13,11,7,5,3] [248,354,353,244,79,298,48,44,52,8] [190,63,47,39,50,7] []) (.o8 [306,522,344] [30,34,40,44,48] [28,30,32,191,201,223,377] [226,135,143,400,180,128,431,246,34,36,54,196] [83,296,189,75,134,129,348,58,66,52,81,32,28] [357,145,297,353,252,189,242,191,56,54,30,40,44,50,8] [45,37,47,30,50,7] []) (.o8 [36,48,54,58] [3,11,19,21,25,31,33,39,41,45,47,49] [28,52,56,141,143,165,479] [297,306,139,134,129,191,68,36,54,32,196] [34,45,56,59,69,55,43,41,47,32,30,39,65,25,21,19,11,9,7,5,3] [303,187,135,200,189,40,36,56,62,50,8] [197,188,198,32,298,52,38,50,16] []) (.o8 [16,34,40,60,62] [26,5,7,13,15,19,21,29] [34,54,56,299,301,403,431,443] [63,69,11,13,15,17,45,67,57,35,61] [109,80,196,191,60,34,62,66,46,466,32,30,250] [251,244,128,191,189,54,48,42,30,56,44,50,16] [36,34,7,19,27,29,39,43] []) (.o8 [1,11,13,15,17,35,41,45,57,61,63,69] [16,81,95,399] [16,48,81,87,95,457] [75,42,191,81,52,41,37,47,54,32,31,28,25,21,19,11,3] [189,79,190,48,54,42,34,56,50,16] [200,189,191,56,30,52,48,46,42,50,16] [190,298,42,34,46,38,50,16] []) (.o8 [16,38,50,58,68] [60,77,85,301] [34,38,44,48,52,145,173,509] [78,74,40] [190,194,198,36] [81,58,191,198,46,34] [47,35,7] [])
set_option maxRecDepth 4000 in
def db_6_4 : OTree Clause :=
  .n (.o8 [78,352,80] [28,30,52,62,66] [54,83,85] [78,80,75,44,46,36,54,34,196] [244,243,77,58,191,42,32,28] [14] [73,191,250,63,48,59,46,40,39,7] []) (.o8 [134,382,180] [7,15,21,23,31,39,41,43,51,53,65,67] [16,56,199] [244,141,191,135,73,44,58,52,42,36,34,250] [81,36,34,66,62,46,52,32,28] [224,196,186,34,42,50,38,52] [56,129,189,187,197,50,16] []) (.o8 [242,298,246] [5,13,19,23,27,31,33,35,51,55,59,61] [40,3,5,11,13,21,23,25,27,51,53] [191,75,73,62,56,52,42,46,36,34,28] [191,77,66,56,81,46,40,32,28] [200,242,189,186,30,50,38] [63,47,39,50,7] []) (.o8 [350,438,378] [30,36,42,44,46] [28,32,56,62,193,399,417,421] [53,67,35,41,36,54,31,28,23,21,17,15,13,11,7] [143,167,141,164,75,86,247,299,296,77,52,32,30,28] [142,134,145,141,137,404,252,77,242,348,30,40] [198,69,190,45,33,36,59,47,30,38,7] []) (.o8 [42,46,48,60] [3,11,19,21,25,31,35,37,39,43,45,47] [34,42,52,75,113,123,247,279] [128,72] [82,143,247,136,86,73,77,79,299,296,36,164,191,52,75,32,30,28] [129,333,251,460,54,77,56,79,191,189,42,44,40,34,50,194] [190,198,348,58,40,36,38,50,16] []) (.o8 [16,40,44,48,56] [60,133,299] [16,52,56,62,143,499] [69,45,11,13,15,35,41,53,57,63,49] [44,42,46,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [141,247,250,252,297,245,137,145,143,73,304,191,242,189,54,48,42,30,478,56,44,16] [40,51,23,25,27,53] []) (.o8 [1,11,13,15,17,35,41,49,61,63,67,69] [8,137,139,153,399] [50,54,439,461] [81,42,63,52,41,37,47,54,32,31,28,27,25,21,19,17,11,9,3] [42,38,34,69,57,50,41,53,25,23,27,15,13,11,5,3] [189,191,56,30,52,48,46,42,50,16] [82,304,145,135,40,36] []) (.o8 [16,44,50,56,64] [48,135,137,145,351] [38,44,48,52,135,145,173,381,509] [140,42,75,191,44,196] [49,42,34,53,47,33,31,15,13,11,9,7,5,3] [188,56,52,46,36,42,40,50,16] [82,143,297,78,509,189,441,77,30,52,145,194,56,7] [])
set_option maxRecDepth 4000 in
def db_6_5 : OTree Clause :=
  .n (.o8 [80,446,108] [30,38,40,50,52] [36,85,87] [73,62,52,44,46,36,54,34,28] [191,42,81,47,41,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [352,296,189,79,50,42,36,80] [72,63,196,53,67,198,43,39,7] []) (.o8 [138,454,174] [7,15,21,23,39,41,43,51,53,55,65,67] [16,44,201] [252,129,142,306,194,77,75,62,56,42,46,36,28] [79,77,355,190,75,80,36,34,62,46,466,32] [131,253,243,304,143,52] [197,138,30,198,47,39,50,7] []) (.o8 [244,348,246] [5,13,19,23,27,31,33,37,51,55,57,59] [42,46,62,129,135,175,177,191,231,391] [75,352,194,129,83,62,42,28] [76,72,79,58,191,80,32] [30,35,63,57,45,50,38,52,69,17] [83,133,138,63,198,30,39,50,7] []) (.o8 [354,480,386] [32,36,40,44,46] [30,32,36,48,135,145,167,169,171] [81,135,79,296,75,62,48,52,128,36,54,32,28] [34,45,56,246,69,55,43,78,191,81,41,47,32,30,39,65,250,196,25,21,19,11,9,7,5,3] [187,191,56,54,48,30,40,44,50,8] [198,45,47,30,50,7] []) (.o8 [42,48,58,60] [3,11,19,21,25,31,35,39,43,45,47,49] [42,48,401,405,477] [164,106] [244,130,405,401,73,77,79,296,36,48,164,191,52,109,75,32,30,28] [30,37,44,50,39,17,7] [138,201,305,191,194,302,58,52,36,38,50] []) (.o8 [16,40,44,60,68] [8,81] [8,54,461] [63,69,11,13,15,35,49,53,67,41,57] [81,191,60,48,62,52,46,32,30,28] [178,194,73,77,134,297,191,189,54,30,200,50] [44,57,23,25,27,42,53,51] []) (.o8 [1,11,13,15,17,41,45,49,53,61,63,69] [60,66,75,77,243,293,345] [54,32,30,7,9,15,17,21,23,25,27,41,43,45,47,57,59] [44,75,191,81,43,52,40,37,47,54,32,31,28,27,25,21,19,17,11,9,7,5,3] [141,321,76,199,194,186,189,79,191,66,44,36,34,16] [129,78,189,191,62,56,30,36,50,16] [194,34,190,36,46,38,50,16] []) (.o8 [28,32,44,46,56] [42,46,73,75,187,231,285] [30,40,44,50,56,167,179] [82,403,305,296,189,137,128,78,77,384,399,56,141,73,42,36,52,32,28] [134,77,320,44,138,36,16] [129,145,79,58,54,48,44,198,30,40,50,16] [143,137,268,132,130,509,441,30,52,42,145,7] [])
set_option maxRecDepth 4000 in
def db_6_6 : OTree Clause :=
  .n (.o8 [84,486,114] [30,38,50,54,66] [52,56,62,131,289] [164,337,132,303,77,125,189,81,73,56,46,28] [141,248,351,296,194,135,405,401,145,243,68,62,34,36,356,139,42,52,28] [251,191,189,30,44,56,62,42,36,8] [35,37,39,50,7] []) (.o8 [142,494,176] [30,32,34,52,58] [30,52,133,135,167,297,381] [131,139,245,252,143,128,300,81,78,75,73,62,56,52,42,46,36,34,28] [62,36,81,35,47,40,55,32,31,28,27,25,23,21,19,13,11,5,3] [191,34,48,56,42,50,38,52,8] [63,53,45,200,138,30,198,47,39,50,7] []) (.o8 [246,398,250] [5,13,19,23,27,31,33,37,55,57,59,61] [42,137,141,145,175,401,405] [81,79,403,107,143,224,191,128,75,73,66,34,36,54,32,28] [84,193,248,399,36,56,79,190,139,46,40,196] [190,334,48,30,42,44,50,52,8] [138,63,30,39,50,7] []) (.o8 [8,36,42,60] [3,11,19,21,25,31,33,35,37,39,43,45] [42,44,62,191,193,231,349,391] [297,143,75,129,191,62,44,52,36,54,32,28] [44,57,52,135,191,81,41,47,30,28,27,25,23,21,17,15,13,11,9,7,5,3] [187,189,190,56,54,48,30,40,50,8] [198,190,37,30,50,7] []) (.o8 [1,3,5,7,9,37,43,47,49,55,59,65,69] [3,11,19,21,25,33,35,37,39,41,45,49] [16,50,52,459] [61,59,3,5,7,9,37,47,43,49,65,67] [243,136,73,145,300,77,135,189,36,48,52,109,75,466,32,30,250,196] [189,42,36,56,62,40,34,50,8] [59,69,7,9,65,47,67,43,61,55] []) (.o8 [16,44,48,52,56] [62,129,131,187] [16,50,56,187,251,269,289] [63,45,11,13,15,41,67,53,57,61,69] [81,191,48,56,66,46,32,30,196] [356,141,242,193,436,301,133,128,131,304,191,54,348,42,30,56,44,50,16] [42,33,47,36,31,9,7] []) (.o8 [1,11,13,15,35,41,45,53,57,61,63,67] [52,60,131,247,293] [30,44,50,52,56,335] [75,351,355,81,58,48,52,40,54,32,28] [198,190,81,200,36] [56,44,37,40,50,7] [48,40,47,37,7] []) (.o8 [28,32,44,58,68] [64,195,197] [16,30,401,403,405,419,427,591] [34,75,191,81,44,47,52,41,55,32,31,28,27,23,21,19,15,13,9,7,5,3] [56,36,42,35,53,47,33,31,16,15,13,11,7,5,3] [194,48,53,55,58,250,190,198,30,43,40,39,7] [131,187,77,30,62,42,56,46,7] [])
set_option maxRecDepth 4000 in
def db_6_7 : OTree Clause :=
  .n (.o8 [94,590,108] [30,40,50,52,54] [40,44,129,131,187,229,283] [242,357,254,244,34] [132,188,195,145,300,78,62,56,48,200,243,77,36,75,139,42,52,32,250] [56,50,35,40,33,39,43,36,52,25,47,19] [188,250,196,30,46,50] []) (.o8 [186,248,194] [30,32,50,52,60] [52,133,141,143,305] [131,326,243,141,62,52,28] [37,35,47,43,52,40,55,31,28,25,23,21,19,15,11,7,3] [306,188,298,44,50,38,8] [45,138,30,198,47,39,50,7] []) (.o8 [250,450,280] [5,13,19,23,27,33,35,37,51,53,59,61] [36,5,7,13,15,19,21,27,29,39,41,43] [78,107,139,191,128,75,73,44,34,54,32,28] [79,46,40,55,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [30,44,35,50,52,17,7] [190,196,138,200,46,36,40,50] []) (.o8 [36,42,46,48] [3,11,19,21,25,31,33,35,37,41,45,47] [30,137,139,141,143,145,167,427,447] [143,75,128,190,62,48,52,36,54,32,28] [34,45,56,69,66,55,43,243,190,81,41,47,32,30,39,65,196,25,21,19,11,9,7,5,3] [187,191,189,56,30,40,43,36,44,50,8,7] [53,49,186,399,302,196,199,191,45,69,63,57,46,41,30,16] []) (.o8 [1,3,5,7,9,37,43,47,55,61,65,67,69] [3,11,19,21,25,33,35,39,43,45,47,49] [42,44,73,75,119,187,193,231,247,283] [61,69,3,5,7,9,37,43,49,65,67,59] [36,189,44,66,191,57,52,80,47,32,30,28,27,25,17,9] [44,36,35,41,50,38,53,8,17] [35,33,19,23,27,31,61,55,59,57] []) (.o8 [34,40,44,52,66] [38,187,191,245] [40,48,83,117,401,435,477] [128,75,191,81,53,41,37,47,54,32,31,28,27,25,23,21,19,15,13,11,7,5,3] [27,25,3,5,7,9,11,13,15,17,19,21,23] [190,143,52,194,58,189,42,200,50] [188,194,196,198,52,36,38,50,16] []) (.o8 [1,11,13,15,35,45,53,57,61,63,67,69] [40,42,79,117,349] [16,40,44,50,66,141,179,473] [36,53,41,46,54,31,28,23,21,15,7] [82,186,302,191,112,62,54,38,34,50,16] [44,37,42,39,50,7] [42,61,48,37,7] []) (.o8 [9,17,25,27,33,39,45,47,51,63,65,69] [32,36,73,79,111,191,227] [30,40,48,54,297,331,339,383] [243,62,60,36,74,191,42,44,52,32,28] [39,41,35,56,36,42,52,47,33,31,29,25,15,13,11,7,5,3] [188,196,194,348,58,191,34,30,16] [58,268,196,198,81,30,40,46,7] [])
def db6 : OTree Clause := .n db_6_0 db_6_1 db_6_2 db_6_3 db_6_4 db_6_5 db_6_6 db_6_7

set_option maxRecDepth 4000 in
def db_7_0 : OTree Clause :=
  .n (.o8 [70,144,86] [9,25,27,29,33,39,45,47,51,59,65,69] [32,46,58,297,337,387] [244,141,128,191,78,75,46,40,250] [36,79,141,80,42,44,52,32,250] [41,56,36,42,52,47,33,31,16,15,13,11,7,5,3] [73,283,187,320,134,119,302,58,54,48,44,196,30,40,50,16] [45,35,7]) (.o8 [128,226,170] [30,42,50,52,54] [16,62,131,141,269] [145,78,137,128,135,189,75,73,56,62,44,36,42,54,34,28] [59,67,48,34,37,47,52,55,31,51,65,27,23,19,13,9,7,5,3] [302,353,191,189,34,48,62,50,38,36,52,8] [353,75,78,139,63,198,59,45,30,46,39,7] []) (.o8 [188,304,196] [30,34,50,52,58] [30,50,187,191,223,245,379] [131,253,129,300,194,77,75,73,62,56,52,42,46,36,28] [351,140,137,143,79,48,58,164,139,36,28] [42,44,33,38,37,52,8,7] [31,47,35,43,40,39,7] []) (.o8 [296,348,298] [5,13,19,23,27,33,35,37,55,57,59,61] [30,36,50,58,301,427,439] [353,139,145,142,44,32] [45,35,58,43,54,41,47,39,25,21,19,11,3] [296,242,298,40,42] [190,136,189,34,58,30,38,50,16] []) (.o8 [36,42,48,68] [3,11,19,21,25,31,33,35,39,45,47,49] [30,40,42,50,197,223,229,231,447,453,455] [41,36,47,54,32,31,28,25,23,21,19,17,15,13,11,7,3] [54,53,41,47,27,25,23,21,19,17,15,13,11,9,7,5,3] [242,300,83,76] [197,73,58,42,34,52,198,190,38,50] []) (.o8 [1,3,5,7,9,43,47,49,55,59,61,67,69] [6,8] [34,42,44,50,52,60,425] [61,43,3,5,7,9,67,59,55,65,49,69] [44,43,52,40,47,32,30,28,9,7,5,3] [302,191,189,66,56,48,30,50,38,8] [59,55,23,25,27,51,40,57,46] []) (.o8 [34,44,48,52,56] [245,255,355] [16,36,137,141,143,145,171,471,593] [134,243,77,143,128,348,469,296,194,56,48,34,42,62,74,191,54,28] [62,67,56,41,53,47,33,31,16,15,13,11,7,5,3] [357,79,381,352,190,189,52,73,54,86,30,138,50] [188,128,77,302,196,64,52] []) (.o8 [8,38,44,50,56] [40,42,245,247,349] [28,36,66,249,255,281,471,523,641] [75,77,81,190,34,46,54,32,28] [34,69,41,53,47,33,31,16,15,13,11,7,5,3] [250,352,135,138,40] [138,190,58,64,34,52,40,46,16] [])
set_option maxRecDepth 4000 in
def db_7_1 : OTree Clause :=
  .n (.o8 [72,196,82] [9,25,27,29,33,39,45,51,57,63,65,69] [8,73,79,87,191,201,365] [76,74,52] [79,243,77,62,48,56,36,75,191,42,52,32,28] [195,49,61,67,63,50,41,57,36,42,16,15,13,11] [76,296,302,351,64,30] [8]) (.o8 [130,254,144] [38,40,50,52,66] [32,44,129,133,169,189,335] [307,357,36] [84,78,34,145] [191,188,50,38,36,8] [138,302,190,34,46] []) (.o8 [190,356,198] [30,36,50,52,60] [50,189,199,303] [82,194,348,243,187,128,252,143,80,78,75,62,56,52,42,46,36,34,28] [76,190,48,107,80,36,52,40,32,28] [136,34,44,438,432,50,38,52] [131,137,141,401,350,247,135,40] []) (.o8 [298,398,302] [30,32,34,46,48] [16,40,435,453,489] [139,143,79,190,128,75,73,44,62,34,36,54,32,28] [187,168,223,245,129,62,191,32,30] [167,489,143,141,506,56,30,40,44,50] [198,45,190,37,47,30,50,7] []) (.o8 [36,42,58,66] [3,11,19,21,25,31,33,37,39,41,43,49] [42,46,62,75,127,247,285] [137,79,403,296,143,80,75,401,141,68,52,40,36,54,32,250] [226,135,169,136,128,145,36,48,32,30,196] [302,132,296,191,36,44,80] [40,60,52,37,47,50,7] []) (.o8 [16,34,40,44,48] [16,24] [34,38,48,52,357,381,487,497,509] [45,69,11,13,15,17,35,41,57,53,67] [189,191,80,48,58,68,52,32,250,196] [191,188,245,30,50,38] [49,35,41,19,25,39,33,43,37] []) (.o8 [40,44,48,52,62] [56,58,77,125,299] [28,137,139,141,143,145,165] [354,133,77,143,400,137,79,243,296,431,34,246,66,42,54] [82,78,77,191,112,54,42,38,34,198,50,16] [52,61,30,57,42,36,44,35,41,50,16] [172,142,136,38,16] []) (.o8 [16,38,44,46,50] [34,36,77,113,299] [30,34,40,42,349,419] [191,81,376,44,40,46,28] [36,63,54,42,34,39,50,47,33,29,25,27,9] [30,35,37,42,39,50,7] [190,54,56,52,42,30,44,46,16] [])
set_option maxRecDepth 4000 in
def db_7_2 : OTree Clause :=
  .n (.o8 [74,250,80] [17,25,27,29,33,39,45,47,57,59,65,69] [30,42,75,77,109,243,333] [35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [194,145,300,135,48,56,191,32] [45,65,63,39,57,36,42,47,33,29,25,27,9] [76,300,304,242] []) (.o8 [132,302,138] [40,42,50,52,64] [34,56,189,191,225,297,385] [190,194,42,196] [81,34,42,46,52,32,28] [31,41,35,57,33,43,36,8,7] [30,37,39,50,7] []) (.o8 [194,426,222] [32,34,36,54,56] [38,197,201] [252,143,191,75,73,62,56,52,42,46,36,34,28] [191,400,77,58,44,246,80,36,52,40,32,28] [135,306,297,353,34,44,139] [45,47,39,50,7] []) (.o8 [302,452,330] [30,34,36,38,44] [32,34,58,62,299,341,403,421,499] [191,75,73,44,62,66,34,36,54,32,28] [53,56,43,55,79,191,81,41,47,32,30,28,25,23,21,19,15,11,9,7,5,3] [42,37,44,35,50,39,17,7] [35,45,37,47,30,50,7] []) (.o8 [36,46,48,66] [3,11,19,21,25,31,33,37,41,43,45,47] [28,36,42,52,249,281,441,471,641] [242,355,296,32,250] [76,296,79,58,80,32] [132,296,79,200,77,189,30,48,40,56,50] [197,198,34,58,42,52,38,50,16] []) (.o8 [16,34,40,48,68] [12,5,7,15] [34,48,351,357,431,497] [49,69,11,13,15,17,35,57,41,67,61] [67,69,45,43,53,41,46,32,30,28,23,21,17,15,13,11,7] [244,350,297,252,242,42] [35,45,41,43,19,25,39,33,37] []) (.o8 [44,48,52,56,62] [44,46,79,119,349] [32,34,46,349,353,399,405,421,449] [72,350,28,355,62,54,32] [469,307,188,79,250,191,112,54,42,38,34,56,50,16] [357,143,304,141,137,145,242,60,30,42,36] [35,41,37,50,7] []) (.o8 [16,38,46,50,62] [34,48,133,299,339] [16,58,77,95,299,301,321] [81,44,37,52,40,46,54,32,31,28,27,23,19,13,5] [54,49,42,34,53,47,33,31,15,13,11,9,7,5,3] [78,145,54,34,40] [40,45,47,35,7] [])
set_option maxRecDepth 4000 in
def db_7_3 : OTree Clause :=
  .n (.o8 [76,302,80] [28,30,40,52,66] [42,54,77,79,297,333,383] [190,86,194,75,189,46,36,54,34,250] [35,57,36,42,45,47,41,31,39,25,21,19,17,15,13,11,3] [39,37,52,47,33,31,16,15,13,11,7,5,3] [188,52,48,58,30,46,40,50,16] []) (.o8 [134,350,136] [7,15,21,23,29,31,41,43,53,55,65,67] [16,129,133,143,189,199,321] [54,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [76,75,86,81,36,62,52,32,28] [36,52,17,7] [37,39,50,7] []) (.o8 [198,488,228] [34,36,50,52,56] [32,303,307] [128,252,142,80,78,75,62,56,52,42,46,36,34,28] [76,36,56,81,46,40,32,196] [253,143,141,353,244,30,44,52,139] [83,194,134,242,191,63,59,44,57,30,47,35,36,40,39,7] []) (.o8 [320,594,332] [30,34,40,46,48] [32,3,5,7,11,13,15,19,21,23,25,27,29,39] [143,111,400,180,128,431,191,189,246,73,34,36,54,32,196] [189,75,134,129,348,58,66,52,191,81,32,28] [255,153,143,245,134,145,189,242,56,40,8] [188,198,60,348,44,191,30,38,50,16] []) (.o8 [36,48,54,66] [3,11,19,21,25,31,33,39,43,45,47,49] [28,32,46,56,193,399,417,421] [403,143,296,80,401,134,68,52,40,36,54,32,28] [56,59,302,355,246,69,62,55,43,41,47,32,30,28,25,21,19,11,9,7,5,3] [189,191,30,48,40,36,56,62,50,8] [198,45,37,47,50,7] []) (.o8 [16,34,44,48,52] [22,7,9,15,17,25,27] [42,46,62,73,127,193,231] [61,45,11,13,15,17,41,53,57,49,69] [191,60,34,62,66,46,32,30,28] [252,131,244,128,320,304,242,189,54,48,42,30,478,56,44,16] [32,43,7,19,27,29,36,41] []) (.o8 [1,11,13,15,17,35,41,45,57,61,67,69] [68,81,399] [16,48,58,457,497,515] [34,128,132,243,59,73,44,191,81,63,52,47,54,32,39,51,65,250,27,25,17,9] [188,200,357,190] [196,476,401,137,128,73,441,198,52,48,46] [200,189,194,86,191,42,34,46,38,50] []) (.o8 [16,38,50,62,64] [60,85,403] [34,38,44,50,52,173,179] [191,81,45,37,43,52,40,46,54,32,31,28,25,21,19,17,15,13,11,3] [302,352,138,34] [55,198,37,42,39,50,7] [42,40,46,7] [])
set_option maxRecDepth 4000 in
def db_7_4 : OTree Clause :=
  .n (.o8 [78,354,82] [28,40,42,52,54] [54,249,253] [242,248,254,36] [78,58,62,34,75,191,42,81,32,28] [32,61,49,42,52,17,7] [72,188,198,46,16] []) (.o8 [134,386,182] [7,15,21,23,31,39,41,43,51,55,63,65] [16,56,303,321] [191,135,75,73,44,58,52,42,36,34,28] [76,191,80,36,34,46,32] [244,384,251,34,56,50,38,52] [57,48,45,53,59,63,47,35,36,39,7] []) (.o8 [242,300,248] [5,13,19,23,27,31,33,35,51,57,59,61] [30,7,9,15,17,21,23,25,27,33] [128,252,143,75,73,62,56,52,42,46,36,34,28] [56,35,81,46,43,40,55,32,31,28,25,23,21,19,15,11,7,3] [191,48,60,30,44,50,38,52,8] [47,39,50,7] []) (.o8 [350,440,380] [30,36,42,44,48] [28,56,443,479,513] [42,61,57,67,35,41,36,54,17,15,13,11] [243,133,135,245,167,226,223,145,129,419,247,299,36,62,48,52,191,32,30] [251,189,242,187,191,56,54,48,30,40,44,50,8] [35,190,45,47,30,50,7] []) (.o8 [42,46,54,58] [3,11,19,21,25,31,35,37,39,43,45,49] [28,42,46,87,107] [130,74] [186,198,200,30] [302,54,56,191,189,42,44,40,34,50,8] [302,123,398,80,250,52] []) (.o8 [16,40,44,48,60] [48,79,349] [56,42,36,5,7,13,15,19,21,27,29,33,35,39,41,63] [45,49,11,13,15,35,41,57,61,67,69] [56,69,45,67,63,52,41,32,30,17,15,13,11] [140,252,297,245,137,145,143,73,191,189,54,48,42,30,478,56,44,16] [43,35,37,19,25,49,39,33,31] []) (.o8 [1,11,13,15,17,35,41,53,57,61,63,69] [16,137,139,399] [16,46,48,457] [41,47,54,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [243,305,198,189,50] [78,129,301,188,191,145,56,30,52,94,50,16] [198,80,200,190,60,40,36,46,50,16] []) (.o8 [16,44,50,56,68] [48,137,145,405] [30,38,48,52,245,287,355,381,477] [79,243,298,77,164,194,42,75,36,191,44,32,28] [42,34,53,47,33,31,15,13,11,9,7,5,3] [79,242,189,191,56,46,36,40] [143,297,132,78,130,509,189,441,77,30,52,42,145,194,56,7] [])
set_option maxRecDepth 4000 in
def db_7_5 : OTree Clause :=
  .n (.o8 [80,448,112] [30,38,42,50,52] [36,297,307,357] [86,191,72,44] [42,81,47,41,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [189,40,56,44,50,42,36,8] [53,48,198,30,35,37,39,50,7] []) (.o8 [138,460,180] [7,15,21,23,39,41,43,51,53,63,65,67] [16,44,353,371] [244,327,107,253,441,234,129,189,142,306,350,135,191,75,62,52,42,46,28] [41,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [304,79,143,302,244,187,354,200,188,34,48,56,42,50,38,52,80] [250,58,138,191,30,198,36,40,50,16] []) (.o8 [244,350,248] [5,13,19,23,27,31,33,37,51,55,57,61] [62,135,139,141,145,353,355,391,519] [42,46,36,55,41,34,33,31,28,27,25,23,21,19,15,13,11,7,5,3] [131,296,245,355,52,40,32,250] [43,31,35,45,38,37,52,8,7] [82,196,191,145,46,40] []) (.o8 [356,498,390] [34,36,38,40,48] [56,193,195,199,399,403,443] [350,306,79,296,75,48,52,36,54,32,250] [297,245,129,56,62,191,32,30,250,196] [242,191,56,54,48,30,40,44,50,8] [35,45,47,30,50,7] []) (.o8 [46,48,54,58] [3,11,19,21,25,31,37,39,41,43,45,47] [36,48,403,405,497] [166,108] [200,192,73,303,77,79,189,36,48,164,62,191,52,109,75,32,30,28] [37,44,50,39,17,7] [188,194,302,196,348,58,52,36,38,50,16] []) (.o8 [16,40,48,52,56] [8,195] [8,44,191,193,349,353,365,399] [63,49,11,13,15,35,57,41,61,67,69] [78,80,191,46,32,30,196] [252,196,129,304,191,242,189,54,48,42,30,478,56,44,16] [55,42,23,25,27,51,40] []) (.o8 [1,11,13,15,17,41,45,49,57,61,63,67] [52,54,75,123,247] [44,32,30,3,5,7,9,11,13,15,17,21,23,25,27,51,53,57,59] [45,63,43,52,37,47,54,32,31,39,51,65,27,25,21,19,17,11,9,3] [76,196,194,94,186,189,79,191,66,54,44,36,34,16] [189,191,48,62,56,30,36,42,50,16] [34,190,16,36,46,38,50] []) (.o8 [28,32,44,46,58] [38,42,46,191,231] [30,40,48,54,355,383,477,511] [84,377,165,145,248,403,305,298,421,137,78,384,399,56,141,42,36,52,32,28] [82,145,135,77,304,36,40] [307,137,76,242,143,58,348,30,16] [129,30,62,42,56,46,7] [])
set_option maxRecDepth 4000 in
def db_7_6 : OTree Clause :=
  .n (.o8 [84,488,116] [30,38,50,62,66] [52,56,187,189,235,243,289] [77,128,384,78,81,75,73,176,56,52,46,42,54,34,28] [194,78,405,401,145,300,243,68,62,34,191,36,356,75,139,42,52,32,28] [191,189,30,44,56,62,42,36,52,8] [188,190,250,58,30,46,50] []) (.o8 [144,506,178] [30,32,34,52,60] [40,52,133,135,297,331,381] [440,187,243,297,254,350,139,245,143,189,145,194,56,52,34,250] [305,137,139,243,399,246,133,143,480,58,52] [45,33,38,52,17,7] [53,45,200,138,30,198,47,39,50,7] []) (.o8 [246,402,252] [5,13,19,23,27,31,33,51,55,57,59,61] [34,46,56,62,139,177,399,449] [194,134,449,303,79,403,139,143,224,191,128,73,34,36,54,32,196] [56,79,190,80,46,43,52,40,55,32,31,28,25,23,21,19,15,11,7,3] [189,351,141,75,84,297,283,48,56,30,42,44,50,52,8] [137,63,30,39,50,7] []) (.o8 [8,36,42,66] [3,11,19,21,25,31,33,35,37,39,43,47] [30,36,44,50,60,335,493] [82,133,296,143,75,79,52,36,54,32,250] [34,45,57,55,43,52,47,32,30,39,51,65,27,25,17,9,7,5,3] [189,56,54,48,30,40,44,50,8] [48,352,356,302,190,60,46,16] []) (.o8 [1,3,5,7,9,37,43,47,49,55,61,65,67] [3,11,19,21,25,33,35,37,39,41,47,49] [56,81,85,125,399,403,443] [69,49,3,5,7,9,37,47,67,59,65,43] [189,68,36,48,62,191,52,80,32,30,28] [50,39,17,7] [61,37,19,23,27,33,59,51,35,53] []) (.o8 [16,44,48,52,60] [56,129,133,189] [16,40,251,255,269,453] [27,29,3,5,7,9,11,13,15,17,19,21,23,25] [191,48,56,66,52,46,32,30,250,196] [357,307,30] [138,249,189,302,196,58,52,50] []) (.o8 [1,11,13,15,35,41,45,53,57,61,63,69] [52,54,133,181,299] [8,44,48,353,365,457] [81,43,52,40,37,47,54,32,31,28,27,25,21,19,17,11,9,7,5,3] [49,43,38,34,50,41,53,47,33,31,16,19,15,21,11,7,3] [306,242,76,191,143,194,60,44,42] [42,40,30,7] []) (.o8 [28,32,44,62,68] [8,249,251,263] [34,38,48,52,62,141,173,469,477] [75,191,81,44,47,41,55,32,31,28,27,25,23,21,19,15,13,11,9,7,5,3] [54,57,36,42,35,53,33,31,23,27,19,13,5] [58,190,198,47,37,39,50,7] [244,296,77,243,78,30,42,36] [])
set_option maxRecDepth 4000 in
def db_7_7 : OTree Clause :=
  .n (.o8 [128,186,130] [30,40,50,52,62] [40,62,129,135,191,229,391] [75,73,44,56,52,46,42,54,34,28] [188,141,195,145,300,78,62,56,48,200,243,77,36,75,139,42,52,32,28] [39,36,52,17,7] [188,58,30,34,46,40,50,16] []) (.o8 [186,252,198] [30,32,52,54,56] [40,131,135,145,245,255] [128,81,191,75,73,62,56,52,42,46,36,34,28] [76,86,58,243,129,66,81,36,52,32,28] [188,191,424,298,34,42,44,50,38,52,8] [64,242,73,187,252,251] []) (.o8 [250,456,286] [5,13,19,23,27,33,35,37,51,55,57,59] [16,58,133,137,143,183,301,321] [298,400,253,246] [31,27,25,23,21,19,17,15,13,11,9,7,5,3] [44,35,50,52,17,7] [138,63,39,50,7] []) (.o8 [36,42,46,54] [3,11,19,21,25,31,33,35,37,43,45,47] [8,44,193,201,399,405] [75,128,190,62,48,52,36,54,32,28] [188,200,30,196] [357,132,296,189,56,30,40,36,44,50,8] [37,30,50,7] []) (.o8 [1,3,5,7,9,37,43,47,59,61,65,67,69] [3,11,19,21,25,33,35,41,43,45,47,49] [42,50,73,77,79,121,189,191,231,297,333,379] [69,59,3,5,7,9,37,47,67,55,65,49] [34,44,63,66,57,52,47,32,30,39,51,65,27,25,17,9] [35,17,7] [53,33,19,23,27,31,61,59,55,35] []) (.o8 [34,40,44,56,60] [187,197,251] [36,40,48,52,117,123] [44,42,62,53,32,28,27,25,23,21,13,11,5,3] [26,21,19,15,13,7,5] [48,189,30,42,57,37,44,35,33,50,7] [138,189,198,64,34,48,52,36,38,50,16] []) (.o8 [1,11,13,15,41,45,49,53,57,61,63,67] [42,66,79,349,395] [16,44,50,58,199,493] [42,37,53,41,46,54,32,31,28,27,23,19,17,15,13,11,5] [76,320,143,302,81,36,48,34,16] [189,187,191,58,48,30,56,42,50,16] [61,48,37,7] []) (.o8 [9,17,25,27,33,39,45,51,59,63,65,69] [32,58,73,79,111,191,387] [50,54,58,301,439] [60,36,74,194,191,42,44,52,41,55,32,31,28,23,21,15,7] [251,242,244,50,38,36] [81,189,64,58,198,50] [198,138,30,57,45,46,7] [])
def db7 : OTree Clause := .n db_7_0 db_7_1 db_7_2 db_7_3 db_7_4 db_7_5 db_7_6 db_7_7

def db : OTree Clause := .n db0 db1 db2 db3 db4 db5 db6 db7

theorem last_empty : oget [] db 3600 = [] := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk0 : List AxTag := [.tri 0 1 2,.tri 0 1 3,.tri 0 1 4,.tri 0 1 5,.tri 0 1 8,.tri 0 1 9,.tri 0 1 10,.tri 0 1 11,.tri 0 1 26,.tri 0 1 27,.tri 0 1 28,.tri 0 1 37,.tri 0 2 3,.tri 0 2 4,.tri 0 2 5,.tri 0 2 9,.tri 0 2 10,.tri 0 2 11,.tri 0 2 29,.tri 0 2 32,.tri 0 2 38,.tri 0 3 4,.tri 0 3 5,.tri 0 3 8,.tri 0 3 10,.tri 0 3 11,.tri 0 3 20,.tri 0 3 29,.tri 0 3 34,.tri 0 3 40,.tri 0 4 5,.tri 0 4 8,.tri 0 4 9,.tri 0 4 11,.tri 0 4 20,.tri 0 4 26,.tri 0 4 32,.tri 0 4 34,.tri 0 5 8,.tri 0 5 9,.tri 0 5 10,.tri 0 5 20,.tri 0 5 26,.tri 0 5 38,.tri 0 5 40,.tri 0 5 43,.tri 0 8 27,.tri 0 8 29,.tri 0 8 32,.tri 0 8 38,.tri 0 9 28,.tri 0 9 29,.tri 0 9 34,.tri 0 9 40,.tri 0 10 31,.tri 0 10 32,.tri 0 10 34,.tri 0 10 43,.tri 0 11 37,.tri 0 11 38,.tri 0 11 40,.tri 0 11 43,.tri 0 20 27,.tri 1 2 3,.tri 1 2 4,.tri 1 2 5,.tri 1 2 7,.tri 1 2 9,.tri 1 2 10,.tri 1 2 11,.tri 1 2 27,.tri 1 2 30,.tri 1 2 33,.tri 1 2 39,.tri 1 3 4,.tri 1 3 5,.tri 1 3 7,.tri 1 3 8,.tri 1 3 10,.tri 1 3 11,.tri 1 3 16,.tri 1 3 28,.tri 1 3 30,.tri 1 3 35,.tri 1 3 41,.tri 1 4 5,.tri 1 4 7,.tri 1 4 8,.tri 1 4 9,.tri 1 4 11,.tri 1 4 16,.tri 1 4 26,.tri 1 4 31,.tri 1 4 33,.tri 1 4 35,.tri 1 5 7,.tri 1 5 8,.tri 1 5 9,.tri 1 5 10,.tri 1 5 16,.tri 1 5 26,.tri 1 5 37,.tri 1 5 39,.tri 1 5 41,.tri 1 7 27,.tri 1 7 28,.tri 1 7 31,.tri 1 7 37,.tri 1 8 27,.tri 1 8 30,.tri 1 8 33,.tri 1 8 39,.tri 1 9 28,.tri 1 9 30,.tri 1 9 35,.tri 1 9 41,.tri 1 10 31,.tri 1 10 33,.tri 1 10 35,.tri 1 11 37,.tri 1 11 39,.tri 1 11 41,.tri 1 26 30,.tri 2 3 4,.tri 2 3 5,.tri 2 3 6,.tri 2 3 7,.tri 2 3 10,.tri 2 3 11,.tri 2 3 29,.tri 2 3 30,.tri 2 3 36,.tri 2 4 5,.tri 2 4 6,.tri 2 4 7,.tri 2 4 9,.tri 2 4 11,.tri 2 4 32,.tri 2 4 33,.tri 2 4 36,.tri 2 5 6,.tri 2 5 7,.tri 2 5 9,.tri 2 5 10,.tri 2 5 38,.tri 2 5 39,.tri 2 5 42,.tri 2 6 9,.tri 2 6 10,.tri 2 6 11,.tri 2 6 27,.tri 2 7 27,.tri 2 7 29,.tri 2 7 32,.tri 2 7 38,.tri 2 9 29,.tri 2 9 30,.tri 2 9 36,.tri 2 9 42,.tri 2 10 32,.tri 2 10 33,.tri 2 10 36,.tri 2 11 38,.tri 2 11 39,.tri 2 11 45,.tri 3 4 5,.tri 3 4 6,.tri 3 4 7,.tri 3 4 8,.tri 3 4 11,.tri 3 4 16,.tri 3 4 20,.tri 3 4 34,.tri 3 4 36,.tri 3 5 6,.tri 3 5 7,.tri 3 5 8,.tri 3 5 10,.tri 3 5 16,.tri 3 5 20,.tri 3 5 40,.tri 3 5 41,.tri 3 6 8,.tri 3 6 10,.tri 3 6 11,.tri 3 7 28,.tri 3 7 29,.tri 3 7 34,.tri 3 7 40,.tri 3 8 29,.tri 3 8 30,.tri 3 8 36,.tri 3 8 42,.tri 3 10 34,.tri 3 10 35,.tri 3 10 36,.tri 3 11 40,.tri 3 11 41,.tri 3 20 30,.tri 4 5 6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk0 : checkAxList db 0 axChunk0 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk1 : List AxTag := [.tri 4 5 7,.tri 4 5 8,.tri 4 5 9,.tri 4 5 20,.tri 4 5 26,.tri 4 5 43,.tri 4 5 45,.tri 4 6 8,.tri 4 6 9,.tri 4 6 11,.tri 4 6 26,.tri 4 6 31,.tri 4 7 31,.tri 4 7 34,.tri 4 7 43,.tri 4 8 32,.tri 4 8 33,.tri 4 8 36,.tri 4 9 34,.tri 4 9 35,.tri 4 9 36,.tri 4 11 43,.tri 4 11 45,.tri 4 20 33,.tri 4 26 36,.tri 5 6 8,.tri 5 6 9,.tri 5 6 10,.tri 5 6 26,.tri 5 6 37,.tri 5 7 37,.tri 5 7 38,.tri 5 7 40,.tri 5 7 43,.tri 5 8 38,.tri 5 8 39,.tri 5 8 42,.tri 5 9 40,.tri 5 9 41,.tri 5 10 43,.tri 5 26 42,.tri 6 8 27,.tri 6 9 28,.tri 6 11 37,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk1 : checkAxList db 200 axChunk1 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk2 : List AxTag := [.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk2 : checkAxList db 400 axChunk2 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk3 : List AxTag := [.degLE 3,.degLE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk3 : checkAxList db 600 axChunk3 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk4 : List AxTag := [.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degGE 6,.sym 1 1 [2],.sym 1 5 [2,0,0,2,2],.sym 2 6 [2,2,0,0,2,2],.sym 6 3 [2,2,2],.sym 6 7 [2,2,2,0,0,2,2],.sym 8 2 [2,2],.sym 1 10 [2,0,0,2,2,0,0,2,2,2],.sym 1 12 [2,0,0,2,2,0,0,2,2,2,0,0],.sym 2 9 [2,2,0,0,2,2,0,0,2],.sym 2 13 [2,2,0,0,2,2,0,0,2,0,0,2,2],.sym 6 11 [2,2,2,0,0,2,2,0,0,2,0],.hall [0,1,6],.hall [0,2,6,46],.hall [1,2,6,46],.hall [0,3,6,45],.hall [1,3,6,45],.hall [0,4,6,42],.hall [1,4,6,42],.hall [0,5,6,36],.hall [1,5,6,36],.hall [0,6,7,12],.hall [0,2,3,44],.hall [0,2,4,41],.hall [0,2,5,35],.hall [0,2,7,8],.hall [0,7,8,16],.hall [2,7,8,16],.hall [0,3,4,39],.hall [0,3,5,33],.hall [0,3,7,9],.hall [0,4,5,30],.hall [0,4,7,10],.hall [0,5,7,11],.hall [1,2,3,43],.hall [1,2,4,40],.hall [1,2,5,34],.hall [1,2,8,20],.hall [1,3,4,38],.hall [1,3,5,32],.hall [1,4,5,29],.hall [2,3,4,37],.hall [2,3,5,31],.hall [2,3,8,9],.hall [2,8,9,26],.hall [3,8,9,26],.hall [2,4,5,28],.hall [2,4,8,10],.hall [2,5,8,11],.hall [3,4,5,27],.hall [3,4,9,10],.hall [3,5,9,11],.hall [4,5,10,11],.hall [0,2,3,6,43],.hall [1,2,6,43,45],.hall [1,2,6,43,46],.hall [1,6,43,45,46],.hall [0,2,4,6,40],.hall [0,2,6,40,41],.hall [0,4,6,40,41],.hall [0,6,41,42,46],.hall [1,2,4,6,41],.hall [0,2,5,6,34],.hall [0,2,5,34,36],.hall [0,2,6,34,35],.hall [0,2,6,34,36],.hall [0,2,6,35,36],.hall [0,5,6,34,35],.hall [0,6,35,36,46],.hall [1,2,5,6,35],.hall [1,2,6,34,35],.hall [1,2,6,34,36],.hall [1,6,34,36,46],.hall [2,5,6,34,35],.hall [0,6,7,8,20],.hall [0,6,7,8,46],.hall [0,6,7,16,46],.hall [0,6,7,20,46],.hall [1,2,6,7,8],.hall [1,2,6,7,20],.hall [1,2,6,8,16],.hall [1,2,7,8,46],.hall [1,6,7,8,16],.hall [1,6,7,8,20],.hall [1,6,7,8,46],.hall [1,6,7,20,46],.hall [2,6,7,8,20],.hall [2,7,8,20,46],.hall [6,7,8,20,46],.hall [0,3,4,6,38],.hall [0,3,4,42,45],.hall [0,3,6,38,39],.hall [0,4,6,38,39],.hall [0,4,6,39,45],.hall [0,6,39,42,45],.hall [1,3,4,6,39],.hall [1,3,4,39,45],.hall [1,3,6,38,39],.hall [1,3,6,38,42],.hall [1,4,6,38,39],.hall [1,6,38,39,45],.hall [1,6,38,42,45],.hall [3,4,6,38,39],.hall [0,3,5,6,32],.hall [0,3,6,32,36],.hall [0,3,6,33,36],.hall [0,5,6,32,33],.hall [0,5,6,33,45],.hall [0,6,32,33,36],.hall [0,6,33,36,45],.hall [1,3,5,6,33],.hall [1,3,6,32,33],.hall [1,3,6,32,36],.hall [1,6,32,33,36],.hall [1,6,32,36,45],.hall [3,5,6,32,33],.hall [3,6,32,33,36],.hall [0,6,7,9,45],.hall [1,3,6,7,9],.hall [1,3,7,9,45],.hall [1,6,7,9,45],.hall [0,4,5,29,36],.hall [0,4,5,36,42],.hall [0,4,6,29,30],.hall [0,4,6,30,36],.hall [0,5,6,29,30],.hall [0,5,6,30,42],.hall [0,6,29,30,36],.hall [0,6,30,36,42],.hall [1,4,5,36,42],.hall [1,4,6,29,30],.hall [1,4,6,29,36],.hall [1,4,6,30,36],.hall [1,5,6,29,30],.hall [1,5,6,29,42],.hall [1,6,29,36,42],.hall [4,5,6,29,30],.hall [4,6,29,30,36],.hall [0,4,7,10,42],.hall [0,6,7,10,42],.hall [1,4,6,7,10],.hall [1,4,7,10,42],.hall [1,6,7,10,42],.hall [0,5,7,11,36],.hall [0,6,7,11,36],.hall [1,5,6,7,11],.hall [1,5,7,11,36],.hall [1,6,7,11,36]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk4 : checkAxList db 800 axChunk4 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk5 : List AxTag := [.hall [0,2,3,37,39],.hall [0,2,3,37,41],.hall [0,2,4,37,39],.hall [0,2,37,41,44],.hall [2,4,37,39,41],.hall [3,4,37,39,41],.hall [0,2,3,33,35],.hall [2,5,31,33,35],.hall [0,2,3,7,26],.hall [0,2,3,9,16],.hall [0,3,7,8,9],.hall [0,3,7,9,44],.hall [0,7,8,9,26],.hall [0,7,8,9,44],.hall [2,7,8,9,44],.hall [3,7,8,9,16],.hall [3,7,8,9,44],.hall [7,8,9,16,44],.hall [7,8,9,26,44],.hall [0,2,4,28,30],.hall [0,2,4,28,35],.hall [0,2,4,30,35],.hall [0,2,5,28,30],.hall [0,2,5,28,41],.hall [0,2,28,35,41],.hall [0,4,28,30,41],.hall [0,5,28,30,35],.hall [2,4,5,30,41],.hall [2,4,28,35,41],.hall [2,5,28,35,41],.hall [4,5,28,30,35],.hall [4,5,28,35,41],.hall [0,2,4,10,16],.hall [0,4,7,10,41],.hall [0,7,8,10,41],.hall [2,7,8,10,41],.hall [4,7,8,10,16],.hall [4,7,8,10,41],.hall [7,8,10,16,41],.hall [0,2,5,11,16],.hall [0,2,7,11,35],.hall [0,7,8,11,35],.hall [2,7,8,11,35],.hall [5,7,8,11,16],.hall [5,7,8,11,35],.hall [7,8,11,16,35],.hall [0,3,4,27,30],.hall [0,3,4,27,33],.hall [0,3,4,30,33],.hall [0,3,5,27,30],.hall [0,3,5,27,39],.hall [0,3,5,30,39],.hall [0,3,27,33,39],.hall [0,4,5,27,33],.hall [0,4,5,27,39],.hall [0,4,5,33,39],.hall [0,4,27,30,39],.hall [0,4,30,33,39],.hall [0,5,30,33,39],.hall [3,5,27,30,33],.hall [3,5,30,33,39],.hall [4,5,27,30,33],.hall [0,7,9,10,39],.hall [3,7,9,10,39],.hall [4,7,9,10,39],.hall [0,3,7,9,33],.hall [0,7,9,11,33],.hall [3,5,9,11,33],.hall [3,7,9,11,33],.hall [5,7,9,11,33],.hall [0,7,10,11,30],.hall [4,5,10,11,30],.hall [4,7,10,11,30],.hall [5,7,10,11,30],.hall [1,2,3,38,40],.hall [1,2,37,40,43],.hall [1,2,38,40,43],.hall [1,3,4,40,43],.hall [1,3,38,40,43],.hall [2,3,4,38,40],.hall [2,3,4,38,43],.hall [2,4,37,38,40],.hall [2,4,38,40,43],.hall [3,4,37,38,40],.hall [3,4,37,38,43],.hall [3,4,38,40,43],.hall [1,2,3,32,34],.hall [1,2,5,32,43],.hall [2,3,5,32,34],.hall [2,3,5,32,43],.hall [2,3,5,34,43],.hall [1,2,3,9,20],.hall [1,2,8,9,43],.hall [1,2,8,26,43],.hall [1,3,8,9,43],.hall [1,3,9,20,43],.hall [1,3,9,26,43],.hall [1,8,9,20,43],.hall [1,8,9,26,43],.hall [2,3,8,9,43],.hall [2,8,9,20,43],.hall [3,8,9,20,43],.hall [1,2,4,28,29],.hall [1,2,4,28,34],.hall [1,2,4,29,34],.hall [1,2,5,28,29],.hall [1,2,5,29,40],.hall [1,2,28,34,40],.hall [1,2,29,34,40],.hall [1,4,29,34,40],.hall [1,5,29,34,40],.hall [2,4,5,29,40],.hall [2,4,5,34,40],.hall [2,4,28,29,40],.hall [2,4,29,34,40],.hall [2,5,28,29,34],.hall [2,5,28,34,40],.hall [4,5,28,29,34],.hall [4,5,28,29,40],.hall [1,2,4,10,20],.hall [1,2,8,10,40],.hall [1,4,8,10,20],.hall [1,4,8,10,40],.hall [1,4,10,20,40],.hall [1,8,10,20,40],.hall [2,4,8,10,40],.hall [2,8,10,20,40],.hall [4,8,10,20,40],.hall [1,2,5,11,20],.hall [1,2,8,11,34],.hall [1,5,8,11,20],.hall [1,5,8,11,34],.hall [1,5,11,20,34],.hall [1,8,11,20,34],.hall [2,8,11,20,34],.hall [5,8,11,20,34],.hall [1,3,4,27,29],.hall [1,3,4,29,32],.hall [1,3,5,27,38],.hall [1,3,5,29,38],.hall [1,3,29,32,38],.hall [1,4,5,27,32],.hall [1,4,5,27,38],.hall [1,4,5,32,38],.hall [1,5,29,32,38],.hall [3,4,5,29,38],.hall [3,4,5,32,38],.hall [3,5,27,32,38],.hall [4,5,27,29,32],.hall [1,3,9,10,38],.hall [1,4,9,10,38],.hall [1,3,5,11,32],.hall [1,3,9,11,32],.hall [1,5,9,11,32],.hall [3,5,9,11,32],.hall [1,4,10,11,29],.hall [1,5,10,11,29],.hall [4,5,10,11,29],.hall [2,3,5,27,28],.hall [2,3,5,27,37],.hall [2,3,27,31,37],.hall [2,4,5,27,37],.hall [2,4,5,31,37],.hall [2,4,28,31,37],.hall [3,4,27,31,37],.hall [3,5,27,31,37],.hall [2,3,4,10,26],.hall [2,4,8,10,37],.hall [2,8,9,10,37],.hall [3,8,9,10,37],.hall [4,8,9,10,26],.hall [4,8,9,10,37],.hall [8,9,10,26,37],.hall [2,3,5,11,26],.hall [2,5,8,11,31],.hall [2,8,9,11,31],.hall [3,8,9,11,31],.hall [5,8,9,11,26],.hall [5,8,9,11,31],.hall [8,9,11,26,31],.hall [2,4,8,10,28],.hall [2,5,8,11,28],.hall [2,8,10,11,28],.hall [4,8,10,11,28],.hall [5,8,10,11,28],.hall [3,4,9,10,27],.hall [3,5,9,11,27],.hall [3,9,10,11,27],.hall [4,9,10,11,27],.hall [5,9,10,11,27],.sym 1 20 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,2,2,2,2,0],.sym 6 15 [2,2,2,0,0,2,2,0,0,2,0,0,0,0,2],.sym 2 18 [2,2,0,0,2,2,0,0,2,0,0,2,2,0,0,2,0,1],.hall [0,2,7,26,33,35],.hall [0,3,6,9,10,38],.hall [0,3,6,9,26,43],.hall [0,3,6,30,33,38],.hall [0,6,7,26,33,35,43],.hall [1,2,5,33,35,43],.hall [1,5,8,9,11,43]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk5 : checkAxList db 1000 axChunk5 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk6 : List AxTag := [.hall [1,5,8,11,29,35,43],.hall [1,5,9,11,29,33,43],.hall [1,5,11,29,33,35,43],.hall [1,5,29,38,40,43],.hall [1,6,7,8,9,43],.hall [1,6,7,8,11,35],.hall [1,6,7,9,11,33],.hall [1,6,8,29,35,40,43],.hall [3,4,10,26,38,40],.hall [3,6,9,26,33,38,43],.hall [5,9,10,11,29,38],.hall [6,7,8,9,10,11,26],.hall [6,7,10,11,29,30],.hall [7,8,9,11,26,35],.sym 2 18 [2,2,0,0,2,2,0,0,2,0,0,2,2,0,0,2,0,0],.hall [1,4,7,10,20,41],.hall [1,7,9,10,11,20,32],.hall [8,9,10,20,37,43],.hall [0,3,6,8,9,43],.hall [1,4,9,10,20,37],.hall [1,5,10,11,27,32],.hall [1,6,7,9,20,43],.hall [1,9,10,11,27,32],.hall [4,7,10,27,30,37,41],.hall [6,7,8,9,20,43],.hall [7,9,10,11,27,30],.hall [8,9,10,11,20,32,37],.sym 1 19 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,2,2,2,2],.hall [0,5,6,7,20,35],.hall [1,6,7,10,20,41],.hall [3,4,6,27,30,38],.hall [7,8,9,10,11,20,32],.hall [1,3,5,27,28,43],.hall [1,4,8,10,28,29],.hall [1,5,11,27,28,36,43],.hall [1,6,10,11,28,29,43],.hall [1,8,10,11,28,29],.hall [2,8,11,26,28,41,43],.hall [2,8,26,28,36,41,43],.hall [4,6,10,28,29,41,43],.hall [5,11,27,28,29,36,43],.hall [8,9,10,11,26,27],.hall [0,3,4,27,29,45],.hall [0,3,9,26,43,45],.hall [0,3,26,27,36,41,45],.hall [0,26,27,36,41,43,45],.hall [2,5,11,26,27,28],.sym 3 16 [2,0,0,0,2,0,0,0,2,0,0,0,0,0,0,2],.sym 1 21 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,2,2,2,2,0,0],.sym 6 21 [2,2,2,0,0,2,2,0,0,2,0,0,0,0,2,1,1,2,2,2,0],.sym 7 21 [2,0,0,0,0,0,0,0,0,2,0,0,0,0,2,1,1,2,2,0,0],.hall [0,2,4,8,26,28,43],.hall [2,4,8,26,40,43],.hall [2,4,27,28,40,43],.hall [2,6,8,26,28,40,43],.hall [7,8,9,10,11,26,40],.hall [1,8,10,11,28,40],.hall [2,8,11,26,28,40,43],.hall [8,9,10,11,26,28],.hall [6,7,8,9,10,11,30],.hall [7,8,10,11,28,30],.hall [0,5,11,27,28,30,36],.hall [1,5,11,27,28,30,36],.hall [2,6,7,8,10,40],.hall [2,8,10,26,40,43],.hall [3,5,11,26,27,28],.hall [7,8,9,10,11,26,30],.hall [8,9,10,26,40,43],.sym 2 17 [2,2,0,0,2,2,0,0,2,0,0,2,2,0,0,2,0],.hall [1,4,10,11,20,34],.hall [2,5,6,33,34,43],.hall [4,10,27,30,34,37,42],.hall [5,8,9,11,34,43],.hall [1,2,8,16,34,37,43],.hall [5,6,7,8,11,34],.hall [7,8,9,10,16,37],.hall [7,8,10,11,16,30],.hall [9,27,32,34,37,42,43],.hall [1,7,8,9,10,11,27],.hall [2,6,8,11,16,34],.hall [2,8,9,16,34,37,43],.hall [2,8,16,34,37,42,43],.hall [5,6,7,9,11,32],.hall [0,5,7,8,33,36,41],.hall [0,6,7,9,33,36],.hall [2,3,6,9,20,33,37],.hall [2,6,8,20,40,41],.hall [2,8,9,27,32,33,37],.hall [3,6,9,10,20,32,37],.hall [4,5,27,32,37,40],.hall [5,7,8,11,20,36],.hall [5,8,11,27,32,33,36],.hall [6,7,8,10,20,41],.hall [0,2,4,8,26,35,40],.hall [0,2,8,26,35,40,43],.hall [0,3,6,33,35,43],.hall [0,3,7,26,33,35],.hall [0,6,7,10,30,35,40],.hall [0,6,29,30,35,40],.hall [1,6,7,9,10,38],.hall [1,6,7,9,33,38,43],.hall [1,6,10,29,38,40,43],.hall [1,8,10,11,29,40],.hall [3,7,9,26,30,33,38],.hall [3,7,9,26,33,38,43],.hall [5,6,29,30,33,38],.hall [7,8,10,11,26,35,40],.hall [7,9,10,11,26,33,38],.hall [7,9,10,11,30,33],.hall [1,9,10,11,29,38],.hall [1,9,10,26,38,40],.hall [2,6,8,26,28,35,40],.hall [5,7,11,26,33,35],.hall [6,8,10,26,28,38,40],.hall [7,8,9,11,26,33],.hall [8,9,10,26,38,40],.hall [0,2,6,28,35,42],.hall [0,3,4,29,33,38],.hall [0,3,6,29,33,38],.hall [0,7,11,26,33,35],.hall [1,6,29,33,38,42],.hall [2,8,26,28,35,42,43],.hall [1,5,10,11,30,36],.hall [3,4,7,9,26,33,38],.hall [3,5,9,26,33,38,43],.hall [5,11,28,30,33,36,38],.hall [6,7,9,11,33,36],.hall [6,7,10,11,30,36],.hall [6,7,11,30,33,36,38],.sym 2 18 [2,2,0,0,2,2,0,0,2,0,0,2,2,0,0,2,1,0],.hall [2,3,9,20,37,38],.hall [3,6,9,11,31,33,38],.hall [3,9,10,20,37,38],.hall [6,7,8,10,20,42],.hall [8,9,10,20,37,38],.hall [0,6,7,8,10,40],.hall [1,3,5,9,26,33,38],.hall [1,6,29,34,35,40],.hall [7,8,9,10,26,39],.sym 7 20 [2,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,2,2,0],.sym 1 20 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,2,2,2,2,1],.hall [0,2,3,6,16,34,37],.hall [0,2,3,6,33,34],.hall [0,2,4,5,33,37],.hall [0,3,6,33,34,37,38],.hall [1,7,8,9,10,11,16],.hall [1,8,10,11,29,34],.hall [2,3,31,34,37,38],.hall [3,9,11,16,31,33],.hall [3,9,29,31,33,37,38],.hall [4,10,29,33,37,38,42],.hall [6,29,33,34,37,38,42],.hall [7,8,9,11,16,31],.hall [8,9,10,11,31,37],.hall [1,2,8,31,36,38,40],.hall [1,7,10,11,29,36],.hall [1,11,29,31,36,38,40],.hall [2,8,11,16,31,36,40],.hall [3,4,6,29,33,38],.hall [5,10,11,29,31,36,38],.hall [7,8,9,11,16,33],.sym 1 22 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,2,2,2,2,1,0,1],.hall [0,2,4,5,36,40],.hall [1,3,9,10,20,37],.hall [1,3,9,11,20,31],.hall [3,6,29,33,36,39],.hall [3,9,29,31,33,37,39],.hall [5,7,10,11,29,36],.hall [1,3,6,9,10,39],.hall [1,3,6,29,33,39],.hall [1,6,7,9,10,39],.hall [1,10,11,20,29,40],.hall [8,9,10,20,37,40],.hall [0,6,29,33,36,39],.hall [4,6,7,10,29,39,40],.hall [0,2,6,33,35,43],.hall [1,2,6,33,35,43],.hall [1,5,7,11,20,35],.hall [1,6,7,10,20,40],.hall [1,6,7,10,30,38,40],.hall [1,6,10,20,30,38,40],.hall [1,7,10,11,20,30,38],.hall [1,10,20,38,40,43],.sym 2 28 [2,2,0,0,2,2,0,0,2,0,0,2,2,0,0,2,0,0,1,0,0,1,2,2,2,2,2,2],.hall [1,5,9,11,20,43],.hall [1,7,9,10,11,20,33],.hall [1,9,20,38,40,43],.hall [1,4,6,29,33,39],.hall [1,6,29,32,33,39],.hall [5,11,29,32,33,34,37],.hall [7,8,9,10,16,39],.hall [2,5,6,8,16,34],.hall [5,11,27,32,33,34,37],.hall [5,27,32,34,37,40],.hall [8,9,10,11,27,37],.hall [1,4,5,10,30,38,40],.hall [1,7,9,10,11,20,38],.hall [1,7,9,10,11,30,38],.hall [2,3,8,20,37,40],.hall [3,8,9,11,20,32]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk6 : checkAxList db 1200 axChunk6 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk7 : List AxTag := [.hall [7,8,10,11,30,35],.hall [1,6,7,8,10,30,38],.hall [1,6,7,8,10,41],.hall [2,8,26,28,38,41,43],.hall [4,8,10,28,30,32,38],.hall [8,9,10,26,38,43],.hall [0,6,7,9,32,36],.hall [0,6,30,32,36,38],.hall [7,8,9,10,26,41],.hall [0,6,29,30,39,45],.hall [1,3,5,9,10,29],.hall [1,3,9,29,39,43,45],.hall [2,6,7,8,11,34],.hall [2,6,8,11,26,30,34],.hall [2,8,11,26,28,30,34],.hall [1,7,9,10,11,20,30],.hall [1,9,10,20,37,38],.hall [1,9,11,20,32,34],.hall [7,8,11,20,34,35],.hall [7,9,10,11,30,39],.hall [3,9,27,33,34,37,38],.hall [4,7,8,10,20,42],.hall [8,27,33,34,35,37,42],.hall [1,7,8,9,10,11,26],.hall [4,10,26,28,32,38,39],.hall [5,11,26,28,32,34,35],.hall [7,8,9,10,39,41],.hall [7,9,10,11,27,39],.hall [0,5,6,11,29,35,45],.hall [1,5,6,8,11,35],.hall [1,5,6,9,11,45],.hall [5,6,8,11,28,29,35],.sym 1 23 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,2,2,2,2,0,1,0,0],.hall [1,6,32,36,38,42],.hall [5,7,9,11,32,36],.hall [6,7,8,10,16,42],.sym 2 17 [2,2,0,0,2,2,0,0,2,0,0,2,2,0,0,2,1],.hall [0,6,7,20,36,41,44],.hall [0,7,8,11,20,36],.hall [7,8,10,11,20,36,41],.hall [1,3,5,9,31,36,38],.hall [1,11,20,29,31,36,38],.hall [4,8,10,11,20,29],.hall [5,7,11,20,35,36],.hall [5,10,11,29,36,38,39],.hall [5,11,20,29,31,35,36],.hall [7,8,9,10,37,39],.hall [7,8,11,20,35,36],.hall [0,3,6,27,36,39],.hall [0,4,6,27,36,39],.hall [0,6,7,20,35,36],.hall [1,7,9,10,11,20,36],.hall [1,10,11,20,32,36,40],.hall [3,9,11,27,32,36,39],.sym 6 27 [2,2,2,0,0,2,2,0,0,2,0,0,0,0,2,1,1,2,2,2,0,0,0,0,2,2,0],.sym 7 22 [2,0,0,0,0,0,0,0,0,2,0,0,0,0,2,1,1,2,2,0,0,0],.sym 1 21 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,2,2,2,2,0,1],.hall [6,7,8,11,20,35],.hall [6,7,11,20,35,36],.hall [7,8,9,10,11,20,31],.sym 1 21 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,2,2,2,2,1,0],.hall [1,9,10,11,27,38],.hall [4,27,34,37,38,40],.hall [5,8,11,16,34,36],.hall [3,4,27,30,37,41],.hall [4,9,10,27,30,32,37],.hall [7,8,10,11,30,41],.hall [1,4,6,9,20,41,43],.hall [1,4,6,20,36,41,43],.hall [1,2,6,10,20,34,37],.hall [1,9,20,32,34,37,45],.hall [2,8,10,20,34,37,41],.hall [2,5,29,31,37,43],.hall [3,9,29,31,37,39,43],.hall [5,8,11,29,31,36,39],.hall [5,8,11,29,31,36,43],.hall [8,9,20,29,31,37,43],.hall [3,6,7,9,11,20,31],.hall [3,9,11,27,31,37],.hall [3,7,9,11,26,30,45],.hall [0,4,6,33,36,39],.hall [3,4,6,10,29,39,40],.hall [3,6,9,29,33,39,43],.hall [1,4,6,10,20,41],.hall [2,5,8,9,20,32],.hall [4,6,7,10,11,29],.hall [4,6,7,10,20,41],.hall [5,6,27,29,32,33],.hall [7,8,9,10,11,20,29],.hall [1,6,7,8,10,40],.hall [1,6,7,10,11,29],.hall [1,7,9,10,29,39,40],.hall [1,8,9,10,37,40],.hall [1,29,32,34,37,40],.hall [6,7,8,10,16,40],.hall [0,4,6,7,20,41],.hall [3,5,9,10,33,39],.hall [7,9,10,11,33,39],.hall [0,3,5,31,34,36],.hall [1,3,31,34,37,38],.hall [1,8,9,10,37,38],.hall [1,8,9,11,31,34],.hall [1,11,29,31,34,36,38],.hall [1,29,31,34,37,38],.hall [2,4,10,16,37,39],.hall [2,8,11,16,31,34,37],.hall [2,29,31,34,37,38],.hall [5,9,11,16,31,36,39],.hall [8,9,11,16,31,34,37],.hall [1,2,6,8,10,34,37],.hall [1,5,11,31,34,36,38],.hall [3,5,9,27,31,36,38],.hall [4,10,27,34,37,38,42],.hall [1,2,8,16,34,37,40],.hall [1,2,27,32,34,37],.hall [1,6,11,16,34,36],.hall [1,6,11,27,32,34,36],.hall [1,8,10,27,34,37,40],.hall [1,27,32,34,37,40],.hall [5,9,11,27,32,36,39],.hall [6,7,10,16,36,39,40],.hall [1,5,11,27,34,36,40],.hall [2,3,5,34,37,40],.hall [2,3,6,20,34,37,40],.hall [8,10,11,20,34,40],.hall [1,6,9,10,11,20,27],.hall [6,7,9,10,11,20,27],.hall [1,9,29,31,36,38,43],.hall [3,4,29,31,37,38],.hall [3,29,31,37,38,43],.hall [2,8,20,29,37,41,46],.hall [1,4,6,32,36,39],.hall [1,4,6,34,36,41],.hall [1,6,7,20,34,36],.hall [4,5,27,32,36,39],.hall [4,7,10,37,39,41],.sym 1 22 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,2,2,2,2,0,0,1]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk7 : checkAxList db 1400 axChunk7 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem all_base_sat (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hT3 : ∀ t ∈ T, t.card = 3)
    (hdeg : ∀ a : Fin 7, (Pset.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5)
    (htri : G.CliqueFree 3)
    (hapart : ∀ i j, G.Adj i j → Disjoint (L i) (L j))
    (hhall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (hmin : ∀ g : Fin 24, codeT T ≤ codeT (mapT g T)) :
    ∀ j < 1537, ClauseSat (evalVar T G L hcover) (oget [] db j) := by
  intro j hj
  by_cases h0 : j < 200
  · exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk0 0 axOk0 j (by omega) h0
  by_cases h1 : j < 400
  · exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk1 200 axOk1 j (by omega) h1
  by_cases h2 : j < 600
  · exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk2 400 axOk2 j (by omega) h2
  by_cases h3 : j < 800
  · exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk3 600 axOk3 j (by omega) h3
  by_cases h4 : j < 1000
  · exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk4 800 axOk4 j (by omega) h4
  by_cases h5 : j < 1200
  · exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk5 1000 axOk5 j (by omega) h5
  by_cases h6 : j < 1400
  · exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk6 1200 axOk6 j (by omega) h6
  exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk7 1400 axOk7 j (by omega) hj

set_option maxRecDepth 4000 in
def learnChunk0 : List (List Nat) := [[755,756,757,292,293,294,678],[1172,1190,1456,551],[873,852,1179,1172,1537,1190,1339,1538,758,760,398],[404,405,406,398,620,510,511,280],[876,883,142,132,165,903,1125,169,143,1072,1073,200],[864,3,143,1073,141,1042,877,4,38,1131,69,887,89,74,904,891,165],[864,3,176,1044,900,175,69,882,1153,39],[864,3,897,168,896,1125,1542,888,67,68,1543,891,74,77,1122],[897,896,880,168,1541,1544,135,123,1064,134,167,877,882,1008,38,39,42,1177],[887,1125,1122,68],[864,1545,30,3,2,897,896,1544,887,890,67,77,1546,31,1041,7,33,1153,904,39,40,1062],[864,1545,896,3,30,1547,135,1064,134,1042,877,136,4,38,904,1131,40,7,1070],[864,876,142,65,67,1153,7,69,885,1040,141],[864,896,1545,2,1548,876,142,1549,887,135,132,1064,134,1042,877,136,4,31,904,1122,98,6,1062,1070,5,7,1153],[864,1,2,21,890],[135,134,1064],[864,897,896,1550,23,1,877,1041,7,25,1152,5,67,1062,24,1063,1552,887,88,1064,902,167],[873,864,1539,852,1179,1172,1018,896,1190,1339,1538,1540,774,773,401,402,620,1553,15,0,1062,6,16,1120,4,1041,17,1042,1552,887,899,87],[768,769,276],[1555,255,260,771],[1179,1556,1172,1018,616,768,769,279],[256,257,678],[873,852,1179,1172,1539,1554,1556,1557,1558,771,980,261,678],[873,1559,852,1179,1172,1018,1190,1339,1538,381,384,386,387,388,511,799,788,620,280],[864,897,877,23,4,123,167,882,1008,5,8,1098],[864,1213,897,896,135,1552,1064,1042,877,136,23,1561,880,902,2,890,78,1150,1155,114,67,922,133,951,982,120,113,1419],[142,124,903],[864,886,1563,888,876,3],[897,896,142,141,903,1044,176],[864,897,896,23,1,877,1041,25,1564,67,1096,8,1012,1565,876,22,39,903],[864,7,141,1073,1044,143,899,168,201,880,2,33,1155,892,98],[864,7,944,975,59,51,1309],[864,896,67,3,7,897,880,168,899,68,1156,40,884,1062,167,39,1063,177,903,169,1155,74,1096,91,1170,1568,166,208,970],[864,1566,1562,897,877,1041,1567,876,3,888,66,1569,2,30,892],[1044,1042,900,141],[1072,1071,200],[169,903,165],[864,4,3,38,1044,1131,7,1070,40,1571,69,888,142,1572,89,892,1573,30,880],[169,167,1072],[31,168,880],[880,883,1573],[142,169,1573,1563,903,892,75,65,886],[65,69,1156],[141,896,142,1563,903,1008,175],[864,6,4,919,977,56,47,1346],[864,897,896,1562,1566,1570,4,1574,876,142,1576,899,143,1073,1572,141,1042,1577,2,33,1070,6,1578,890,1579,1093,8,1580,79,1156,95,100,1177,1581,140,225,930],[864,0,888,7,17,1129,900,96],[15,882,13,135,880,1064,167],[864,896,15,1062,16,6,897,1584,899,168,1576,880,1041,2,33,7,1155],[864,1582,0,1585,1,12,886],[1179,1172,1018,276,281,796,614,617,1586],[1179,1172,1018,1587,795,797,924,286,287,512,513,614,407],[873,1560,1559,852,1179,1172,1588,781,782,783,987,303,685,689,391],[864,8,91,1293],[864,877,66,44,3,1041,7,896,1552,1213,114,1338,897,880,168,1125,68,1156,40,884,1062,167,39,1063,1068,1069,169,232,1155,74,94,1590,1423,111,949,182,183,1335],[864,1337,876,3,1110,888,1591,2,30,892],[896,877,1592,142,141,1069],[864,4,876,3,38,888,1131,1571,69],[38,176,881],[65,69,1131],[864,896,142,1069,141,1042,1596,1108,155,1177,1110,1131,7,1319,42,881,124,175,180,1063,1068,177,79,1074,162,144,1210],[165,169,1157],[864,897,896,1593,4,1594,142,1069,1595,1597,3,881,175,75,1063,1068,177,1598,880,890,2],[864,897,1599,23,877,1041,7,25,1565,876,3,22,1067,39,1062,6,40,1156],[1179,1172,896,292,295,296,255,685,689,785,1600,15,1585,1066,17,25,1583,1042,1565],[1489,1204,148,208,909],[1131,1602,182,225,962],[177,183,227,962],[1110,44,896,67,1338,897,880,1057,168,169,1575,1125,1072,1063,882,68,39,1156,1155,1069,177,74,93,232,1096,91,1170,1252,214,1603,111,1604,1370,147,208,909],[864,2,30,892],[897,1606,880,168,1125,68,1605,1068,167,884,1156,40],[864,888,897,1606,880,1607,7,69,1066,1070,900,39,40,176,1069,1067,1572,169],[880,883,165],[864,896,877,1552,897,888,67,66,1608,881,176,900,69,1131,77,1096,8,1012,1609,2,32,892,1064,165,200,902,1073,177],[167,1063,1068,177,1598],[148,183,905],[147,226,914],[864,897,896,877,1552,1610,3,881,1058,176,75,1609,102,2,887,1109,67,66,37,1096,8,100,1012,1177,32,1064,1611,902,177,1073,175,1572,33,1070,6,1613,970,1370,183],[1572,1073],[864,3,881,1609,2,1546,1122,136,98,1615],[864,897,1614,4,1576,1595,900,1616,888,1131,69],[65,100,1093],[864,897,896,1617,142,1069,141,877,4,1576,1595,1177,1618,1131,7,1070,6,1122,2,89,880,1072,1615,1561,143,1125],[864,1,897,23,896,2,21,887,67,69,1096,8,1012,32,902,24,1070,33,1155,1615,98],[864,3,1058,102,1,183,227,1369,977,27],[864,3,1058,102,1338,235,896,897,1619,23,877,1552,1,1314,900,1620,1057,883,216,85,1125,1546,1109,887,68,110,67,69,66,1155,1096,8,100,1012,1177,202,1064,213,200,1073,885,25,1068,126,167,902,177,1621,1370,147,226,1613,977,28,27,1090,1369,239,182,1267,1274,53,209,909],[142,141,1069],[864,888,67,2,21,1606,32,1109,892,902,1058,1064,37,24,235,200,1070,900,1069,7,33,1613,1131,1155,111,110,68,1206,1125,149,216,914,1387,199],[864,1314,1338,1058,235,896,897,1619,23,877,1623,1622,888,900,69,1131,110,1552,66,1,67,1096,8,1012,1624,883,1057,216,1064,1072,202,1177,204,1252,205,221,1272,1201,218,155,1114],[864,888,67,1,177,1604,1370,1090,1613,28],[864,896,897,1619,23,877,1623,1622,888,1552,1314,1338,66,1,67,1096,8,1012,1624,1057,216,1125,68,1110,1058,883,235,900,69,1131,1156,111,110,1625,200,885,1069,25,202,237,1068,1267,126,239,1626,167,902],[896,888,67,1096,897,909,209,199,985,962,1270,71,122,182,205,1413,1252,210],[864,1314,1338,897,896,1619,23,1,877,1552,1623,1622,1110,888,67,66,1096,8,1012,1624,1057,216,1125,68,1627,22,44,39,1067,25,1070,24,40,1156,1615,69,89,900,892,1546,235,111,110,1060,1496,190,160,1628,147,148,1370],[864,1179,1172,1018,897,896,260,264,268,798,513,512,1629,15,0,1066,7,17,1583,1129,14,77,886,12,124,881],[873,1560,1559,852,1179,1172,1018,1589,1601,1630,786,299,300,301,513,685,555],[1179,1172,1018,392,393,619],[695,512,275],[873,1631,852,1172,1248,1560,1559,1179,1018,1633,1632,509,798,263],[864,1073,1615,175,136,1068,875,1598,2,890],[864,3,881,5,97,1065,1069,175]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk0 : checkLearnList db 1537 learnChunk0 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk1 : List (List Nat) := [[864,897,896,3,881,176,75,1636,1096,100,1177,142,900,1635,98,177,1149],[864,888,176,900,69,1131,4,77,1034,1635,6,177,1149],[864,897,896,888,67,1638,881,1606,875,135,64,1150,6,68,1033,1035,134],[864,897,896,1637,1639,142,1623,1069,1035,877,143,4,1595,1615,1131,89,892,132,200,875,1037,31],[897,896,1640,23,1551,877,1034,875,134,24,135,1037,902,168],[873,864,1631,1560,1559,852,1179,1172,1018,896,1248,1634,271,261,619,798,1641,15,0,1066,7,17,1583,1129,1623,4,1035,1034,16],[873,1631,1560,852,1179,1172,1018,1642,612,615,616,795,797,408],[864,896,67,3,1073,1606,1041,7,1156,6,884,200,892,877,134,68,1125,87,1098,8,1012,39,897,1314,216,168,1048,190,1400,78,194,1078,1296,188,175,126,1067,1006,196,72,1255,53,1298,1294,51,61,45,1201],[864,3,1073,1606,1041,7,1156,6,884,200,892,877,134,1314,1213,897,896,67,68,1125,168,216,87,1048,1098,91,1644,1166,902,130,219,1021],[864,6,884,134,1314,897,78,886,126,127,1068,882,1125,169,5,216,1048,1096,190,8,1400,1296,194],[897,176,175,1571,1068,1304,1296,162,128,169,233,1307,886,1166,160,117,83,1198],[134,1314,126,130,1304,1048,214,216,1252],[864,877,1646,1076,154,6,884,86,134,876,3,1213,896,8,91,1012,39,1647,1067,169,902,219,1021,156,1308,117,1648,886,1166,160,1006,83,1198,1376,233,147,1300],[897,1649,1098,1096,77],[864,1041,7,877,876,3,1606,1073,1615,1156,6,884,200,892,1645,1646,1650,5,88,1065,902,167],[1314,897,1304,1296,214,194,1252,1400,216,190,1048],[864,1012,39,896,67,1041,7,877,3,126,188,1255,1306,53,194,1298,1294,1006,51,61,45,72,1201],[864,1041,7,877,66,896,67,1423,3,8,1012,39,1069,200,892,91,1067,134,1606,897,1078,196,1302,189,1139,231,1653,1304,1652,214,168,1252],[154,231,1079,1145,196,189,1302],[864,897,877,1041,7,876,3,1606,1651,40,884,134,177,66,896,67,1423,8,1012,39,1069,1067,200,892,1654,74,63,1655,190,82,1400,985,194,227,1006,1379,1301,1299,72,232,239,147,1111,155,152,1201,1212,61,184,905],[864,1651,177,877,66,896,67,876,3,1606,40,884,134,1041,7,1314,1213,897,1423,8,1012,39,1069,1067,200,892,91,1654,74,63,1655,1656,1048,216,93,1125,1170,1252,219,214,1021,1293,1300,156,53,44,147,1308,1267,1111,160,239,155,1375,1201,61],[864,896,67,877,876,3,1606,1651,40,884,134,1314,897,177,1657,77,110,1078,1096,1604,8,1301,1012,239,39,1069,1067,200,196,892,1653,91,87,1296,1252,194,214,1306,1304,232,231,1203],[864,7,897,896,176,174,1177,1199,228,61,1209,1375,147],[864,877,66,896,67,876,3,1606,1651,40,884,134,1041,7,1213,897,1658,1149,77,63,1423,8,1012,39,1069,200,892,91,74,1166,902,219,1021,71,156,985,1308,227,160,1301,1006,239,83,1659,1067,1655,1299,1397,208,59,941,182,184,1205],[864,897,877,3,1606,40,884,134,68,1125,168,1314,216,1048,190,1400,896,67,177,78,194,1078,1096,8,1012,1296,39,1653,1067,196],[1096,890,91],[864,877,876,3,1606,1651,40,884,134,1314,1213,897,896,67,1660,68,1125,168,216,1048,1661,902,219,1021,71,130,985,1166,1662,77,1098,91,892,982,199],[887,1120,1125,87],[864,876,1663,897,877,3,1606,1651,40,884,134,1664,127,886,77,1093,8,1012,39,1069,887,86,1076,154,190,82,1400,985,194,227,1006,1301,1379,160,239,232,1307,1203,162,900,234,225,1401],[864,877,876,3,1606,1651,40,884,134,1663,1664,887,86,1076,154,1314,1213,897,896,127,886,77,74,1093,8,91,1012,5,1665,1048,216,93,1170,1252,219,214,1021,1300,156,147,1308,160,1006,1376,83],[864,886,1149,126,5,882],[77,190,82,985,1397,227,162,1301,1379,900,239,232,225,1203,1401,234],[864,876,3,1606,1651,40,884,877,134,1663,887,86,1076,154,1041,7,1314,1213,897,896,1664,1666,1667,77,74,1093,902,8,91,88,219,1012,1021,39,156,1648,1069,1308,160,1006,83,1668,1048,216,93,1252,1376,214,147,1300],[864,1076,154,134,897,78,886,126,127,882,1125,5,168,1096,1662,8,1652],[864,1076,154,134,887,1213,897,886,126,882,1304,5,214,1096,91,1252,168,902,1648,219,1021],[864,876,3,1606,1213,897,896,877,1651,40,884,134,1663,1076,887,154,86,1669,1670,1671,77,74,1093,902,8,91,88,219,1012,1021,39,156,1648,1069,1308,1166,117,160,1006,83,1198,1376,233,147,1300],[864,4,896,67,1098,3,897,1595,1044,1606,1571,69,1156,40,884,200,892,91,64,177,8,39,1067,196,1655,1302,1652,47,188,1298,1255,53],[864,876,3,1606,897,1672,1595,1571,69,1156,40,884,1044,200,892,86,4,896,67,1098,8,1319,1314,216,1048,190,1400,194,1006,72,1604,1301,1489,239,182,207,1295,941,61,49,43,1199,1315,1203,237],[864,1672,4,896,67,1098,876,3,897,1595,1044,1606,1571,69,1156,40,884,200,892,91,86,64,1213,1674,1125,1170,219,1021,71,156,985,1308,227,160,1301,1379,1006,239,231,194,1203,1297,44],[864,1078,1672,4,896,67,1098,876,3,897,1595,1044,1606,1571,69,1156,40,884,200,892,91,64,177,8,1675,188,1068,1008,1652,1655],[864,1078,876,3,1606,897,1672,1595,1571,69,1156,40,884,1044,200,892,86,64,4,896,67,1098,8,1319,1314,1676,127,128,1264,1125,1068,239,216,126,188,1048,1193,190,130,72,1400,1021,1604,194,94,1489,1202,182,61,1295],[864,1672,4,896,67,1098,876,3,897,1595,1044,1606,1571,69,1156,40,884,200,892,91,64,177,1078,1677,168,167,1252,1068,214,196,1304,1302,231,189,1139],[864,3,897,1595,1571,69,1156,227,1301,239,1606,40,884,4,896,67,1098,8,1319,39,1673,1177,1199,1085,228,61,214,1197],[864,1098,8,1319,1299,1379,226,188,1177,1199,1085,228,61,214,1197],[864,4,897,154,1655,1079,1067,188,237,1489,1315,182,207,49,941],[864,876,3,897,1672,1595,1044,1606,1571,69,1156,40,884,200,892,1678,74,86,64,177,4,896,67,1098,8,1314,216,1048,190,82,1400,985,194,227,1296,1301,239,1680,231,1145,1203,186,44,1212,149,232,909,1489,207],[864,897,1672,1595,1571,1044,4,876,3,1606,1213,896,67,69,1098,1156,8,40,884,200,892,64,86,91,1678,63,74,1682,1125,1170,219,1021,71,156,985,1308,227,160,1301,1006,1193,239,194,1679,1065,1680,154,231,1079,1203,188,44,1297],[194,83,1297,148,227,921],[864,127,886,876,3,897,1672,1595,1044,1606,40,884,200,892,74,4,1093,91,177,1571,1076,162,1213,896,155,1111,232,44,1298,47,51,1065,1684,1006,160,1308,1307,156,231,1021,1145,1305,94,219,186,227,1207,1170,1212,207,149,909],[864,1683,1672,4,1120,127,886,876,3,897,1595,1044,1606,1093,8,1319,7,1156,40,884,200,892,74,91,177,1571,1076,162,1314,1213,114,88,1170,216,1048,190,82,1400,985,194,227,1006,1301,160,239,1307,231,1145,189,1207,1200,182,61,1295],[864,897,1672,1595,1571,1044,4,876,3,1606,1314,896,1683,1076,1093,1120,162,8,127,1319,886,7,1156,40,884,200,892,86,91,74,1686,1309,155,1685,1106,135,232,44,1170,1684,216,1048,82,985,227,1301,1489,239,182,207,1295,941,61,49,1199,1315,237],[1156,985,227,1301,239,1044,200,892,74,86,897,1668,1680,1080,1304,214],[864,1156,985,227,1301,239,897,1595,1044,200,892,74,86,4,1314,216,1048,1688,231,1203,180,1681,1655,1068],[1680,1304],[864,1687,897,1672,1595,1571,1044,4,876,3,1606,1213,896,67,69,1149,1098,1156,63,8,40,884,200,892,64,86,91,74,1166,1208,902,219,1021,71,156,985,1308,227,160,1301,1193,239,1689,1252,214,1690,231,1203,232,180,1489,1655,182,1067,39,226,237,1194,1315,49],[886,1149,128,88,1068,902,167],[864,897,1672,1595,1571,1044,4,876,3,1606,1213,896,1687,1691,1076,1093,1120,162,8,1319,7,1156,40,884,200,892,86,91,1692,74,902,1208,88,135,219,1309,1021,155,156,1111,1308,180,44,160,1298,1193,47,154,1302,1648,1668,196,1006,1048,1067,83,93,237,1198,1267,239],[864,168,7,3,182,207,1295,1358,61,45,189,1200],[864,78,3,897,1595,1044,1606,6,884,200,892,1070,4,1314,896,67,68,64,1098,1125,8,168,216,1048,190,1400,118,194,1296,175,1694,1207,189,47,1139,1317,43],[864,3,1606,6,884,1571,78,886,128,1068,167,1044,200,892,86,1070,7,216,1048,190,1400,118,194,1694,930,1205,149],[864,3,897,1595,1044,1606,6,884,200,892,4,1314,896,78,1695,1093,1670,886,91,127,1696,1125,1170,135],[1314,1213,897,896,67,68,64,1098,1125,91,168,216,1166,902,1048,219,130,1021],[896,902,135,1213,219,1021,156,1308,1314,1671,886,1193,130,160,1048,1125,216],[864,896,902,135,876,3,1166,160,1193,1006,154,83,1198,1376,233,147,1300],[864,1076,6,884,86,1314,1213,896,902,88,135,219,1021,156,1308,117,1699,1700,128,130,1068,1048,126,216,1193,1125,160],[864,897,876,3,1606,1672,4,1595,1044,1571,1693,6,884,200,892,1697,1698,1093,8,91,1701,167,74,1068,886,128],[864,1702,896,1623,877,4,142,897,1595,1177,1618,1042,1069,1314,67,69,1579,1098,143,177,8,1264,881,1067,1319,239,1606,40,128,1199,884,1008,61,200,167,892,86,64,1125,216,1048,190,1400,194,1295,182,183,1489,188,232,1079,1203,144],[864,1093,1120,8,143,1319,1156,7],[864,1702,896,1623,877,4,142,897,1595,1177,1618,1042,1069,1704,67,1579,1703,1149,1098,143,63,8,1008,1580,175,1575,881,902,1606,40,135,884,1166,200,91,892],[864,1705,896,1702,1623,877,4,142,1069,78,1697,881,124,175,886,1008,67,8,1098],[864,6,896,1623,877,4,142,897,1595,1177,1618,1042,1069,67,1098,8,1580,128,1008,175,881,1606,884,1698,200,892],[864,897,896,1702,142,1623,1069,1042,877,4,1595,1177,1618,1705,6,1070,7,1706,1707,1076,1093,144,8,1305,1580,140,128,886,1008,76,175,1575,930,881,902,182,135,905,887,61,45,88,1199],[864,897,896,1708,23,1,877,1041,1623,25,876,1068,22,126,1067,886,39,67,1012,1096,8],[864,897,1065,1595,126,1012,886,8,77,1093],[864,1179,1172,1018,896,1248,256,257,258,695,619,1709,15,0,1066,17,1042,1571,1710,1,12,886],[1179,1172,1018,612,615,616,397,394,796],[873,1631,852,1172,1559,1560,1712,1248,1179,1643,784,786,1632,987,687],[987,293,688],[873,852,1179,1172,1559,1560,1631,1712,1248,1713,1711,1714,785,1632,686,687,298],[873,663,660,260,265,268,745,428],[864,982,209,1072,1155,200,7,885],[864,896,67,867,1258,877,1012,1552,66,152,50,898,972,1212,1022,184,71,1717,2,85,1609,985,903,226],[864,1552,152,898,1212,85,1717,1233,71,10,1022],[867,166,209,880,33,885,95,972,147,208,1064,200,1117,898,213,136,1412],[864,1233,982,10,71,1022],[864,1183,1115,67,1719,1720,1721,2,85,883],[864,892,1233,1721,10,199,1022,985,71],[864,8,1115,897,867,182,1409,896,1718,1576,47,1183,1722,1723,2,91,883,1577,1170,202],[897,168,1183,896,877,1012,1552,39,898,1573],[864,3,1606,880,1725,38,900,1131,69],[166,208,902],[864,1063,896,67,867,1258,877,1012,1552,66,50,898,972,1022,71,1727,982,2,85,880,1609,985,1575,903,226],[67,867,1720,1727,66,972],[864,1183,1729,1721,2,85,883],[864,896,67,897,867,182,1409,1098,8,1726,1724,183,1728,1576,47,1183,1730,1723,2,91,883,1577,1170,202],[867,1718,1728,183],[864,1732,3,1606,1725,880],[864,1115,896,67,897,1731,4,77,1096,8,1733],[1184,1131,98],[898,1180,201]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk1 : checkLearnList db 1637 learnChunk1 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk2 : List (List Nat) := [[897,896,1552,136,877,1183,1576],[985,982,199],[864,1258,897,1734,6,68,1062,1070,1182,50,7,1737,898,1180,1736,168,1184,1735,880,98,87,1738,1606,71,1022],[864,897,896,1552,141,1073,885,143,7,1180,1131,168,201,880,892,2],[864,65,896,142,1338,897,1740,877,1576,1183,1577,2,892,132,1738,899,71,122,143,1579,1184,1414,176,235,190,1051],[168,166,1183,169,1573,903,988,174],[896,67,1098,1741],[864,65,1606,2,1743,4,877,141,885,7,33,1155],[864,867,1409,1338,897,896,67,1739,142,65,1742,880,2,892,132,1744,6,68,1062,1070,1182,1180,51,32,33,1576,201,902,1615,877,1596,78,183,177,66,111,903,971,1411,184,186,1212],[864,32,1064,200,885,7,33,1155],[864,8,3,867,1258,897,896,877,1012,1552,50,898,1022,85,156,1746,880,168,166,1742,1183,945,982,202,169,222,122,1064,1266,167,190,1479],[864,1183,1093,100,3,897,867,182,1338,1258,896,2,33,1233,885,112,95,972,147,930,1552,898,1746,200,882,1064,126,175,202,208,886,1177,982,82,235,1051],[864,3,867,1409,897,896,1093,1747,1576,47,1183,1748,880,883,1577,166,169,85,202,945,982,1233,1064,222,122,10,167,1022,156,1266,1479,190],[864,897,1749,4,77,877,1747,886,1096,126,5,882],[864,1745,888,3,1750,6,98,1070,1073,1615,33,883,884,200],[864,2,7,33,1155],[864,897,867,182,1258,896,3,885,141,95,877,930,1576,47,147,1233,972,112],[864,897,867,896,142,1742,880,1752,2,182,1409,1338,1753,1606,892,1740,885,132,1746,877,969,882,1576,47,147,175,899,1233,930,143,105,1184,1260,235,190,1051],[864,897,896,4,77,877,886,141,1563,128,1073,1182,143],[864,897,896,867,1745,1751,142,1742,880,2,1755,1754,6,1070,7,33,1735,1615,1183,98,201,892],[864,3,85,1022,71,982,1717,1727,1212,183],[71,156,985,1419,226,174,120,903,1156,184,227,1212],[898,1757,1758,1022,1019,1606],[864,897,1756,23,877,1115,152,896,155,1552,1,868,1409,27,1338,1258,67,66,1096,1411,972,8,111,1012,50,1759,6,68,1070,1736,7,1735],[864,896,897,1756,23,877,1552,1,868,1258,1115,898,152,1760,886,888,126,125,3,85,1063,906,24,183,127,1062,1070,1212,1182,1736,5,50,25,164,1184,1096,1022,98,156,130,1717,1479,122],[864,141,1073,143,896,142,1552,1409,27,1,897,23,1338,67,66,65,1096,971,8,126,1012,51,1411,111,1596,176,201,903,892,25,91,1070,1166,24],[864,897,896,1756,23,1,877,868,1552,1761,142,141,1742,1073,143,1182,1180,1762,886,1563,128],[864,896,15,1062,16,1182,0,897,1584,882,1180,175,1576,903,1012,128,8,886,1093,77],[873,864,1179,1172,1018,896,660,663,1716,614,613,908,287,946,1409,428,1763,15,0,18,1062,1115,16,142,14,1182,17,885,1764,1,12,886],[873,1179,1172,1018,614,260,265,268,418],[873,260,268,420],[864,896,67,0,1338,877,1552,898,199,85,951,1150,111,202,1098,8,100,1012,1177,32,201,1577,1183],[871,897,199,85,1150,202,1577,1573,1177,33,954,176,996,903,184],[67,135,64,1150],[864,871,896,1770,898,67,897,1768,4,1576,1098,1183,100,1769],[202,32,880,1577,168,1183],[864,998,995,7],[864,871,199,896,67,0,1338,897,877,66,1773,200,1064,1072,202,1772,1577,1012,2,8,951,1098,111],[871,199,200,1064,202,1772,1577,1573,882,33,954,175,996,903,184],[896,1770,898,67,897,1771,1774,1576,1183,1775,995,1773,33,1577,202,1064,1150,86],[897,896,1770,898,1776,30,880,168,1183,1573,39,202,882,1064,167],[864,0,897,1777,6,68,1070,1182,7,1737,1736,1180,1735,168,77,87,890],[864,1551,1,1149,24,1070,884,7,25,200,1073,998,177,85,903,1150,202],[864,896,67,0,1765,1179,1172,1018,897,1766,667,669,1767,812,811,617,1778,23,1551,877,1552,66,898,1779,6,68,1070,884,1736,7,200,1184,998,98],[287,267,812],[864,888,3,897,896,898,883,135,1552,1584,1737,2,1064,877,1181,1150,1561,4,176,97,890,1129,903,79],[864,5,1772,1150],[864,888,3,871,1338,897,1782,85,199,951,111,1093,8,100,1783,1012,1576,1183,1769,1775,97,995,1577,33],[864,888,3,897,1784,6,98,1070,1073,1615,33,1775,883],[864,1018,1179,1765,1781,1172,1766,667,669,1767,617,811,812,897,896,1780,888,3,1785,23,1,1551,886,883,12,85,877,890,1552,126,168,1063,899,127],[65,141,66,1773],[864,896,67,0,897,883,2,1150,32,882,1787,877,4,1576,1098,1183,8,33,995,996,1580,209,1575,184,954],[65,141,66,1073,998,143,69,1182],[864,897,0,1789,877,1576,1183,896,1770,899,143,1073,1184,38,1788,1775],[864,0,1789,877,897,1576,1790,68,1182,1180,1737],[864,897,0,1789,877,1791,23],[864,2,5,32,1150],[864,1338,897,2,1793,1012,8,1093,77,111,890,949,951,166],[896,142,897,880,168,1183,169,1577,903,14,176,877,1184,1552,143,899],[864,897,1795,2,1794,6,1062,1070,32,33,1183,168,890,902,78],[864,1792,1796,4,1093,8,897,1576,1183,896,142,1577,33,995,996,1764,1580,209,184,169,954],[864,1792,1796,4,1797,3,38,1184,1131,40,7,1070],[864,1179,1172,1018,897,896,1765,1781,1766,667,669,1767,812,811,617,1786,1792,1798,23,1,886,12,1563,128,877,1182,141,143,1073],[1150,202,897,200,175,1072,1154,169,890,77,79,1423],[77,111,949],[864,2,1793,882,1012,8,1800,1423,885,7],[897,1338,1801,1802,880,168,1183,1577,202,1064,1150,167,74,970],[864,6,68,1070,1736,7,1735],[864,896,0,865,147,67,1338,897,927,877,182,1552,66,898,1801,1804,1803,3,30,880,168,165,1183,891,1573,74,202,1150],[864,943,49,1576,1183,2,1793,33,1150,1062,882,885,202,200,175,1573,1154,992,890,199,79,955,1153,55,48,36,102,1404,1051,190],[864,1576,1183,4,936,1370,182,1806,880,1577,202,1064,1150,167,74,970],[864,2,1793,1150,882,202,76,1573,890],[1576,1183,1807,1808,1577,202,1064,1150,86],[864,4,3,38,900,1131,69],[864,897,1576,896,0,865,147,67,1770,898,899,1809,148],[864,0,1805,4,1810,1811,68,1804,1182,1737],[864,1338,897,896,0,67,1812,23,1,927,877,182,1552,1801,1804,1149,24,1070,7,25,1152],[864,897,3,85,1783,882,1803,1150,95,76,202,1073,1149,890,177,1575,1154],[168,1573,1183],[35,36,1424],[864,3,897,85,1783,1062,1012,1814,97,1815,890,954,75,199,955,55,1816,880],[1552,1584,877],[864,3,897,896,1818,898,1817,6,98,1062,1073,1772,200,1064],[864,3,1,1551,883,85,890,1815,97,202,1064,1150,200,98,1073],[897,1820,927,1819,182],[864,3,898,883,1552,33,933,885,95],[864,897,1820,3,85,1783,882,1062,1576,1183,4,1338,1809,97,1815,1577,890,33,75,76,885,936,200,182,992,943,199,49,955,55,48,36,1424,1404,204,190,1177,1051,235],[1183,1182,1180,136],[864,897,896,1813,888,866,3,147,1820,1821,4,1576,1183,1822,1824,148,1823,6,98,1062,1073,1772,200,1064],[864,142,0,67,65,877,1153,141,69,1073,1182,143],[182,168,207,954],[897,896,927,1827,1824,143,1073,141,877,15,16,1062],[873,864,1715,852,1179,1172,1018,897,896,1799,1190,552,667,668,518,514,1825,142,1828,4,23,1576,1183,1824,143,1073,1184,141,176,38,1154,1577,169,2,33,890,1070,79,6,1793,882,76,933,67,65,1153],[864,0],[864,1],[864,2],[864,3],[864,4],[864,5],[864,6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk2 : checkLearnList db 1737 learnChunk2 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk3 : List (List Nat) := [[864,7],[864,8],[864,9],[864,10],[864,11],[873,309],[873,310],[873,311],[873,312],[873,313],[873,314],[873,315],[873,316],[873,317],[873,318],[873,319],[873,320],[873,321],[873,322],[873,323],[873,324],[873,325],[873,326],[873,327],[873,328],[873,329],[873,330],[873,331],[873,332],[873,333],[873,334],[873,409],[873,410],[873,411],[873,412],[873,413],[873,414],[873,415],[873,416],[873,417],[873,418],[873,419],[873,420],[873,421],[873,422],[873,423],[873,424],[873,425],[873,426],[873,427],[873,428],[873,429],[873,430],[873,431],[873,432],[873,433],[873,434],[873,435],[873,436],[873,437],[873,438],[873,439],[873,440],[873,441],[873,442],[873,443],[873,444],[873,445],[873,446],[873,447],[873,448],[873,449],[873,450],[873,451],[873,852],[881,165,880,1832,1752,1746,1066],[897,1098,1096,77],[176,165,1184,880,177,32,902],[1179,1172,1018,614,815,946,499,501,700],[896,67,1830,1818,898,897,1913,1838,1012,1914,1915,881,30,1725,880],[881,1912,1914,1836,1062],[896,1818,898,1179,1172,1018,897,1830,67,877,66,1916,613,618,867,972,961,147,805,817,1536,1116,1917,30,44,880,909,166],[1172,499,1536],[896,1818,1179,1172,897,1915,1919,803,817,1917,299,300,1373,30,700,880,887,1113,1815,74,18,39,886,877,1065,126],[1179,1172,1018,897,896,1818,898,1918,1920,613,618,961,805,817,1917,888,1833],[1831,1830,12,886],[1832,1746],[897,176,174,1177,1482,226],[199,1338,1482,947,226,111,1177,1546,201],[184,25,996],[896,67,1913,66,199,1552,1922,1373,27,1831,1338,897,85,100,1924,1925,182,1926,1068,903,126,202,226,1173,1064,902,69,183,999,1370,149,111,909,1204,29,214,1077],[66,896,67,871,199,1373,27,1831,1927,1773,200,1064,884,202,24,1063,175,1067,1410,1926,227,1481,1374,188],[168,1815,1183,202,169,1064,1068,167],[1923,1928],[897,896,1922,877,1552,898,1929,1113,152,155,67,66,1913,1838,1012,1930,1836,68,1736,1184,98,1773,200,1064,884,32],[126,1063,1068,127,128,1182],[1921,1831,1179,1172,896,1915,1919,803,817,299,300,1373,700,27,1922,877,1552,898,1113,155,1932,886,67,1931,1913,1833,22,30,1838,1012,39,1069,200,884,1836,24,40,1410],[15,1583,1066],[202,226,1064,902,959,200,183,206,885,945,1837,1155,1490,209],[1923,972,1935,1069,200,232,1064,208,945,909,992,206,53,959,1491,227,111,1184,1546,201]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk3 : checkLearnList db 1837 learnChunk3 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk4 : List (List Nat) := [[85,202,226,1064,902,959,200,183,206,885,945,1837,1490,209,1183,201,87,1131],[972,1923,1936,85,1937,1069,200,232,1064,208,945,1374,206,959,227,1156,1184,89,201,1183],[898,68,1182,1125,1736,69,216,1735,111,87,110,948,1387,206,199,959],[1552,898,1115,152,1934,155,1116,1831,868,67,66,971,972,147,1939,1938,1066,1062,25,24,902,202,1069,903,175],[887,888,85],[1338,1179,1172,1018,897,896,1921,1831,1933,613,618,1314,961,868,805,817,1536,1116,1934,877,1552,898,1929,1941,67,66,1940,972,30,44,147,909,1727,208,24,1064,1062,200,39,1069],[1764,1922],[896,1942,142,1915,1623,1069,877,1943],[1179,1172,1018,896,1942,1944,613,1623,877,15,1066,1062,17,16,1182],[897,1945,23,1576,1183,1834,1179,1172,1915,1919,1595,817,900,299,300,136,700,898,1546,1929,1832,880],[897,1945,23,1576,1183,1179,1172,1018,1946,613,618,1595,961,900,805,817,136,1536,898,1917,1941,1810],[1179,1172,1018,897,1945,23,1576,1824,1947,143,1184,1595,613,1915],[1179,1018,557,555,802,815,665,666,503,1852],[1179,897,896,1818,898,1929,880,1832,30,890,881,1917,77,75,176,803,888,1131,900,69],[877,66,664,1115,518,152,927,865,182,1827,954,1183,1824,209,89,68,148,1490],[1831,890,85,871,1773,199,200,954,1064,1926,174,202,1067],[1551,1831,1934,877,1552,898,875,1929,890,85,888,66,1951,805,1952,872,22,199,954,1926,1067,39,202,1062,902,24],[1953,803,817,664,665,301,518],[1179,1172,1018,897,896,1950,1954],[802,617,815,664,665,395,518],[15,1066,1062,17,16,1182],[896,1957,1955,877,1623],[1829,1715,1911,1179,1172,1018,897,1948,1949,1956,1958,23,1576,1595,1183,1824,1184,143,900,136,898,1929,880,30,33,881,1066,1914],[665,666,1846,1852,924],[896,67,66,1423,1837,69,885,1181,200,201,1037],[871,199,1408,992,1402,200,115,995,1423,1837],[1338,1832,30,871,199,951,111,897,890,954,75,76,182,1962,183,227,902,1184,202,201,903,1183,184,33,996],[1034,1836,896,1818,898,1338,897,1832,30,1793,871,1012,882,199,1838,951,111,1961,888,1963,168,167,1037],[880,875,168,16,1824],[896,1818,553,552,1179,1172,1018,897,1960,808,924,398,518,1034,1965,1964,877,1035,16],[806,664,665,514],[85,1815,890],[1018,1172,1179,552,1967,553,1960,808,398,924,518,1034,1836,897,896,1966,1831,24,1063,1149,67,888,97,1968,898,135,1064,902,167],[1408,897,871,995,1837,33,1423,904,1183,115,227,1827,1402],[1836,897,77,76,1970,1833,40,998,1184,79,176,1154],[168,167,1037],[1034,877,1035,16],[1034,1836,897,896,1818,1965,1832,1793,1012,882,1838,1972,890,76,1971,30,1963,1773],[1018,1172,1179,552,1967,553,1960,808,398,924,518,896,1034,1969,142,1973,141,1974,1552,1551,875,14,16,995,1182,17],[33,30,885],[897,896,898,200,1976,1965,875,1062,15],[1832,896,135,1408,897,1793,1770,1150,882,888,115,1972,95,1402,902,954,183],[136,1181,871,225,897,176,896,1584,1408,1258,1832,33,885,996,209,1978,1836,68,1062,1129,50,1023,238,903,169,79,890],[897,23,1576,1037,1824,1183,1834,1408,1258,896,1977,1584,136,1181,176,38,1979,880,167,169,882,1154,50,238,1023],[1715,1911,1179,1172,1018,897,896,1829,1959,1190,1538,552,553,1967,1960,808,924,398,518,1975,23,1576,1183,1824,1980,142,143,1184,176,903,169,880,33,996,209,184,954],[1179,1172,1018,255,281,614],[1172,292,295,296,297,700,504,494,1889],[1179,1172,1018,1982,1983,614,613,308,946,305,504,496,1887],[281,282,276,1765,667,669,1879],[292,296,297,555,556,1881,664,748,1890],[897,896,1585,1818,876,898,1833,1606,880,1815,39,202,882,1064,167],[1041,1837,1987,1922,25,876,1833,22,903,39,1062,1836,40,1156],[897,1988,23,1576,1585,1183,876,1833,38,1606,1184,1044,1571,40,136,884,898,200],[1832,1752,33,1836,1183,1062,168,32,890,902,78],[897,1585,877,1565,880,168,169,1183],[1989,897,1041,1990,1991,1922,25,877,1565],[1179,897,896,496,816,801,1989,142,1992,23,1576,1183,1824,143,1184,176,903,169,880,33,996,209,184,954],[1041,1837,896,1987,1583,25,876,877,1833,22,1552,888,1131,903,1736,39,68,1062,1156,40],[897,1041,1990,1994,1991,25,1565,1042,877,17],[141,1793,1156,1579,969,95,147,930],[1338,1179,1172,1018,897,896,1984,1985,1986,1993,617,946,305,952,816,111,494,495,698,1995,23,1576,1585,867,1183,1824,1594,182,143,142,1184,176,38,903,169,880,1832,33,890,885,79,141,1042,1996,1836,78,1062,902,32],[280,282,667,750,517],[1041,1837,896,1583,876,1833,42,888,1012,67,39,1153],[1041,897,1990,1991],[1835,1793,1153,98],[1832,1549,1103,919,37],[897,1832,1041,33,1183,168,890,77,896,1818,1425,1999,142,1837,1258,877,141,1044,201,904,2001,1062,1012,882,1836,1838,76,1423,994,112,227,2002,40],[1041,1837,897,1832,33,1183,168,890,77,2003,1830,17,1129],[168,1183,1824,169,143,1154,1184,176],[897,1425,1999,896,142,2005,495,494,1172,2000,880,698,2004],[1425,1041,1999,2006,25,1565,1042,877,17],[15,16,1062],[666,747,1854],[1832,890,1793,32,78,902],[553,1213,1172,1018,897,896,494,495,497,1425,2007,1834,23,1576,1824,2008,1594,142,143,2005,1184,880,176,38,1832,903,1549,890,79,2009,698,2010,1062,882,1836,76,994,148,922,114,1153,1423,100],[1832,30,887,876,1830],[553,552,1179,897,896,1818,1987,898,807,920,1433,1886,2012,880,168,1815,1824,202,2008,1064,876,167,39,882],[1831,1833,22,891],[1041,1837,2013,1831,25,1152,1835,1062,2014,876,17,16,1182],[897,2015,896,142,2005,1041,1837,553,552,1179,1818,2000,880,807,1832,2010,920,1433,890,1062,1012,882,1886,77,1836,1838,76,887,1423,67],[1041,2015,2016,25,1565,1042,877,17],[896,897,23,1576,1824,2008,876,38,1184,1571,40,1737,1062,898,39,30,1815,880],[1715,1911,1179,1172,1018,897,896,1981,1997,1190,1538,552,1998,2011,2017,1834,23,1576,1183,1824,2008,2018,142,143,2005,1184,880,38,1832,33,2010,1549,890,885,1062,882,141,1836,76,1122,933,517,303,665,807],[612,1248],[2010,1793,168,1836,1183,1070,33],[67,1636,888],[896,2022,1314,897,881,883,176,1184,900,177,902,202,208,1069,1177,200,100,1072,888,209,66,69,1206,1131,110],[896,1934,877,1833,888,66,1838,1012,39,1069,897,2021,869,1258,50,1836,40,1770,994,1184,898,1019,1736,201,199,200,156,148,993,1308,91,160,1270,205,45,1251],[897,1838,1012,2021,896,1934,877,39,1069,2024,990,134,200,898],[896,2022,1934,877,745,1172,897,499,501,699,1913,1838,1012,2021,869,2025,881,883,2023,165],[896,2022,1934,877,897,1832,2021,1066,1012,1065,1837,33,1838,1072,167,134,890,887,77,76,1804,1423],[897,881,883,176,180,1184,177,902,1208,202,204,1177],[134,1770,884,1836],[1833,1314,1258,897,50,39,1069,232,1019,200,71,884,1836,40,1150,1489,1379,1184,77,110,87,231,176,1170,204,91,1336],[1833,1314,897,1836,40,1150,1423,1310,1073,1184,77,110,87,237,175,1170,1336,210,234,1313],[2027,1116,897,867,182,896,2022,1934,877,1258,2028,1833,44,888,66,972,147,242,2029,898,909,1727,208,199,183,2030,1066,1012,1065,1837,1838,42,2031,884,200,1069,997,237,209,1310,1183,1804,78,87,890],[881,883,165],[1179,1172,1018,896,1934,745,877,2022,2026,619,271,274,867,699,1116,2027,2032,166,2033,1833,44,888,66,2029,972,909,147],[1179,1172,1018,615,616,499,501,394,953,699],[1632,1179,1172,1018,701,953,987,619,1855,503]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk4 : checkLearnList db 1937 learnChunk4 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk5 : List (List Nat) := [[1793,1752,1066],[2035,2034,896,1934,877,897,2036,1034,1836,2037,875,135,134,1770,1037,888,168,1833,902,881,176,177,1184],[1018,1172,1179,2020,2035,2034,2038,805,961,619,499,501,697],[1831,1836,24,1149],[85,87,201,1131],[1116,1551,896,85,888,67,2040,1070,884,1837,200,1069,202,237,2041,1824,1170,68,91,1310],[1551,2042,898,883,64,1833,888],[1551,1831,1258,897,896,2043,890,168,1183,169,1068,167,884,2040,67,112,1107],[1831,890,1551,896,85,888,67,2040,1662,1070,990,1837,200,2041,1069,1170,202],[1551,1831,890,2045,898,883,64,1833,888],[1551,1831,1179,1172,1018,897,896,953,619,2046,168,1183,169,1068,126,167,886,990,67,2040],[2035,1179,1172,1018,745,2044,2047,699,271,501,619],[1179,1172,1018,1632,499,805,619,961],[877,897,896,1034,875,24,135,134,902,1037,168],[1018,1172,1179,2020,2035,896,1934,877,2039,1551,2048,2049,2050,697,2036],[1018,1172,1179,2020,2035,897,896,2051,142,1623,877,15,14,1066,17,1182,143,1184,176,881,1067,25],[2021,31,1066,1183,33],[1833,1810,888],[23,1595,1184,881,177,1834,2053,2033,883,902,202,1069,175,200,1068,884,1836,1149,79,75,1131],[31,1183,33,136,1066,898,2010,165],[1172,697,2036],[897,1018,1172,1179,2020,2035,2052,23,1595,1184,896,1934,2022,900,2054,881,177,2055,2049,2056,2057,875,135,136,902,1183,168],[1836,1735,1070,1837],[1834,897,2035,23,1595,1184,143,1182,1596,896,1623,1035,142,1177,1179,1172,1018,745,2059,1120,699,953,619,1618,1131,1837,1066,1070,1835,40,2055],[1018,1172,1179,2020,897,896,2035,2052,23,1595,1184,2058,1623,143,1035,2060,2049,2057],[897,896,1832,2021,1066,1012,1065,33,1838,1072,1913,167,67,890,1093,77],[897,896,881,883,871,176,199,174,1184,900,177,902,135,202,1069,1177,175,200,228,1068,882,884,1209,128,15,147,909,905,53,57,1267],[1615,890,1149,89,195,1322],[897,40,1184,176,1067,1833,872,199,201,1913,225,1615,1836,1258,184,957,941,43,2064,77,79,1122,1322,91,195,1208,1252,196,205,221,1324,1257,228,149,1209,1254,242],[877,2062,2063,1258,896,67,66,2029,1913,898,1838,1012,50,39,1019,71,2065,996,999,1837],[225,897,176,1258,896,941,43,1324,228,1209,147,242,1254],[897,1184,176,1067,1076,1615,2063,1833,872,896,898,887,201,199,91,976,1170,1252,220,205,221,2067,184,996,1328,1326,162,147,1257,909,60],[897,2062,2063,40,1184,176,1615,1836,1833,1314,896,877,2066,1076,1710,154,1835,39,1913,1067,2068,135,136,134,902,1150,1182,127,89,91,886,1170,216,1048,1323,82,76,1322,999,195,184,957],[896,2069,15,16,1066,1182,17],[134,898,200,998,66,86,887],[2062,897,896,2063,1833,2070,1070,884,1837,2071,877,1830,15,17,1012,1182,1838,1913,1093,77,890,886,88,127,902],[1179,1172,1018,897,896,661,813,961,619,2062,2072,168,2033,1183,1824,169,1068,167,884,40,16,1073,1184,877,175,1067,39,1012,1710,1838,67,1913],[619,514,271],[2062,1258,1179,1172,1018,897,896,881,883,176,1184,177,902,135,202,1069,1177,200,175,884,882,1836,1835,15,50,1149,1913,875,1022,75,515,156,263,927,865,813,182,147,1209,228,1305,985,231,122,82,1303],[1833,1836,40,1184,1615,1156,225,89,1305,985,890,43,82,1196],[897,896,134,898,200,1069,39,1012,1065,1838,126,1913,67,886,1093,77],[1833,2062,1314,1179,1172,1018,897,896,662,515,927,182,2076,1070,884,2077,877,1830,15,17,1012,1181,1838,176,225,1093,77,110,962],[813,961,980,263,1874],[2075,2078],[1179,1172,1018,897,2073,2074,2062,2079,2080,168,2033,1183,1833,169,1068,167,884,1836,40,1073,1156,175,1837,1067,1066,39],[1836,875,1830,16,1664],[176,177,1184],[1836,1833,40,1184,1156,201,892,1157,89],[987,961,1018,897,896,396,1857,1034,1973,1836,2037,2082,135,134,1037,2084,168,881,902,2083],[897,896,176,2083,900,902,135,875,15,17,1066],[1973,1034,2077,2084,1037],[1911,1715,2019,2061,1018,1172,1179,2020,897,2081,803,817,961,987,619,2085,701,1034,1836,2037,2087,881,2086,168,1972,1183,1068,169],[1831,890,24,2040,902,88],[1551,1831,890,2089,1070,884,1837,134,2071,898,85],[1551,1831,1179,1172,1018,897,896,661,813,961,619,1922,877,2090,168,1183,169,1068,167,126,884,886,2040,67],[897,182,1551,1831,1314,896,2089,1070,884,25,134,1068,898,126,200,886,1069,67,202,1662,1170,216,207,1358,975,27],[1551,1831,1179,1172,1018,897,896,2091,2074,2079,1922,662,877,515,927,2092,168,1183,169,1068,167,126,884,886,2040,67],[1911,1715,2019,2061,1018,1172,1179,2020,2088,1551,2093,803,817,961,987,619,1922,2050,1857,701,396],[1715,1911,897,896,2094,142,1623,877,15,14,1066,17,1182,143,1184,176,881,1067,25],[1179,1172,1018,615,616,815,811,397,908,953,662,1859],[897,190,82,1259,985,182,228,1209],[205,221,1199],[900,1184,1258,897,896,1836,40,883,881,2083,902,135,202,1069,1177,200,175,204,1072,1068,882,128,1835,15,50,1166,1913,1149,865,1022,1838,100,79,147,148,149,156,1008,2097,2098,1080,154,162,1303,1309,122,51,985,975,199],[883,881,200,2083,1069,902,202],[126,1314,897,886,1662,66,1170,936,997,216,182,207,227,1358,1212,186],[1069,202,902,897,2101,78,76,1150,936,1206,997,182,93,199,227,1358,1212,186],[1833,1258,896,134,898,200,1069,39,1065,126,2102,67,112,886,1105,76,152,997,1212,227],[1314,897,890,1662,86,1170,936,997,216,207,182,227,1358,1212,186],[1833,897,200,1069,202,39,902,1065,2104,78,76,1150,936,1206,997,182,93,199,227,1358,1212,186],[898,892,64,86,933],[900,1184,897,896,2099,1070,884,1837,17,865,147,149,2100,1833,2103,2106,2105,1835,67,1065,933,86,76,890],[168,2033,1183,40,169,884,1068,167],[897,1184,2108,1179,1172,1018,661,662,2074,515,2107],[136,1183,86,64,999,1076,149,162,930,1325,182,207,43,941],[897,896,135,902,2110,890,1150,78],[1833,1069,998,39,86,1065,890,76],[897,1184,2108,1179,1172,1018,896,900,2109,813,2079,961,619,2063,1833,40,1070,884,1837,2071,2112,200,898,136,2110,2111,1183,890,1835,67,1065,1076,76,162,999,1325,149,43,930,182,207,941],[897,883,881,132,204,124,2083,1166],[896,142,1069,200,1179,1172,1018,661,2074,515,1618,865,140,988,892,207,86,936],[1837,890,886,86,67,999,1199,184,61,905],[897,23,1595,1184,1834,1179,1172,1018,896,2053,2108,2113,142,1623,143,1069,1177,1182,1035,1824,2114,14,40,42,1070,884,1580,1837,128,1008,2115,1833,813,2079,872,961,140,619,1264,239,2116,76,999,184,905,61,1199,67,1076,144,162,1325],[2037,2056,98,881,1606],[987,1857,701,396],[1069,2112,39,1837,1066],[896,897,23,1595,1184,900,2118,2086,881,40,884,2120,200,898,135,902,1833,892,64,134,1035,127,886,78,1834,1093,1838,1314,136,1183,216,86,999,149,930,182,207,957,941,1358,195,49,1355,1403,186,20,1008],[897,23,1595,1184,900,2118,896,2086,881,1833,40,884,2120,200,898,892,135,134,64,902,1035,127,886,2121,1837,79,1066,1067,39],[168,1972,1183,1068,169],[1911,1018,1172,1179,2019,2020,1715,897,896,2061,2096,2095,23,1595,1184,2117,803,817,961,619,2119,2123,2122,1623,143,1035],[1179,1172,1018,254,258,259,746,257,619,1879,504],[896,1913,1093,67],[1833,1836,40,1156],[876,881,17,176,1181],[1069,1312,39,42,1012],[1041,1042,877,17],[2130,1041,1837,1833,2127,2129,1606,884,200,134,898],[2130,1041,897,2131,876,2128,17,1551,12,25,1181,1182,176,16,1173,1067,884,134,898,201,204,202,1170],[1179,1172,1018,504,494,619,804,961],[1179,1172,2133,697,293,495,804],[896,2130,2132,1623],[897,896,876,2128,15,1066]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk5 : checkLearnList db 2037 learnChunk5 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk6 : List (List Nat) := [[133,207,930],[1172,504,506,701],[897,2135,23,1595,1571,1044,1184,1834,1179,1172,1018,896,2118,2136,1833,40,884,200,898,892,134,64,136,86,1183,2137,869,2138,619,867,182,930,147,969,972,1835],[1213,1258,897,896,2083,175,902,882,135,219,15,50,1020],[2135,1824,31,897,23,1595,1184,1044,168,2140,881,40,884,1833,200,892,86,1177,42,1319,1837,1571,1067,128,1834,1213,896,2126,2138,91,1320,869,991,72,207,2137,886,930,1166,147,149,183,1205,114,83,1204,1295,233,61,1199],[1213,1018,1172,1179,2020,897,896,2125,2134,2135,1834,23,1595,1184,1044,2139,142,1623,143,1177,1035,1824,168,31,2140,881,1067,1833,14,40,42,1193,884,1319,200,1837,892,86,2141,619,953,867,701,182,184,1118,1205,232,44,114,972,147,930,1263,64,183,909,1727],[897,1832,2021,33,1012,882,1072,1838,167,2126,890,77],[1837,2127,876,17,16,1182],[897,896,1830,15,1012,882,1838,126,2126,886,77],[1213,1258,1838,1012,1835,50,1020,219,902,1170,1662,91,78,1150],[897,896,1913,2126,1835,67,77,882,886,126],[1041,2144,2130,897,867,2143,884,134,898,200,1044,201,2145,876,2147,1838,2146,1012,1742,39],[1041,1213,896,2148,1922,25,876,1833,22,903,39,1012,969,1838,147,226,1913,67,114,921],[897,1041,2130,1837,2149,141,1565,1073,1044,25,143,867,2143,1824,182,184,201,883,1030,1833,40,892,884,86,94,87,1205],[31,1183,1824,33,1070,16,876,1833,1606],[883,977,975,199],[85,1233,1150,201,97,1177],[2151,1834,896,876,1026,883,1830,1840,2152,47,18,1105,85,100,1102,135,2153,1836,98,884,1073,200],[1834,2151,2154,1833,38,1184,1044,1571,40,1070,884,1837,200,898,1030,892,64,134,86,94,930,1205,149],[897,23,867,896,142,1742,182,1834,1832,31,890,1183,1824,33,143,1070,1073,1836,16,141,1580,1042,79,1996],[1837,885,141,175,1042,903,69,128,79,886],[1834,1026,883,2152,1840,50,47,882,2157,1236,1836,884,200,1073,1044,143,201,1824],[2019,1911,1715,1258,1179,1172,1018,897,896,2020,2124,2142,615,616,504,506,953,699,2138,2150,1834,23,2126,867,1838,182,2155,142,2156,2158,1833,14,38,1184,1044,40,1580,1070,884,184,1837,200,1030,892,86,94,1205],[744,661,662,515,514,389],[1018,554,385,389,1845],[1179,1172,1018,2160,2161,620,390,387,382,516],[1179,499,404,814],[897,1832,1551,2021,2143,1012,1070,1838,2126,2147,77,877,890,16,168,1824],[1433,403,814],[1538,1172,1190,1258,1179,2163,2164,2165,699,1025,1973,50,1012,1838,2147,1922,2050],[902,1150,183,115,1402],[898,897,2021,1551,882,1832,1972,890,76,77,1012,1838,1034,1836,1973,1408,1961,1802,913,115],[1034,1836,1408,897,896,1832,1551,2021,867,882,969,182,1972,147,890,77,76,2167,135,208,898,2168,30],[897,1972,182,896,147,1408,883,1961,888,85,890,76,75,2167,135,208,202,913,1154,115,79,1423],[1830,2029,875],[896,2171,888,1833,883,85,1258,1025,50,969,897,867,882,1972,2170,77,890],[1538,1172,1190,1258,1179,1018,897,896,2166,620,966,953,814,402,699,1034,1973,1836,2169,1025,50,1012,1838,2171,888,1833,883,2172,1831,2040,1968,97],[1179,1172,1018,806,808,966,399,620],[1837,897,1034,2089,867,182,1836,1973,1408,896,1832,2021,33,890,1012,969,882,1072,77,76,1838,147,134,1423,2167,115,208,913],[1172,1190,1538,2174,1179,1018,897,896,2166,2173,620,142,1826,966,953,2005,814,402,699,1034,1973,141,1073,143,40,1182,885,17,2175,883,875,132],[871,995,200,898,135,1770,134,136,1150,1181,115,225,1402,930,148],[1408,897,23,1834,896,1832,2021,31,882,1183,1824,1037,1972,33,890,1070,76,1836,2177,38,40,1184],[1836,871,199,875,16,1182,1736,17,1184,995,227,200,992],[134,1072,1037,136,201,1181],[897,23,1258,2178,1025,50,882,175,126,896,2171,886,76,1408,1834,1402,115,1153,226,1204,1299,233,154,1089,1403,19,49,1407],[1836,2178,883,871,199,897,23,1258,1025,50,882,1972,896,126,2171,886,76,2180,875,2179,16,85,1736,1773,1184,200,227,1072,89,2181,182,941,49,20,1403],[1408,115,871,1073,1773,227,100,97,1402,1177,225],[1072,1037,136,201,1181],[2178,883,897,23,1258,1025,50,882,1972,1834,2126,896,1836,2182,1035,16,875,135,1770,902,127,886,76,2184,200,1773,2183,85,1150],[49,20,1403],[890,76,998,999,98,184,2167,903,202],[200,85,86,1773],[897,23,1258,2178,1025,50,882,1972,1834,2126,896,871,883,199,2185,1070,1033,1837,200,1073,2188,890,76,998,999,98,75,2183,1150,135,202,875,1154,2186,184,941],[897,23,1834,1258,896,2178,1025,50,882,1972,2189,1833,38,1184,900,40,1070,1033,1837,17,875,135,134,136,902,1035,1183,2083,127,891,76,78,998,999,1770,200,149,2137,930,182,905,941,45,43,1089,1146,137],[897,896,142,2005,23,1834,1832,2021,31,890,882,1183,1824,76,33,143,1070,1073,1184,16,141,1580,38,79,871,140,225,930,67,65,1153],[897,23,1258,1834,2126,1838,2190,2191,1025,50,882,896,142,2005,871,883,132,199,875,2186,941,174,1154,184,996,1837,999,76,1968,891],[1834,1538,1172,1190,1179,2163,2165,2126,699,1838,501,814,2190,2191,2192,14,38,875,1184,143,40,1035,1033,134],[2054,898,885,200],[1408,897,23,867,182,1834,896,1832,2021,31,969,882,1183,1824,1037,147,1972,33,890,1070,76,1836,2167,135,2194,142,143,1073,141,175,930,1154,67,65,79,1153],[1836,883,897,1972,1408,182,875,1830,1583,16,888,885,1035,1736,85,95,2170,2167,100,202,1177],[883,897,1972,896,147,182,1836,2196,2180,2184,1770,930,86,76,890],[68,1770],[897,23,1258,1025,50,882,1972,896,147,182,1834,2054,883,2197,1070,1583,875,2180,1035,2198,888,930,85,76,890],[1182,1035,17,141,885],[883,132,875,2200,16,143,1033,1073,200],[1911,2159,1538,1172,1190,2019,1715,1258,1179,1018,897,2162,2174,2176,1834,23,2193,620,966,953,867,814,402,699,2195,1025,50,969,2199,2201,1833,38,1184,1131,40,1837,1070],[1179,1172,1018,386,387,620],[2200,16],[1408,897,1236,189,1140,76,1402,1423,115],[1041,1837,2130,1538,1172,1190,1258,1179,1018,897,896,2203,1432,506,1034,620,1836,2144,2127,1752,142,1565,2005,25,867,182,2204,1024,875,1840,50,135,134,1012,882,902,1037,1838,183,2205,77,87,890],[2130,1041,1832,33,1072,134,887,1826,2012,898],[17,16,1182],[1833,1835,39,1153],[1041,1837,1213,897,896,1836,2208,876,1833,2014,40,867,1184,182,176,891,77,2209,1012,969,882,1838,147,76,1423,67,114,921,1205,226,184,1154],[921,1205,226,184,1154],[897,200,1044,176,2130,134,1041,1837,1213,896,1830,15,887,1012,969,85,86,1838,147,891,1831,77,74,867,182,2211,114,1153,1423,202,78,902],[147,67,114,2211],[1041,1837,2130,1213,897,896,2210,884,134,898,200,1044,176,2212,876,1833,2014,2209,891,867,882,1012,969,77,182,76,167,1838,2213,1153,1423,202,78,902],[2130,1213,1179,1172,1018,897,896,504,494,620,966,807,2207,2214,142,1826,141,2005,1073,1044,143,176,1824,201,883,1030,1833,219,891,902,77,78,1120],[1538,1179,1172,1018,2206,2215,1432,506,495,620,966,284,807],[1830,1832,13,887],[1830,1836,16,1120],[897,867,182,1213,896,876,1830,15,969,882,2217,883,2218,1070,884,1837,17,167,1042,1181,134,176,201,887,85,86,891,2213,1153,202,902,1170,78,91,1423],[31,33,1183],[897,23,1834,1179,1172,1018,896,504,494,2203,620,966,867,807,182,2219,1833,38,1184,1044,40,1070,1837,2209,969,882,147,175,891,76,2220,884,167,200,898,135,134,902,930,78,1770],[31,13,2220,1037,898,885,200],[1968,891],[1029,238,1154,184,1972,182,1028,898,219,2223,76,79,2167,1205,94],[103,95,1402],[897,1972,182,1408,1029,238,1213,896,1836,2144,885,175,1154,2224,135,902,183,2225,891,76,79,2213,1153],[76,86,890],[897,23,867,182,1408,1029,238,1834,1213,896,876,1830,15,969,882,147,1972,2222,2226,1033,2227,930,134,1028,898,219,902,2083,2224,2223,78],[897,2216,23,1834,1538,1172,1190,1179,1018,896,2221,1432,506,495,620,966,867,284,182,807,2228,1833,38,1606,1184,1044,40,1033,200,898,892,134,86,64,930,147,969,972,1835],[1836,2218,1549,1120,143,1073,141,175,930,76,95,891],[897,23,1834,1258,1179,1172,1018,896,504,494,2203,620,966,867,807,182,1026,50,969,882,147,2230,1070,2220,883,884,200,1073,1044,143,201,1824],[1834,1832,2220,890,885,76,141,930],[902,183,930,2167,1402,141,115,885,1837,1205,1153,94,103,1031],[897,23,867,182,1408,896,142,2005,1834,1258,1836,2204,1024,1549,1840,50,969,882,147,2232,875,135,132,902,2083,1154,184,2233,76,1140,891,189,95,1236,885,1837],[1834,1832,31,2220,2010,890,1824,885,969,882,76,143,141,147,1042,930,1579,68],[15,50,1024]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk6 : checkLearnList db 2137 learnChunk6 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk7 : List (List Nat) := [[1549,875,930,134],[897,2229,896,142,2005,2216,23,1834,1213,1538,1172,1190,1258,1179,1018,2231,1432,506,495,620,966,867,284,182,807,2234,2235,884,2236,969,882,147,2227,2237,1830,930,134,141,1565,1028,885,184,219,1837,902,1205,114,94,890,1150,78],[1911,1179,1172,1018,897,896,1715,2019,2159,1190,1538,2202,1213,2216,1834,23,2229,142,2005,2238,1833,14,38,1184,1044,1571,1177,143,40,141,42,1824,1035,1580,31,1432,128,884,2140,504,1008,891,620,2227,79,867,1153,182,184,114,1205],[1191,1172,1249,544,547,1919,717,1536,725,500,643,1881],[868,867,1831],[2241,174,1830,67,877,66,972,226,903,184,996,999,1837],[898,1941],[135,1552,1188,877,136,2008,1182],[896,2244,1179,1172,1018,632,637,834,835,499,2243,871,623,2242],[1191,1455,1454],[836,834,286],[1911,2239,2240,1191,1179,1172,1018,2245,2246,633,2247,502,501,623,1882,946],[2239,1191,1911,1179,1172,1018,2240,2248,548,639,640,628,634,514,518,835,924],[1018,642,500,498,1857],[1191,1172,1249,1248,717,721,725,545,546,2250,1250,1880,502],[1034,1836,1973,1408,871,174,1258,896,2147,2145,1838,1012,50,1023,238,903,184,996,1752,875,135,134,1188,1037,136,169,1181,901,201],[499,1179,1018,626,837,987,1849,1034,2252,1926,24,1187],[2241,174,972,999,226,184,903],[886,1158,81],[2241,871,174,896,2242,1258,898,887,199,1832,85,2188,1072,884,89,1836,1664,16,877,2147,1838,1012,1835,50,1022,156,1225,151,1253,205,221,2254,104,1234,2255,127,125,1187,909,184,128,996,1257,60],[1258,896,147,242,1254],[883,901,1832,168,123,1122,886,77],[201,204,1170],[883,2258,33,1836,1070],[1258,896,877,2147,151,1838,1225,1012,156,50,1022],[2241,871,174,896,2242,897,2256,135,1188,136,1181,1182,2260,2259,1246,2261,15,2217,16,1012,882,884,1838,167,2126,902,77,127,886],[1179,1172,1018,897,896,621,622,499,908,2241,2253,836,834,871,2242,174,2262,1831,1926,886,1186,1187,24,127,1070,1182,1824,168,901,202,1188,136,33,887,884,2188],[1179,1018,2263,629,635,642,834,500,498,1849],[1191,1172,1455,501],[627,290,1887],[1034,2241,908,1179,2266,837,2252,1926,24,1187],[1911,2239,1191,2249,2251,2264,1179,1172,1018,621,622,908,2265,515,2267,1868,834,290],[1018,550,501,503,1850,1861,722],[85,199,2241,174,1034,1836,1408,897,896,1012,969,882,1838,147,226,913,903,1968,115,77,76,79,1423],[1034,1836,896,898,2270,15,1793,875],[135,134,1188,1037,136,168,1181,901,201],[2251,1191,1179,1172,1018,897,896,2269,624,953,2241,182,927,518,1034,1973,630,1878,871,2242,174,888,2272,898,2271,1831,2040,1968,97],[837,836,625],[625,630,631,1848],[1830,69,877,865,66,149,999],[2083,165,1187,1230,128,190,886,1260,75,82,105,1262],[1837,897,1461,59,941,168,1815,202,1150,1170,91],[1230,890,130,82,2255,1262],[17,877,1837,871,2164,883,199,1258,897,896,2261,2147,1838,1012,1835,50,1022,156,1225,104,2277,2278,1836,98,884,2188,2279,168,1183,1824,169,1187,127,78,886],[1179,2274,871,1241,1172,1018,897,550,2275,834,636,2164,515,883,927,182,225,241,1184,900,2276,866,149,996,1837,999,2280,25,1831,1187,886,24,127,884,1824,2188,168,890],[2239,1191,1911,1179,1172,1018,897,2249,2251,2264,2268,2273,2281,624,516,2241,927,182],[1172,1248,2240],[1179,1172,1018,896,632,637,834,835,499,888,872,623,2242],[1911,2239,2283,2282,1833,1191,1179,1172,896,2244,898,30,2284,2246,633,2247,875,888,1830],[1833,626,1606,837,872,987,174,1849,1034,1973,2082,2272],[898,901,135,168,123,1188,886,169,77,74,1187,1122,78],[39,226,969],[2241,908,1833,1179,1018,897,896,499,2286,836,834,872,2242,174,2287,30,2288,1189,903,1815,40,184,1070,884,1837,2071,999,877,86,15,17,887,1012,1182,135,1838,1185,2126,127,77,886],[2282,1833,2239,1191,1911,1179,1172,1018,2283,2285,621,622,908,2289,2265,515,1034,40,1189,2288,872,837,836,1887,627],[544,2251],[1179,1172,1018,548,549,639,640,641,628,634,1883,514,1846,924],[1179,1018,629,635,642,834,500,498,1849],[1191,2291,2292,1179,1172,1018,897,896,2269,888,624,953,2241,182,927,518,630,1878,872,2242],[630,2275,514,515,908],[1833,872,199,22,165,2277,2227,104,882,1225,50,156,1019],[1833,872,898,199,50,39,1019,903,1815,156,128,1230,890,1225,82,151,104,1262,2255],[1911,2239,1191,1258,1241,1179,1172,1018,897,896,2282,1833,2290,2291,2292,2293,2294,2274,872,2295,834,636,514,515,2164,927,182,225,241,1184,900,40,2276,1070,884,866,1837,17,149,877,999,134,86,898,2296,2297,1012,1838,2126,2147,77,25,886,890,1187,168,127,1824],[2241,871,2242,174,1664,887,901,1836,1832,2188,884],[896,2244,897,1824,168,1179,1172,1018,632,637,834,835,499,623,2241,2299,1833,872,2242,174,887,903,1832,1926,880],[1911,2239,2283,2298,896,142,1189,143,1191,1179,1172,1018,2300,2246,633,2247,502,2265,623,1882,946],[142,1189,143,1824,1182,626,837,987,1849,1034,1973,1836,40,141,1787,1120,2299,885,87,136,1837,1155],[135,136,1188],[908,896,142,1189,143,1182,2303,897,1824,168,1179,1018,499,2302,836,834,2299,1833,14,40,872,877,1070,2242,141,1837,887,998,1832,86,884],[1911,896,2239,1191,2298,142,1189,143,1182,2303,1179,1172,1018,2283,2301,621,622,908,2304,2265,515,1034,1973,1836,40,2204,141,875,885,1752,1868,834,290],[896,1191,142,1189,143,1182,2303,897,1824,168,1179,1172,1018,624,953,2241,182,927,518,1408,1034,1973,630,1836,40,2204,2089,141,1878,875,885,871,1832,1793,1837,174,890,882,901,77,2187],[872,871,1833],[2239,1191,1911,1179,1172,1018,896,2298,142,1189,143,1182,2305,2291,2292,2293,2306,550,2269,2275,2274,834,636,515,2276,866,140,2307],[897,23,1576,1183,1338,1241,46,1834,1179,1172,1018,896,632,637,834,835,2054,499,2307,623,2241,174,1050,235,900,2303,898,1546,85,89,1131],[1911,2239,2283,1191,1179,1172,1018,2246,633,2247,502,2265,623,1882,946],[1911,2239,2283,897,2308,23,1191,896,1576,1824,2310,2309,142,143,1189],[1834,1832,31,1546],[898,2312,2082,875,884,1830,2188,887],[168,201,901],[2241,2307,174,1834,2126,1838,1241,46,897,896,2313,135,2272,2303,1188,1035,1181,2314,1037,1170,91,1122,68,2287,199,200,983,885,1976,224,911,1245,60,61,1257],[499,897,2241,182,908,1179,1018,626,837,987,2307,1849,174,2315,38,2288,1184,903,1177,227,184,228,2257,1211],[2241,2307,174,996,1261,184,50,1186,969,226],[147,149,969,1259,50,156,1022],[156,71,1225,1262,104],[1260,2307,1837,896,67,2254,105,1830,898,199,897,2241,182,1258,1184,900,227,2318,909,60,1256,98,2319,1022,50,969,2257,226,228,1177],[2307,898,199,1837,1260,2241,174,1258,897,896,1830,67,2254,105,2320,1736,2314,68,1546,1256,85,60,2319,909,1022,147,50,969],[2307,112,105,2254],[1258,897,23,2241,2307,174,1241,46,1049,190,1260,2317,1837,2322,1834,896,898,2312,199,2321,887,85,2188,884,1836,2218,1256,60,909,147,125,969,886,1835,50,82,2254,1022,1262,156,104,1225],[68,127,78,886],[2126,897,896,135,2303,1188,1181,1182,2314,1170,91,1122,2324,1187,902,169],[897,2241,182,1834,1179,499,2316,836,834,2307,174,2325,2323,38,2288,1184,903,1177,227,184,228,2257,1211],[31,2220,1037,885,200],[2241,2307,174,1834,2126,1838,897,23,1258,896,898,199,2327,875,15,969,1243,242,226,1189,903,227,184,996,61,1240,205,239,1239],[1834,2126,896,2328,135,897,2241,2307,174,2303,1181,2314,1170,91,1037,2272,1035,1838,1241,46,23,901,1185,199,2259,200,127,983,885,1173,139,224,1238,1245,191,61,1244,1237,197],[2241,2307,174,897,23,896,2328,2272,2303,1181,2314,1037,2329,1972,1561,882,15],[2241,908,1179,896,2266,837,2307,174,2330,1833,38,2288,1606,900,903,2303,184,875,996,17],[1911,1018,2239,2283,1179,1172,2311,621,622,908,2308,1191,2326,2265,515,2331,1868,834,290],[875,14,2200],[626,837,1849,987],[1189,897,182,1179,1018,499,2334,836,2307,174,227,903,2314,184,1177,228,2257,1211],[2308,2239,1191,1911,1179,1172,1018,896,2283,2311,621,622,908,2241,2332,142,1189,143,1182,1824,2303,31,2333,2335,1455,515]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk7 : checkLearnList db 2237 learnChunk7 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk8 : List (List Nat) := [[23,1832,31,2220,2021,1183,1824,1070,885,882,1836,16,200,865,148,992,1808,76,67,890,886,169,127,1187],[896,67,68,66,1149,1008,76],[996,1837,999,2307,898,201,1184,227,900,897,168,199,1258,1241,896,2083,174,1187,902,128,202,1177,228,204,1211,1166,241,2338,886,2277,76,104,882,1225,50,156,1022],[68,67,104,70,1225,156,1022,50,882,185,76,1158,1149,127],[105,1837,898,1838,1258,896,67,68,66,2340,2278,1461,125,162,1008,1080,185,76,205,890,1232,85],[1258,896,1835,50,2278,1022,104,156,1225],[128,127,1187],[897,190,1260,996,1837,999,105,2307,227,199,1258,896,82,76,882,1835,50,1022,156,1225,1259,104,182,2278,1262,98],[896,67,1836,201,900,897,168,199,1834,2126,1838,23,941,2278,49,70,1405,1158,57,128,1195,1265,228],[898,897,168,23,1834,2126,1241,46,1046,201,1184,896,147,900,149,2344,890,2188,884,1836,85,1838,2339,190,1260,996,1837,999,105,2307,1258,67,2319,1022,50,882,185,2345,125,1158,70,1461,1232,162,205,1080],[897,896,898,2307,199,2337,1241,46,23,168,1046,190,1260,201,900,1184,1834,2126,1838,865,147,149,996,1837,999,2339,2344,890,2188,884,1836,2346,886,125,128,941,2342,49,882,1405,185,57,1265,1195,228],[898,201,900,2347,1830,17,866,996,149],[1824,2343,1183,898,1838,897,66,2338,1008,2083,1049,190,1260,2341,185,169,1815,1265,202,204,1170],[897,176,165,1184,1046,2344],[1824,148,896,147,2307,898,199,1258,897,2343,149,996,1837,999,2349,886,76,882,50,1022,156,2350,1049,190,2344,1259,1184,225],[105,897,176,1824,1258,896,67,2340,1232,1138,234,1405,239,1189,202,1170,1150,91],[897,176,1049,190,1260,1824,1183,1258,1070,885,1261,1836,95,50,882,76,185,2352,886,127,1187,1149,169,890,902,88],[897,176,1824,1838,1258,896,67,68,66,2340,2278,125,1008,76,185,2352,85,1968,1150,202],[897,190,1260,105,1838,1258,896,886,76,82,882,1008,50,1022,156,1225,151,104,1246,1262,100],[1824,1183,2307,898,199,2126,1258,897,865,2351,1181,176,225,1049,936,190,1260,2353,1837,2354,2355,130,127,1022,1187,50,169,882,2227,902,76,884,890,1836,88,1149],[2307,898,199,1241,46,897,23,1834,896,2337,2348,1824,2356,15,16,882,1070,884,17,167,1181,2227,225,936],[86,1046,2227,890,190,882,82,1260,50,105,1019,1262,156,104,1225],[1241,46,897,23,1258,896,898,2357,1833,38,30,1184,900,40,1070,884,1837,17,200,998,2358,167,1815,882,39],[897,896,2303,1181,176,2314,1182,2198,1258,1261,2353,50,901,882,123,76,886],[123,127,1185],[1191,2293,1241,46,897,23,1834,1179,1172,1018,896,624,2275,2269,2126,836,834,2307,636,515,2359,135,2303,1181,1182,176,38,225,2198,1049,936,2361,886,76,882,15,2360,2355,1837],[888,2241,182,69,1131,176,1736,1049,148,190,2318],[125,896,147,897,182,1241,46,23,1181,1182,176,148,1049,190,1259,184,1186,1173,202,2259],[897,2241,182,1834,936,898,2054,1241,46,23,1258,896,865,147,125,969,1835,50,2021,1022,156,2364,149,2363,85,95,1073,98,1150,202,1815,1046,190,1259,183,148,1736,1166,1177,204],[550,1179,1172,1018,896,636,518,2365,1830,15,866,969,147],[630,395,518],[1018,1172,1179,550,2367,2054,2241,896,898,2366,835,924,2307,518,174,2327,875,15,1583,969,996,226,184,903],[897,2241,182,550,953,1834,1179,1172,1018,896,2054,2367,2368,2303,1181,1182,176,2198,888,1129,1837,885,95,936,1878,518,996,2272,184,930,1186,147,97,972],[1911,2239,1191,2336,2291,2292,2293,2308,1179,1172,1018,2362,550,2369,2274,2295,516,834,291],[897,2241,182,1824,168,1182,896,142,1258,201,1596,1177,866,204,147,125,149,1166,969,183,15,50,1259,1019,156],[1191,896,142,1189,143,1182,2303,1824,31,2333,897,168,2293,1241,46,23,1834,1179,1172,1018,2269,624,518,2367,924,835,1046,190,2371,883,1833,38,40,1131,1070,1837],[2239,1191,1911,1179,1172,1018,896,2308,2336,2291,2292,2293,2370,142,1189,143,1182,1824,2303,31,2333,2372,2274,514,515,2307,140,865,907,1830],[1851,1845,1433],[543,541,1018,720,2374,924,502,1842],[516,2374,635],[635,636,514],[642,406,1844],[1034,1836,2303,2276,866,149,996,1837,17,999,875,1832,1551,33,1793,1183,882,168,76,890],[2307,927,225,1184,2379,1181,1182,143],[30,2327],[17,996,149],[23,1834,2307,898,2381,875,1830,15,866,882,2382,1972,1181,225,201,936,1037,2227],[1972,169,882,1154,50,238,1023],[86,1185,2227,890,882,78,1835,1150],[2380,23,1834,2307,2383,135,2303,1188,1181,176,38,225,2314,936,1037,2385,1972,2384,882,15],[865,866,1830],[1911,2239,1191,1258,1179,1172,1018,897,896,2373,1190,1538,541,542,543,2375,2376,2377,2378,514,1408,912,1844,2307,2386,140,2387],[1191,1172,1248,292,295,296,297,547,1250,1877,632],[1191,1172,494,495,1455],[1179,1172,1018,623,504,1888,1871,719],[946,305,1887,1889,504],[1213,1258,1041,2130,2144,991,183,1187,25,2147,2145,1838,876,1012,1833,50,1606,869,884,166,134,902,1020,219],[38,30,1184,1044,40,200,884],[1832,31,870,1824,1727,16,183,991],[2394,23,2241,182,1571,17,164,1431,189,47,1242,1428,206],[2241,898,2394,876,1830,15,969,147,242,906,2395,869,166,199,208,1727,1188,183,209,2396,991,1736,16],[2397,2303,1042,1181,1182,134,38,876,13,16,884],[2241,1258,1241,897,896,2393,46,2398],[176,2314],[1020,219,1188,222,1430,147,242,1316],[897,2399,896,142,1189,143,1824,168,2400,1044,141,2130,23,31,2140,901,1177,1834,1618,869,199,986,146,240,1321,192,942,206,200,884,1836,2241,1182,903,128,2303,204,1166,183,2394,184,2126,1838,182,1213,1258,1008,2157,1429,114,2401,1840,50,1236,969,1243,47,242,208,57,1188,1235,222,61,1428],[504,2241,897,896,1868,1887,2399,142,1189,143,1182,1824,2303,168,2400,1044,1177,141,2130,23,31,2140,903,901,128,204,200,1166,884,183,1836,994,2402,1830,15,886,882,76],[1179,1172,1018,2391,2392,621,506,2403,279,307,719,715],[2388,2239,1191,1911,1179,1172,1018,2389,2390,2404,508,621,623,308],[1191,1172,494,495,1250],[629,642,1876],[1191,2407,1250,1875,630],[1191,1172,545,546,2406,2408,505,507,1250],[494,496,497,726,718,1878,1880,953],[1869,1853,625],[199,30,869],[1837,2307,2412,898,135,2303,134,1188,1182,33,2198,2361,869,884,886,209,40,1831,999,1189,76,39,882],[896,1041,2130,2413,876,1922,2145],[38,2394,1571,898,2303],[870,869,1832],[2307,2416,199,896,2414,2415,876,898,2303,13,1042,1182,134,16,884],[2410,1018,897,896,504,506,548,2411,2307,719,1874,2416,199,2417,142,1189,143,227,1824,991,168,2400,2089,901,1044,141,2140,2130,31],[1191,2410,2409,1179,1172,1018,2418,624,2407,640,517],[1832,33,887,1188,135],[2208,876,2288,40,1189],[2307,1041,2130,2242,1837,2420,2421,884,134,2071,898,887,85],[2241,2307,174,182,2422,1834,23,2415,876,1830,15,2217,2218,969,882,884,147,167,2227,901,930,2188,134,887],[897,2241,182,550,953,2410,1258,896,629,1870,2307,174,2423,142,140,1189,903,143,227,184,1824,2400,1177,228,1311,1211,242],[1191,2410,1179,1172,1018,2419,953,550,2424,517,1873,630],[1890,624,641],[876,2415],[1911,2388,1213,2239,1191,1258,1179,1172,1018,897,896,2405,2409,2410,2425,920,505,508,2387,147,2426,2241,969,182,1835,15,50,927,972,1834,23,2427,142,140,1189,143,1182,1824,2303,149,168,2400,31,1020,1044,219,95,1188,2385,884,1836,1150,89,94,1429],[1884,1885,642],[1911,1172,2239,1191,2388,2428,1190,723,724,716,541,542,543,2429,505,507,1432],[851,862],[2430,860],[2432,850,863],[849,859],[2434,861,2431,1227,1268,768,756,1248,1556],[846,847,848,2435,2434,861,2431,485,486,464,605,1268,1556,756]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk8 : checkLearnList db 2337 learnChunk8 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk9 : List (List Nat) := [[2434,596,1460],[2436,846,847,848,2435,2434,861,2431,1268,475,2437,791,607,674],[2436,846,847,848,2435,2434,861,2431,2438,770,776,2437],[1126,1832,887,68,1752,1123,1066,34,32,926,1438,1171,217,207,983],[189,176,1488,1178,152,237,1111],[1372,1366,27,881,880,165,2441,1169,1176,177,1598],[1178,176,881,903,25],[1836,2443,237,1111,1912,202,24,1171,902,168],[1552,1372,2442,155,51,1066,1062,2444,1169,1176,24,881,880,177,1598],[189,176,1488,894,186,127,1063],[51,39,1366,1178,27,880,2446,1169,1176,127,894,177,1598],[2447,1066,1062,1837,2127],[1126,2008,1373,877,1552,2440,2445,2448],[1126,889,1124,68],[2450,1834,1126,1366,2442,27,877,881,880,16,1611,884],[2450,77,1066,1062,1836,1837,1371,60,1834,877,2307,1126,881,880,1065,1912,174,1611,168,126,957,1064,1127,173,171,1362,161,1355,66,887,1091,88],[1373,2450,1834,2440,2451,51,1066,1062,1836,1837,1371,60,2449,1175,17,877,2307,1372,1126,2443,2444,77,226,237,152,1284,2452,24,1063,126,893,894,168,165,1171,1127,220,171,1362,161,1355,66,887,1091,88],[1169,895,127],[2450,1834,1126,1366,27,189,2446,881,1488,1178,186,1063,1068,177,1157,1598,202,880,1064,2217,134,877],[1065,880,126,171,1091],[2450,1126,1834,2449,2454,77,1175,1373,2307,2453,136,2455,51,1066,1062,1837,17,1836,1155,877,1752,64,87,1171,1127,88,2456,24,27,1063,126,894,1091,174,176,175,179,1365,1290,191],[1373,1126,2457,1833,2448,1606],[2008,1623,877],[881,880,124,171,1091],[2450,1126,1834,2459,2454,77,141,1787,885,887,87,1171,1127,88,2460,25,1068,126,893,1091,171],[2307,140,2450,1834,1126,2440,2461,877,1830,16,887,931,884,86],[132,136,904],[2439,2436,2450,1834,1126,846,847,848,2435,2434,861,2431,1268,475,608,1460,674,794,2458,143,2459,1175,2463,2462,14,877,141,1069,39,1066,1062,1837,2127],[847,846,2434,861,2431,2436,2464,770,779,766,776,260,1460],[2465,846,847,848,2435,2434,861,2431,356,1268,464,794,800,674,1460],[847,779,771,464],[846,847,848,2435,2434,861,2465,2466,2467,961,768,776,464],[1908,1907,946],[2434,1361,1460,2437,2469,961,987,1910],[893,902,127],[1171,2471,168,1169,1176,127,169,894,1615,177],[127,126,1063],[32,1062,1836,1752,885,21,175,882],[893,894,174,165,166,988],[1070,885,1836,95,1119,971,63],[1832,2476,33,1752,1615,98],[126,2477,888,66,63,971],[2473,1832,34,2478,1835,67,1062,1119,1836],[1063,883,880,201,1831,24,1135,1062,1070,884,203,1835,1837,200,971,2041,1073,66,888,1119,98],[2241,1134,2475,128,125,1176,182,926,938,2473,126,1167,168,2480,1168,2479],[1134,2481,136,1072,134,877,1583,13,885,883,200],[1134,889,1133,69],[2483,1834,2241,1134,2482,1833,888,1606,1830,69,877,1132,2127,41,884,926,134,182,2475,1176,128],[1167,1168,87,142,1178,96,201,892],[143,1073,141,877,17,16,1070],[848,847,846,793,800,1134,466,467,606,608,2483,1834,2484,2486,1168,2485,142,135,132,1178,1171,96,87,892],[165,883,2474],[1169,1176,177,1598],[2472,2008,877,2473,893,894,165,2488,1833,892,74,886,2489,176,900,1178,69,39,2127,1062],[893,894,168,2489],[1476,1473,189],[1063,1062,882,24],[1835,51,1097,2492,87,1176,128,1174,96,201,892],[1752,34,926,1438,207,217,989],[979,1100,2490,1167,2491,2494,1062,2493,1836,126,877,1830,1922,889,87,1119,2495,880,168,1575,1176],[1100,889,1097,67],[1552,1818,877,1922],[847,1100,466,791,2497,1834,2498,2496,2485,143,2008,1073,877,141],[848,846,1910,608,467],[847,846,2434,791,693,465],[2487,987,2499,287,2500],[2468,846,847,848,2435,2434,861,2431,1268,2470,2487,987,2501,2502,696,289,290,477,608],[2434,771,768,756,261,1556,980,713],[847,846,2434,2437,466,776],[2504,2434,1361,779,1899,961],[2468,846,847,848,2435,2434,861,2431,2503,2504,2505,2506,776,778,765,465,980,683],[2434,1460,301,268,794],[2507,2468,846,847,848,2435,2434,861,2431,1268,468,478,2508,2487,791,987,288,696],[848,847,846,2434,861,2431,2435,2468,2507,2509,2504,468,776,2508],[268,674,264,266,532],[484,486,1856],[1836,16,2473,875,893,1752,21,1066,32,1064,1611,881,1833,1606],[1833,1606],[2514,21,1611,881],[128,126,1068],[2513,893,1168,1167,168,1934,1169,875,24,2514,2515,881,1064,2474],[1134,2483,1834,1973,2516,1034,1836,2517,1552,134,136,1168,2454,1064,1037,168,77,87,1155,1837,69,1066,888,1835,32,1833,96,1091,880,885,1135,179,26,95,926,207,182,992,1495,967,227,203,904],[2434,861,2431,2433,847,846,2510,1340,1190,848,600,2511,790,1134,2483,337,338,339,1834,2512,693,1034,1973,2518,1623,1168,2513,143,2463],[32,1171,2471,168,21,1169,874,127],[1834,1013,2520,1835,874,893,1831,2014,883,165,891,85,96,887,900,68,69,1155,1152,169],[127,2516,1169,900,77,96,176,891],[2450,1834,1013,1835,1126,893,2521,1830,15,887,74,87,1091,1127,171],[1013,1014,877,15],[2450,1834,2524,1126,2523,2522],[141,143,1073],[96,87,201,892],[848,846,1126,2450,347,348,1834,605,2524,2526,2525,134,1072,136,900,96,2527,1171,135,2454,77,176,891],[1834,1034,1836,1973,16,2522,875,893,2514,1752,21,1066,885,881,32,175,1171,1068,168,1598,1169,177],[846,1100,2497,350,1834,696,1034,1973,1836,1623,2529,1167,87,2527,900,2516,893,168,1169,1101,24,171,1119,1830,69,875,2127,1155,1752,881,169,885,175,1068],[523,521,270],[272,275,696],[848,847,846,861,2431,753,2528,2532,2531,1100,2497,350,2530,135,1834,696,1171,1973,2527,1623,134,900,1072,136],[2434,861,2431,2433,847,846,2510,1340,1190,2519,2533,790,337,338,339,691,2512],[2434,861,2431,2433,847,846,2510,1340,848,2534,987,341,342,343,335,521,2531,299,691],[2434,861,2431,2433,847,846,2510,1340,848,2535,1192,787,789,335]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk9 : checkLearnList db 2437 learnChunk9 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk10 : List (List Nat) := [[21,32,2209,1064,881,167,177,1068,1615,169],[2537,1066,2493,33,167,1072],[201,203,1135],[2450,1834,1126,1134,2486,1372,87,168,887,1169,68,67,69,1123,1417,2538,2539,883,1833,2209,1153,2493,237,167,1112,1064,218],[32,1066,2493,33,167,1072],[1833,96,883,1135,203],[1835,2209,1153,883,202],[2450,1834,1126,1134,2486,1372,2540,1171,1127,2541,2542,888,69,1132,67,1417,1153,203,218,237,1112],[2450,1834,1126,1134,2486,2544,2454,77,168,1171,1127,2541,2542,888,891,69,165,2543,883,1062,2493,40,175,1073],[1583,16,1070],[1126,2450,1834,1134,2486,2546,877,2473,2545,893],[2450,1834,1126,847,260,775,1134,2486,2546,877,2547,136,134,1072],[846,364,484,682],[2434,861,2431,847,846,2510,1340,1190,848,2548,2549,775,961,262,370,605],[265,264,683],[2551,680,681,269],[846,2434,861,2431,2550,2552],[2434,861,2431,847,846,2510,1340,2553,761,763,359,358,708,683,299],[2434,861,2431,2433,847,846,2510,1340,2536,2554,759,772,774,359,358,681,683,286],[848,847,846,2434,861,2431,344,671,1268,1227],[2434,1556,592,1227],[2434,861,2431,1383,770,771,407],[1169,1176,177,169,1615],[894,893,2559,168,1127,171,1332,177,1073,1615,175,169,1068],[2450,1834,1126,2526,2560,127,126,2516,1169,1332,1174,77,96,176,225,926,26,881,1065,41,1835,1149,1836,68,1070,1128,1837],[2450,1834,1126,1081,2561,877,1830,2217,16,20,887,1070,884,86,17,931,1175,140,147,148,15,2560,127,12,125,1194],[176,1169,2559,177,890,1073,1831,78,175,1150,1010,1835],[1834,2526,134,1072,136,1175,1174,135,1171,87,2563,894,123,127,902],[1174,894,2563],[132,14,883],[2556,2450,1834,1126,848,847,846,2434,861,2431,2558,1227,2467,2307,2562,2564,877,2217,16,1070,17,1175,135,1171,87,2566,2565,123,127,902],[847,846,2434,861,2431,2556,2567,360,367,775,587,1227],[1073,1598,175,1068],[1636,98,1149],[672,594,593,848,847,165,2489,176,2569,177,1332,179,1135,533,929,937,26,66,889,77,2570,892,1832,86,883,884,40],[1623,2526,1168],[2572,893,894,2571],[672,594,593,1334,848,847,2572,2573,2516,1134,1174,533,234,940,1305,225],[939,1909,1134,2483,1834,877,17,1066,1070,15,16,1168],[672,594,593,1334,848,847,2572,2574,134,1072,136,1134,1174,533,234,940,1305,225],[2434,861,2431,2433,848,847,846,1268,1227,593,594,595,672,673,2576,939,2575,533,351],[2434,861,2431,2433,848,847,846,2577,345,346,336,2531,587,1227],[848,847,846,2434,861,2431,2557,770,771,961,376,262,602],[2434,1456,601,268,264,530],[1551,1793,1066,1065,33,167,1072],[2572,597,846,1134,361,2483,2516,684,1834,893,1034,1836,2581,875,2546,1934,1168],[523,520,272],[1134,2582,134,136,1072],[2555,2434,861,2431,2433,2568,2578,848,847,846,2579,2580,597,598,599,2583,361,2483,684,1834,2584,1973],[2572,1134,2516,893,894,2559,176,1135,179,1332,177,1073,1615,175,169,1068],[779,980,263,1900],[1134,2586,134,136,1072],[2555,2434,861,2431,2433,847,846,2568,2578,2585,1227,593,595,587,2587,1134,2483,1834,2588,877,17,1066,1070,15,16,1168],[848,847,2434,861,2431,1268,336,340,790],[847,2434,861,2590,756,761,763,357],[838,858],[2592,853],[2592,855,841,845,857],[840,2594],[2595,2593,2592,854],[2595,2596,2592,2593,2434],[841,845,856,857],[2597,2592,2593,2598,2595,2596,861,2431,2433,843,860,928,844,1247,1227,452,593,587,453,1891],[879,878,134,1072,136,1175,1174,135,1171,31,201,883],[1595,23],[31,201,883],[2601,1169,2602,899,127,893,894,2489],[2597,2592,2593,2598,2595,2596,247,246,244,843,860,1045,1038,1017,928,879,878,844,1227,593,587,2572,1881,671,540,2054,2600,2603,900,2516,893,894,165,2569,883,1832,2037,892,98],[2598,2595,2592,2597,2596,2593,861,2431,843,860,1045,844,598,584,1268,771],[2601,2602,1169,1171,899,202,127,1069,893,200,1573,1072],[879,2572,878,2054,2312,883,1941,2606,900,2516,69,893,2033,1831,23,1169,895,24,67,1070,1152,25],[2593,2596,2597,2598,2595,2592,861,2431,2433,244,246,2599,2604,843,860,1045,1038,1017,928,879,878,844,2572,2605,536,539,2054,671,1383,2607,134,1072,136,900,2601,2602,1171,135,1168,2454],[878,1834,879,126,63,1068,1094,1835,1066,1065,25],[74,878,1834,1187,1185,79,202,1345,1069,90,200,1036],[878,2312,1834,879,2054,900,883,2601,2602,1941,899,1546,66,68,2609,1099,67,1094,1831,881,2610,177,1073,1615,200,89,1036,1345,90],[23,190,168,1048],[878,2312,1360,1276,1834,879,2611,141,1623,2526,1069,1125,216,1061,202,1188,2612,1099,2609,887,1129,89],[2613,878,2312,2054,883,1941,69,879,66,2516,1834,1099,67,1094,1831,881,75,1131,2602,899,1546,68,1345,2610,90,177,1036,1073,200],[2613,878,2312,1834,2054,883,1941,69,2614,2601,23,1131,2033,881,85,890,75],[1360,1276,879,878,2312,2613,2516,2615,1623,2526,1099,1125,216,2612],[136,879,134,878,1834,884,2029,1836,1129,1122,89],[1832,33,1122,1070,1836],[879,134,1072,136,878,1834,2054,900,2601,2602,2618,884,2617,1836,1099,1122,2609,89,1129],[2598,2595,2592,2597,2596,2593,861,2431,2433,878,1834,843,860,1045,1038,1017,928,879,844,1360,244,245,246,2599,2604,2608,1456,538,537,534,1268,771,2616,134,1072,2619,141,132,1073,1061,216,2618,884,883,40],[538,537,534,401],[2597,2596,2593,653,772,774,398],[2598,2595,2592,2597,2596,2593,2620,861,2431,2433,843,860,1045,1038,1017,928,844,1247,1214,1192,2621,2622,539,535,399,575,774],[2312,1834,38,2602,883,1171,1546,2188,202,88,85,1072,1153,89],[878,2312,1834,879,1171,1546,202,88,883,2014,39,882,126,893,74,1575,167,1152,1072,89],[893,894,168,2559],[128,63,69,1152],[878,2624,1178,2625,2312,1834,879,900,2626,126,128,1176,23,882,1835,39,883,202,2472,2627,887,1120,2188,1836,884],[879,878,2624,1178,2628,2526,142,1168],[2597,2596,2593,878,1834,1045,879,671,653,455,776,780,2629,134,1072,136,1175,135,1171,31,884,2029,1836,1120,2526,2600,1174,38],[1178,900,979,1529,27,878,47,2307,879,31,2491,126,128,882,1176,1835,39,168,883,1084,199,202,205,989,902,217,1475,221,1072,2188,1150,890,78],[202,32,39,883],[883,884,40],[979,1529,27,879,1178,2631,1171,202,2632,882,126,893,894,167,175,1072,1073,2633,2514,33,885],[893,894,2489,176],[199,1275,1072,1036,884,169,90,1836,1084,992,205,227,1472,1073,230]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk10 : checkLearnList db 2537 learnChunk10 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk11 : List (List Nat) := [[979,1529,27,2307,1352,878,1834,879,2634,38,225,2602,1171,899,2635,126,129,127,882,1169,1835,32,51,2632,176,883,903,199,989,220,1527,106,934,2636,2188,200,1073,885,1773,1837,98,999,1309,1155,184,59,169,941],[879,878,2637,2526,1168,1167,142,1178,38,2602],[879,134,1072,136,878,2600,1174,38],[879,878,134,1072,136,1175,135,1171,31,2639,141,132,1073,2633],[2592,2598,2595,2597,2596,2593,861,2431,2433,843,860,2620,2623,1227,2630,2640,1045,1038,1017,928,844,540,589,562,800,776,2638],[1072,884,1836,1150,2041,89],[2054,1834,900,1178,128,1176,23,882,1835,2632,1171,31,883,2642,200,1073,885,1837,2041,1131,1150,98],[2640,879,878,2054,2475,126,125,2643,2602,1171,899,127,1169,23,176,182,882,2632,903,128,184,1279],[2640,879,878,2526,1168,1167,142,1178,38,2602],[2596,2595,2597,2598,2592,2593,861,2431,843,860,1227,456,2645,1045,1038,1017,928,844,644,670,673,2644,2241,609,1867,751],[2598,2597,2596,2593,2595,2592,861,2431,843,860,1045,1038,778,980,248,684],[2593,2597,2592,2598,2595,2596,2646,861,2431,843,860,1227,456,2630,928,2647,564,655,736,1903],[202,2632,883,1551,882,126,893,894,167,175,1072,885,33],[878,2645,2054,2640,879,1178,2649,1171,2626,126,2643],[893,894,2559,176],[128,63,79,1129],[2593,2596,2592,2598,2595,2597,861,2431,2433,2623,843,860,1227,2645,2640,2620,878,1834,879,2641,2054,2648,2650,2602,1171,899,2649,2651,126,127,1169,23,176,882,903,1835,32,883,2652,891,1149,85,98,890,1615,169],[2596,2597,2598,2595,2592,2593,861,2431,843,860,1227,591,588,1045,1038,1017,928,673,751,1867],[2593,2597,2592,2598,2595,2596,861,2431,2433,843,860,928,844,2620,2623,1227,2653,1329,452,453,454,591,2654,1886,1884,1433],[2596,2597,2598,2595,2592,2593,861,2431,843,860,1227,1045,1038,1017,928,561,564,648,1866],[2598,2595,2597,2596,2592,2593,861,2431,2433,843,860,1227,2655,1045,1038,1017,928,844,2656,791,588,589,591,540,1865,384],[2598,2595,2592,2597,2596,2593,861,2431,2433,843,860,1227,2655,1045,2657,828,767,558],[39,1066,1065,1837,167,2127,884],[884,1036,1836,170,1149,1348,177,1598],[878,2312,1834,879,900,1178,2516,226,893,2491,894,1171,1546,174,74,88,2660,167,86,970],[155,129,1349],[2489,180,1083],[878,2312,1275,1352,879,2661,38,2601,2635,1169,1176,2516,127,1175,1125,201,2662,1111,2663,881,24,25,884,885,212,230,1162],[879,878,2312,2664,141,1623,1069,1168,1175,143,2454,2516,2601,23,893,1043,2659,881,1598,178,1348],[1833,1606,40,884],[75,175,76,1773],[878,23,1171,2307,174,1275,1834,1122,88,90,1149,74,1083,2667,1068,79,196,1345,1302,107,47,189,1500,1318,49],[879,134,1171,1036,135,202,895,904,177,2666,2668,1836,98,884,892,1832],[1149,890,88],[31,2307,174,136,1834,135,202,895,904,23,168,177,957,1083,191,2670,75,2667,892,1068,64,79,196,1302,47,189,973,1318,1528,139,49,92,1354,1356,162],[175,186,1367],[31,2307,174,1834,23,168,957,1083,902,195,177,1157,199,1358,941,189,49,2672,1068,1065,196,1835,1302,1500,79,107,970],[1836,31,2307,174,1834,2673,1169,1176,2489,177,24,1157,957,199,195,1358,941,2672,49,1065,1835,1150,1500,85,107,1156,970,79],[879,2307,2665,134,1360,1275,878,900,1178,2516,136,226,894,2669,31,216,884,1836,2674,202,2671,904,40],[2307,174,1834,175,2667,2672,885,890,1528,1837,92,1302,1356,47,59,1318],[878,2675,2601,1176,1169,38,879,2307,2665,134,1834,894,895,174,2489,177,135,1083,1171,196,31,201,884,904,1836,2218,24,136,957,195,2676,1015,178,1039,1837,1302,47,973,139,217,1357],[879,2307,2665,134,878,1834,2675,2601,1169,2677,2516,127,1175,135,1171,31,884,2029,1836,1120],[2598,2595,2592,2597,2596,2593,861,2431,2433,843,860,1227,2655,1045,1038,1017,928,879,844,2658,593,587,559,540,794,766,2307,2665,2678,1623,1168,1175,143,2463],[888,892,64],[135,202,895,1157,23,177,2680,2570,75],[1157,2680,177,97,75,1149],[75,79,1131],[894,133,879,134,878,1834,1178,2681,1171,31,207,884,1836,2682,199,165,1391,178,1348,2683,890,64,85,888],[894,878,2684,2601,1169,895,177,135,904,1171,201],[133,136,209,1175,1279,135,207,1171],[879,133,2686,2685,2516,1175,1505,135,243,1171,1279,207],[177,165,878,1834,1036,170,1348,2683,2660,2570,88,892],[177,1068,1065,2683,1835,2570,1149,888,68],[165,878,1834,2689,167,2688,1832,2037,892,98],[2690,1598,1068,1348,167,170,1036],[878,893,2491,894,2635,2489,1171,899,23,2691],[878,1174,2601,1015,1169,1175,1934,1068,2054,1834,879,2489,177,178,890,904,1039,89,25,1129,2022,66,970],[1275,1352,878,1834,879,2054,2687,2692,126,2516,1068,1175,1505,1174,2652,243,2601,1169,127,1167,31,201,207,1279,147,125,2693,881,24,25,884,885,212,230,1162],[2593,2596,2597,2598,2595,2592,861,2431,843,860,1227,455,1038,879,592,559,694,676,2416,1351,2694,141,1623,1069,1168,1175,143,2454,2516,2463,893,168,1171,202,904,169,1068,1348,167,170,1036],[2682,2680,904,98],[894,135,1175,895,136,176,1178,202,2696],[2597,2598,2595,2592,2593,1045,1038,1017,928,843,861,2431,694,953,987,1865],[134,2697,1064],[1178,1352,878,1834,885,1043,1837,59,1131,1502,97,99,106,1345],[165,75,74,892],[878,49,2307,1178,226,174,1275,1834,2700,175,2493,1835,1500,970,107],[106,107,1503],[878,2054,1352,1275,2703,2307,879,894,2699,174,893,2491,2635,2489,2701,1171,1178,23,2474,226,943,2702,1836,1062,884,1835,167,970],[23,1576],[128,125,184,1279],[878,879,1168,1552,1167,31,1834,1836,24,880,170,1504,943,73,49,1129,1500,119],[1352,1275,2703,2307,878,1834,879,2704,2473,126,1168,1063,2493,1552,15,1835,1167,31,2705,1176,1015,2652,128,1505,1174,225,934,2706,949,2707,1032,170,90,890],[1552,1168,1175,143,2463],[878,1834,1833,97,99,885,1837,33,1345,884,1836],[1131,892,89],[879,141,140,878,1834,1178,1043,142,226,202,1175,895,1157,1596,2711,1833,97,99,2710,885,932,167,1837,182,1063,970,1345,78],[879,2708,2709,893,141,2307,140,1352,1275,2703,1390,878,1834,1171,899,143,2712,38,235,1787,885,1773,923,1837,161,1129,999,1367,17,152,1506,162,144,1359,1444,1502,163,116,1752,1002,1841,58,1508,218,1104,88,85,1500,1157,49,209,944],[879,2708,2709,141,2307,140,1352,1275,2703,1390,878,1834,893,2713,2705,1176,895,169,142,1178,38,201,235,225,1787,885,1773,1157,934,923,1837,143,98,99,157,1129,1155,1507,90,163,1504],[2598,2595,2592,2597,2596,2593,2695,861,2431,843,860,1227,455,878,1834,1045,879,2656,2698,588,793,2708,141,2714,2473,1168,142,1563,1178,128,38,1787,885,1129,1837],[2598,2595,2592,2597,2596,2593,861,2431,843,860,1227,1045,1038,676,765,588],[894,2416,199,878,1834,879,2686,1188,904,135,177,227,895,1187,991,176,1836,1178,2683,1149,994,97,66,888],[2307,199,878,1834,175,2667,885,1043,1837,1131,97,99,1515,209,904,177,98,1149],[1187,1149,2683],[878,1834,996,1837,1131,1515,999,99,95,1043],[2307,2416,199,878,1834,1178,2718,2720,209,904,177,227,1169,991,23,1836,882,2719,1835],[878,2054,2307,2416,199,894,2717,893,2721,176,1169,1176,177,169,904],[2722,878,2054,2307,2416,199,900,2721,128,2343,901,1176,123,168,1167],[123,2686,901,904,176,177,1169],[2307,199,878,1834,879,176,1169,1176,177,2652,128,904,169,209,890,89,1129,999,66],[128,2343,1176,1167,168],[2307,2416,199,1275,878,1834,879,2054,2722,126,2723,2724,2725,1165,901,230,166,885,1837,2726,1175,1129,66,63,67,999,970,209,208,1188],[2307,199,1178,2720,142,209,1168,904,143],[2303,2463,1168,143],[2727,879,878,2416,2728,38,1787,1834,141,885,1837,1129,2729,893,2307,140,923,225,199,1275,143,227,1168,1167,991,1435,142,157,31,168,1836,236,1169,994,974,177,107,173,1165,1511,229,144,1509,1347,193],[1352,106,878,1834,76,80,882,1835,1501,218,52,1512,1341,193],[2727,879,878,2416,2728,38,1787,1834,141,885,1837,1129,2729,17,2307,140,225,932,199,1275,1352,893,166,2730,1189,904,142,169,209,895,1187,1478,999,23,176,168,58,106,107,1165,1171,229,2731,1499,193,172,1512],[2596,2597,2598,2595,2592,2593,861,2431,2433,843,860,1227,2655,878,1834,1045,1038,1017,928,879,2679,455,2695,2715,2716,561,564,711,1865,2416,2307,199,2727,141,2728,38,1787,885,1837,1129,2729,2732,2725,2726,901],[2598,2595,2596,558,564,1875],[2598,2595,2597,2596,2592,2593,861,2431,843,860,1227,1045,1038,1017,928,809,588,591,1865,1866,1433],[2593,2597,2592,2598,2595,2596,861,2431,2433,843,860,1227,2733,454,453,452,2655,928,2734,2735,595,587,1875]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk11 : checkLearnList db 2637 learnChunk11 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk12 : List (List Nat) := [[2596,2597,2598,2595,2592,2593,2655,861,2431,2433,843,860,1045,1038,1017,928,844,1227,2733,2736,1436,587,588,591,1865,1866,1433],[2598,2597,2596,2593,2595,2592,844,861,2431,843,860,1247,1045,1038,819,759,826,574,1433,398,711],[172,168,1420,1171,218],[879,141,878,1834,1787,885,1129,1837],[878,1168,2454,23,143,893,132,2463,901,178,2740,14,39,1009],[879,878,141,1623,1069,1168,2454,2601,23,1043,2739,2741,124,126,881,882,39],[878,1462,2742,2054,885,1836,1420,218,1171,31,1360,216,1053,1839,1188,1150,89,1461,59,46,1394,58,2307,881,174,1834,879,1081,162,1129,66,1773,999,1278,243,151,1344,1161,56,101,1517],[878,2601,1169,1462,2742,2054,1834,879,172,1420,218,1188,1171,169,31,201,1068,167,884,1836,24,881,2022,175,1150,89,2743,2303,2029,1129],[1462,2742,878,1834,879,2601,895,2744,893,134,2303,135,1188,1171,31,2029,884,888,1129,1836,2089,1636,89,1150],[1462,2742,2745,900,878,2054,172,2739,1420,1169,895,218,2303,1188,2312,169,1068,167,884,24,881,2022,165,175,2743],[881,2689,177,2667,2670,2570,68,888],[878,1462,2742,2054,1834,2745,900,2746,893,2303,136,1168,895,1188,23,2747,1189,904,202],[1934,878,900,2601,1015,1068,2054,1834,879,901,177,178,1189,904,1039,226,89,25,1129,2022,66,970],[2592,2598,2595,2597,2596,2593,861,2431,2433,2655,2737,2738,844,843,860,1247,878,1834,1045,1038,1017,928,879,584,568,539,823,1462,2307,2742,2748,126,2516,1068,900,2652,2601,225,1169,2706,127,1168,2744,890,2749,201,1171,899,135],[2598,2597,2596,2593,2595,2592,861,2431,2433,844,843,860,2737,1247,2655,1045,1038,2738,2750,763,756,1433,251,677],[2592,2598,2595,2597,2596,2593,861,2431,2433,844,843,860,2737,1247,2655,1045,1038,1017,928,2751,761,536,824,584],[2592,2598,2595,2597,2596,2593,2737,861,2431,2433,844,2752,1268,843,860,1247,2655,1045,1038,1017,928,381,539,598,575,399,789],[2593,2596,2597,2598,2595,2592,861,2431,2433,844,843,860,2737,1247,1045,1038,1017,928,2752,1268,2753,536,535,386],[2598,2595,2592,2597,2596,2593,861,2431,2433,843,860,1045,1038,1017,928,844,2655,2737,1247,2754,538,537,534,2621,407,392,823],[2593,2596,2598,2597,2595,2592,2755,861,2431,2433,1038,843,251,252,709],[177,904,169,1068,167,175,884,885,1836,24,1837,2022,1152,74,76,993],[2416,166,2757,881,967,24,991,884,227,167,904,1068,169],[166,199,165,967],[2416,2759,2054,1169,895,2758,31,2312,1171,135],[1171,1275,878,1834,2312,1546,74,88,963,93,1053,1839,46,1518,1394,107,119,970,167,884,1036,1836,90,1345],[1275,878,1834,885,1043,1837,1131,1636,98,99,1122,1345,64,107,1513],[878,2054,2416,1834,879,166,2759,2760,2601,23,168,900,881,1171,208,2761,136,904,177,1187,2683,2762,175,882,1835,970,66,95,888],[133,2303,135,1188,1171,209,207,1279],[2763,893,878,2416,2764,895,2601,900,136,904,133,879,134,2054,1360,1275,1834,31,207,216,884,1053,1836,1839,46,1518,1394,107,119,994,934,1131,227,99,1391],[2763,893,878,2416,2764,895,2601,900,136,1188,2054,23,881,879,134,1275,1834,904,2765,1036,2762,175,230,882,1392,1835,32,884,1836,1122,64,90,888,1513,95,119,1345],[1518,1222,119],[878,2054,2416,1360,1275,1834,879,2763,893,134,2764,895,2601,23,900,881,136,1188,2766,199,202,958,1069,175,230,882,1392,1835,32,884,1836,55,2767,1839,1047,216,1122,85,64,888],[2416,1360,1275,878,1834,879,2054,2768,126,2516,1068,900,2652,2601,1169,127,1168,2764,2312,899,207,216,201,2706,1053,2758,1839,46,901,1518,1394,177,107,119,904,1129,209,67,1279,970,147],[169,74,88,89,1152],[878,1168,2454,23,1834,2759,168,904,1171,169,1068,167,1036,170,2770,1122,1836,884,2217,32,1009],[1131,1129,65],[1069,1066,885,39],[2593,2596,2598,2597,2595,2592,2755,861,2431,2433,878,1834,1038,879,843,569,707,709,2416,2769,141,1623,1168,143,2454,2601,2773,1837,2772,2516,2729,2771,893],[2592,2598,2595,2597,2596,2593,861,2431,2433,844,843,860,1247,1045,2756,823,2774,763],[2593,2596,2597,2598,2595,2592,861,2431,2433,1045,844,843,860,1247,819,826,966,2755,1038,1017,611,709,400],[107,230,101,1773],[1152,1278,78],[1189,904,169,2778,97,67,888],[1390,235,2307,225,878,2312,2054,1275,1834,879,1054,1839,46,1518,1394,1841,107,119,2777,1393,1161,151,1427,2779,227,1494,232,885,1773,1583,98,1002,1278,163,67,1129],[878,1834,2780,165,201,1546,74,85,891],[878,1834,1131,900,2312,1275,879,1189,904,97,169,1152,74,78,887,1830,66,1345,99,1043,230,1393,1161,237,151,1492,1427,1841,163,1002],[878,1834,879,1154,97,1345,1152,66,74,887],[1275,878,1834,879,66,107,1513],[878,1834,2783,169,1188,2784,1345,67,88,887],[169,209,1152,74,80,992,1015,167],[1830,70,1002,1518,1841],[2781,2720,900,149,878,2312,2307,1275,1834,879,1131,2782,177,227,98,2785,99,1043,230,1393,1161,232,151,1520,1427,163,2787,923,1664,161],[2781,2720,900,149,878,2054,2307,1275,2788,1837,69,885,888,923,887,230,89,1393,904,232,227,98,1520,1664,161],[1836,78,98,884,1152,1189,167,184,226,970],[878,2312,2307,1834,879,1169,895,2781,900,2720,2789,199,165,1941,66,67,69,1131,85,2790,2785,99,1043,200,1064,992,202,227,1189],[878,1834,2705,1546,1171,88,2312,2054,1390,1275,879,235,176,1054,891,1839,46,98,1518,1394,107,2777,119,1278,1161,151],[2720,878,1834,1131,1152,98,184,964,191,1463,99,2784,1345],[878,1834,2705,1546,1171,88,1125,2054,2307,1275,904,227,2792,900,2720,149,2793,1837,69,885,923,230,161,1393,1520,232],[878,1834,2791,2705,1171,1546,2770,74,2794,165,85,891],[1064,1062,884,32],[878,2054,2307,1275,1834,879,2795,134,1552,1064,1168,895,2705,1036,2796,1836,1122,64,2770,88,90,888,2784,1513,934,1345,2777,225,1837,1393,900,2720,885,149,232,923,161,85,1520,904,227],[878,1834,879,2797,893,134,1552,2796,895,1836,23,2705,1122,880,1832],[879,2798,126,2493,1835,2473,1168,1552,1063,2789,2781,1941,900,2627],[66,86,887],[177,174,1189,970,226],[2307,879,878,2798,2473,126,1168,1063,2493,1552,1835,2312,899,2799,880,1831,24,884,2800,2801,901,201,1941,900,2627],[893,1834,1189,904,142,895,2705,1171,1546,2770],[143,65,98,1664],[879,141,878,143,1168,899,142,2705,1169,177,1154,2804,891,79,998,74,66,887],[878,893,2805,1189,2803,142,202,895,1171,2705],[2802,878,1834,879,2806,124,2473,1168,142,1563,1189,2652,2804,891],[878,1834,879,2802,2807,134,132,1552,2729,2796,1168,2740,1836,143,2454,1833,38,904,2705,1131,1122,89],[2592,2598,2595,2597,2596,2593,861,2431,2433,844,843,860,1247,1045,1038,1017,928,2775,819,759,826,2776,578,2808,539],[2593,2597,2598,2596,2595,2592,2755,861,2431,2433,1038,928,843,244,245,246,247,1877,682,738],[2592,2593,879,878,2312,2054,883,1941,66,656,741,1045,1038,1017,928,1189,1073,1615,2625,200,169,2602,884,1187,900,1836,69,2041,993,1867,2241,166,183,992],[165,74,85,891],[2592,2593,1045,1038,1017,928,993,1867,2241,166,183,992],[879,878,2312,2054,883,1941,66,656,741,1834,893,165,2811,2812,1546,2602,168,900,1169,69,1131,98,2813,895,2785,200,99,1043],[1189,1615,2625,89,2041],[878,2312,2054,883,1941,63,85,891,2815,177,1187,1169,128,176,900],[878,2312,1834,2054,883,1941,2814,2816,1546,2602,900,2343,2627,1168,67],[1834,38,40,1131,1070,1837],[878,1834,879,2817,141,2526,1073,899,2804,2818,885,2602,1837,1131],[1072,136,1834,2054,900,2602,2618,884,883,1836,1122,64,85,888],[878,1834,879,2819,134,1072,2820,141,132,1073,2633,31,2618],[66,95,888],[21,167,882],[879,878,126,127,882,1169,23],[878,2054,879,1832,31,1171,1167,32,2824,893,21,2823,882,1072,1575,33,1187,885,2324,2813,2822],[200,2822,884,993,1836],[885,1837,1275,878,1834,879,2602,207,1043,1131,99,934,66,107,1273],[1280,1277,158],[882,1835,1276,1275,878,1834,879,991,994,55,66,107,1222,886,1273,1839,80,1049,1015,190],[878,2054,2416,883,199,978,1275,1834,879,893,165,2812,166,2826,1073,885,1837,1583,2827,1171,1167,202,1154,1575,25,882,955,1835,2543,98,2829,148,914,52,2828,1281,236,1043,99,1345,66,107,1273],[85,888,2054,2602,2041,900,69],[879,126,878,1834,85,888,66,63,2831,1171,1167,208,88,127,970,1094,1187,182,2706],[2416,578,741,878,1834,879,2054,2825,883,2830,126,2832,2826,885,2827,1837,1171,1167,208,127,2343,2824,1187,1169,1129,1835,2652,66,970,182,2706],[2416,879,878,2833,141,2526,1073,899,2827,1833,2818],[2593,2596,2598,2597,2595,2592,2809,861,2431,2433,844,843,860,1247,2810,1214,2755,1045,1038,1017,928,879,878,2821,539,578,713,2416,2834,134,133,2764,1072,1168,1280,2454,136,209,2526,2546,900,1279,2054,2400,225,1171,914,218,1271,56,1070,884,33],[2595,2592,2596,2593,2597,2598,861,2431,2433,844,843,860,1247,2755,1045,1017,2809,2810,1214,2835,774,966,248,603]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk12 : checkLearnList db 2737 learnChunk12 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk13 : List (List Nat) := [[2592,2598,2595,2597,2596,2593,861,2431,2433,844,843,860,1247,1045,827,824,2756],[2597,2596,2593,1045,244,775,829,570],[2188,2812,884,893,1836,2343,1168,1664,67,2627],[879,66,2307,199,976,1275,878,1834,893,165,168,173,1169,895,67,1094,1831,78,1345,80,1015,167,884,992,227,183,1073,956,230,55,1159,1222,70],[2343,2627,1168,67],[878,2624,900,2312,1834,883,2839,887,69,2841,1546,2840],[893,168,74,895,886,1094,67],[2014,126,128,2343,2841,882,1187,1664,1075,1835,39,78,107,2801,1154],[879,1275,2307,878,2624,900,2842,2844,893,2014,1833,2312,1834,2843,168,887,1169,895,66,69,67,999,998,2209,1094,230,882,78,1161,167,1345,70,1072,884,2633,1220,209,2786,55,976,183,173,956],[893,878,1834,1171,2625,1546,88,74,1153,886,69],[2307,1275,878,1834,879,2312,2624,900,2842,1833,2844,2846,2843,2845,887,69,2840],[878,1834,879,2847,134,1072,136,900,38,2602,1171,2618,135,884,1836,1122,64,88,1092],[141,1787,1773,1075,107],[879,141,1073,1275,878,2312,2804,2849,40,1070,884,1837,2800,998],[2598,2595,2592,2597,2596,2593,861,2431,2433,844,843,860,1247,1045,1038,1017,928,879,878,2836,536,535,2837,2838,1214,830,772,2848,141,2526,1073,1168,2850,134,132,135,2633,1171,31],[1830,1841,1055,1343,235,101,900,1131,69],[1841,1830,1002,73,1388,72,2852,201,2041,900,69],[1493,1841,1941,888,1055,101,102,235,1388,900,2516,895,1934,1002,1343,163,1497,117,160,1664],[1390,1493,1841,878,2312,2054,1360,1834,879,2705,216,2854,1830,2853,1002,73,1388,72,2852,201,900,2516,69,163,893,895,1497,165,67,117,881,1155,1831,169,1152],[1841,1830,1002,73,1388,93,72,2852],[2593,2596,2598,2597,2595,2592,861,2431,2433,878,2054,731,1275,2755,1834,1038,879,843,1493,383,2312,107,692,1390,2855,1171,1125,1546,88,2473,893,2812,74,2770,1157,2856,1108,888,152,101,98,1389,119,1152,1345,90,1036,1611,167,881,1063,23,2854,93,963,184,183,1490],[2593,2596,2598,2597,2595,2592,861,2431,2433,844,2851,1268,843,860,1247,2755,1045,1038,1017,928,690,539,600],[2593,2596,2592,2598,2595,2597,2755,861,2431,2433,1038,731,843,383,692,878,1834,879,2857,141,1623,2773,1168,2454,1837,143,2473,2601,2705,1131,893,1171,1546,85,2770,1157],[2593,2596,2598,2597,2595,2592,861,2431,2433,844,2851,1268,1275,843,860,1247,2755,878,1834,1038,879,731,2858,1493,383,107,692,2859,134,1552,1064,2796,1168,2454,1836,2705,1122,1036,88,90,1345,1837,119,2773,1389,230],[2592,2593,1045,1038,1017,928,652,649,1864],[2596,2598,2595,2597,2592,2593,2860,861,2431,2433,844,2851,1268,843,860,1247,1045,1038,1017,928,734,2861,539,578,581,1865],[2598,2597,2596,2593,2595,2592,861,2431,2433,844,2851,1268,843,860,1247,2755,1045,1038,2860,2862,789,987,380,693],[2593,2596,2597,2598,2595,2592,861,2431,2433,844,2851,1268,2863,1192,753],[2598,2597,2596,2593,2595,2592,861,2431,2433,844,843,860,1247,1038,928,1045,1017,2864,536,2851,1268,2755,570,600,790,692,987],[2598,2595,2597,2596,2592,2593,861,2431,2433,844,843,860,1247,1038,928,1045,1017,2864,535,536,2851,1268,2865,787,578,581,652,1866],[878,2312,1276,1360,216,2612,879,2572,1834,2602,900,2516,893,2843,895,2033,887,67,1831,1094],[878,2312,879,2572,1360,1276,1834,216,2612,2867,1833,38,2014,900,2516,893,2843,895,2659,887,67,69,1153],[879,2572,878,883,2606,2812,900,893,2516],[879,2572,878,1834,2312,2868,1546,2869,1833,38,900,2516,2846],[2593,2596,2597,2598,2595,2592,861,2431,2433,844,843,860,1247,1045,1038,1017,928,879,878,2851,1268,2864,536,535,2866,1192,2572,2870,134,1072,136,900,38,2601,2602,1171,135,1168,2454],[2592,2598,2595,2597,2596,2593,861,2431,2433,844,2755,843,860,2871,1190,1268,1247,1045,819,823,2756],[2596,2593,2597,2598,2595,2592,2755,861,2431,2433,843,860,1045,1038,1017,928,844,1247,2871,1190,534,1268,2872,2810,1214],[2598,2597,2595,2596,2592,2593,2755,861,2431,2433,843,860,2873,1340,1227,1045,1460,251,560,810,1361,455],[2593,2597,2592,2598,2595,2596,2755,861,2431,2433,843,860,2873,1340,1227,1038,928,455,456,452,1882,707,946,253,1902],[2592,2597,2593,2598,2595,2596,2755,861,2431,2433,843,860,2873,1340,1227,1045,928,2874,2875,828,809,453,454,1882,1871,1894,2416,2241,2307,174,166,199,901],[2597,2595,2596,2592,2593,843,860,245,1460],[2598,2595,2596,928,455,456,1882,980,250,1893],[2592,2597,2593,2598,2595,2596,2755,861,2431,2433,843,860,2873,1340,1227,1045,928,844,2876,2877,1329,2878,831,980,249,1872],[2598,2595,2592,2597,2596,2593,2755,861,2431,2433,843,860,2873,1340,844,2879,1436,1227,1045,928,2470,1460,455,251,560,794],[125,2416,878,1834,879,31,207,884,2706,1836,1187,1176,183,2400,994,66,2822,888,932,1043,99],[1187,1169,2706,182],[1352,2416,166,1164,212,893,2882,127,1168,899,207,2881,2706,1563],[2598,2595,2596,456,455,878,1834,928,879,729,1893,1892,2241,2416,2883,2686,133,2764,1188,1168,1175,2454,208,2729,2343,182,969,894,1835,176,174,972,1391,66,888,932,99],[2598,2597,2596,2593,2595,2592,2880,2755,861,2431,2433,843,860,2873,1340,844,2879,1436,1227,1045,1038,455,2884,793,693,987],[879,2307,2241,174,894,126,878,2312,1275,1165,230,2726,168,1175,1174,1169,1176,1015,38,127,1926,170,885,882,1837,1835,15,2254,1032,66,1836,1664],[2241,2307,174,894,125,878,2312,1165,1275,1352,1834,2886,1164,901,212,201,199,884,1178,1174,1836,2218,2288,226,2343,1664,909,2777,969,1168,67,53,1492],[2307,2241,174,878,1834,879,894,125,2887,1171,1125,1546,127,88,1187,1169,184,182,996,1837,2254,66,2800,932,1036,90],[2312,893,168,1176,895,184,142,996,1189,1178,1837,143,2804,38,998,1787,2800,1664,884,1836],[38,2288,1178],[1169,1176,127,184,1664,999,1836,2800,884],[2312,2307,174,2889,2891,168,2400,901,1178,142,202,1168,2471],[1275,2307,2241,174,1165,230,878,2890,885,1837,1834,879,2888,140,1787,887,2892,1171,1125,88,143,2254,1189,2800,142,1036,2454,90,182,932],[1178,1174,202,136,1188],[894,123,901,2894,201,1171,135,1168,1175,2343],[2895,132,2729,901,1175,135,142,1188,1186,169],[2596,2597,2598,2595,2592,2593,2879,2755,861,2431,2433,843,860,2873,1340,1045,844,1436,2880,2885,833,987,2307,791,1227,1038,1017,928,649,1866,2241,174,2893,2896],[2598,2597,2596,2593,2595,2592,2755,861,2431,2433,843,860,2873,1340,844,2879,1436,1227,1045,1038,1017,928,2880,2885,791,833,987,2897,540,714,565],[2593,2592,2597,2598,2595,2596,861,2431,2433,2755,2873,2898,2877,2879,843,860,1340,1227,1017,928,844,455,456,727,608,249,250,1892],[2595,2592,2598,2597,2596,2593,2899,861,2431,2433,2755,2873,2898,2877,843,860,1340,844,2879,1436,1227,1045,1017,674,645,607,800,249],[2598,2595,2596,728,567,1888],[2592,2595,2593,2596,2597,2598,2433,843,844,928,1017,1038,1045,860,2755,2873,1227,1340,2879,1436,2898,2877,2899,2900,540,2901,800,987,248,696],[177,175,904,1068,169],[1134,999,149,2307,2483,1834,96,225,998,1132,926,34,41,2903,881,1831,24,29,884,909,167,209,970,1188,208],[1134,999,149,1533,2307,177,180,2903,1189,904,1112,2773,998,226,209,33,213,1833,909,2796,53,60,1284,1524,157,56,915],[1831,21,24,29,884,909,167,209,970,1188,208],[1833,44,53,1521,1066,60],[1126,1134,2343,168,895,2483,87,887,1830,69,1834,877,66,68,1123,2539,2905,999,149,67,2307,2904,1135,2906,1052,881,957,1839,1833,41,195,998,926,1451,207,157,917,2907,909,37,1112,237,232,1189,1378,227],[1126,1134,2343,893,1372,2483,1834,87,168,887,1169,1830,68,69,877,1123,66,171,999,1398,2908,183,184,1378,1068,188],[1126,1134,2343,893,165,2483,1834,1830,877,66,69,2909,1127,171,1372,1169,895,1398,2905],[2307,174,165,1134,69,2483,1834,1830,877,66,999,149,1533,1126,68,2343,177,2903,1189,904,2773,998,226,209,33,97,970,909,167,187,53,60,2796,1284,1524,24,220,56,1480,1342,223,72,160,1385],[2483,1834,1830,877,66,1134,69,1126,68,2343,893,2909,1127,171,1171,2307,1372,165,174,2910,77,2911,1187,1063,169,175,904,1069,2773,998,227,226,25,97,1368,1363,73,1841,1000],[1134,149,909,209,904,227,40,1378,884,232,213,1112],[1134,999,149,1533,2307,2906,1052,881,957,1839,1833,195,2907,998,1451,157,917,2913,37,32,1112,1062,237,40,1189],[2912,1134,69,2483,1834,1830,877,66,999,1126,68,2343,893,2909,1127,171,1171,1372,895,1398,67,2914,183,184,1378,1068,188],[2307,1069,998,226,1833,970,881,167,24,2796],[21,24,1062,884,53,167,909,970,208],[2483,77,1134,999,149,1533,2307,1834,2916,2917,1052,881,957,1839,1833,191,2907,1132,2913,41,32,1438,1062,33,40,904],[999,1533,2307,1835,1066,1062,24,1052,881,1636,1839,40,998,2907,904,2913,33],[2912,1134,69,2483,1834,1830,877,66,999,149,1126,68,2909,1127,1171,2343,893,1372,2915,2919,2918,166,184,182,1068,926,167,34,2796,909,24,1052,881,1839,2907],[2912,1134,69,2483,1834,1830,877,66,999,149,1533,1126,68,2343,893,2909,1127,171,2307,2920,1187,1063,184,169,167,187,904,2796,227,40,1378,881,188,25,1523,2773,229,232,1522],[2909,1127,2483,1134,69,2921,203,1135,1132,96],[1134,999,1451,149,157,923],[887,1832,149,209,923,909,157,53,1284],[2307,174,1934,888,1833,887,1832,1941,1134,177,2903,1189,904,2773,226,237,169,1068,167,2796,24,957,173,2924,1326,157,915,1362,56,60,1524],[1841,101,1002,1161,163,151,1427],[2483,1834,1934,877,888,1833,887,74,88,1832,2925,881,24,884,2800,167,1068,1926,2917,970,147],[1126,1134,2343,893,1372,2483,1834,2909,1171,1127,171,2922,1941,887,888,1832,88,74,1091,1934,877,2926,2927,1187,1363,169,98,904],[1126,1134,2343,2483,1834,893,2928,2459,143,2454,1189,77,168,1171,1127,202,904,169,1068,1187,167,2796,16,24,877,141,2773,1837,33,2461,1833,39,998,66,887,2456,88],[1835,1636,1066,1062,25,24,1187],[168,171,1127],[2483,77,1126,1134,2343,888,96,1135,2930,1091,179,2931,901,202,203,85,1189,1123,98],[40,177,24,881],[1126,68,1123,171,2796,2483,1834,1830,877,66,1134,2343,227,992,1378,166,208,1370,970,73,187,188,1523,229,2933,1187,1363,1841,1000,25,2773,175,232,1522],[1188,1189,904,202],[1835,2930,1066,998,25,175,881]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk13 : checkLearnList db 2837 learnChunk13 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk14 : List (List Nat) := [[2598,2597,2596,2593,2595,2592,861,2431,2902,2483,1834,1134,848,1268,847,846,1247,1126,480,484,756,819,823,2343,2307,374,377,709,2929,2729,2303,136,2454,1188,77,2932,1830,64,68,69,877,134,66,2796,1533,999,149,2935,227,40,2933,992,1187,1063,199,208,2936,1370,2934,73,901,175,176,2773,1135,25,179,1000,1363,1841],[2597,2598,2595,2592,861,2431,2902,846,299,583,300,710],[2597,2598,2595,2592,861,2431,2902,846,707,711,375],[2483,888,96,1135,1833,1134,1834,1973,2516,1034,1836,2040,881,165,75,179,1149,1091,177,2903,1934,904,2773,875,33],[888,2940,1835,1636,1066,1551,1583,875],[2516,893,141,1623,2773,1168,2454,17,168,875,1037,1793,2823],[2597,2598,2595,2592,861,2431,2902,2483,1834,1134,846,2938,2939,302,1034,1973,708,1836,2516,893,2942,2941,1830,875,1551,1793,1066,882,33,1972,2935,1169,2933],[2597,2598,2595,2592,861,2431,2902,846,583,296,710],[876,888,1833],[2416,1334,2483,1834,2130,141,1623,1044,1168,2454,96,176,234,143,77,1138,2935,950,108,209,192,1422,1457,110,225,962],[2598,2597,2596,2593,2595,2592,2937,861,2431,2902,2483,1834,1134,848,1268,847,846,1247,2943,823,481,1418,1041,2130,1837,17,2516,893,2944,707,711,2416,166,2946,876,2945,1833,66,1132,41,926,207,1171,1167,68,994,148,925,916,199,227,904,169,33,1068,167,187,884,1420,56,218,1512],[2597,2598,2595,2592,861,2431,2902,2483,1134,2303,1168,2454,77,136,2935,1188,1834,846,2938,2939,302,1034,1973,708,1836,2933,134,2670,1037,168],[2598,2597,2596,2593,2595,2592,2937,861,2431,2902,2483,1834,1134,848,1268,847,846,1247,2947,2729,2303,1168,2948,823,481,1041,2130,2944,17,134,711,2945,64,66,68,993],[2598,2597,2596,2593,2595,2592,2937,861,2431,2902,848,1268,847,846,1247,2949,756,757,481,292,294,684],[96,1189,2935,142,33,1168,2454,77,176,2400,1138,1171,1839,108,202,1054,1394,145,58,1002],[17,128,25,1000],[1334,1134,2483,1834,1041,17,1837,2130,1450,141,1044,1443,96,234,41,998,2951,143,1168,899,87,201,1142,108,104,1394,1427,58,163,2952,1002,1563,1551,1000],[1833,41,1132],[2598,2597,2596,2593,2595,2592,861,2431,2902,2483,1834,1134,848,1268,847,846,1247,2937,2950,819,820,755,1450,481,1041,2939,1837,17,304,710,2954,876,2729,2953],[2593,2596,2597,2598,2595,2592,861,2431,2902,848,2955,1214,1268,847,846,1247,485,1383],[2598,2595,2596,268,267,265,586,1903],[97,202,85,1150],[2598,2595,2596,743,585,584,2575,1903,2572,937,66,2822,888,1073,1069,1833,98,2958,883,1832,1551,2581,881,890,75],[2597,2592,2598,2595,2596,743,2957,861,2431,2902,846,2959,713,271,272,488,1903],[886,888,1831,75,1833,881],[1073,1615,169,1068,1187,167,175,881,24,21,884],[75,179,1095],[1100,1134,2483,1834,1934,877,2516,2961,67,66,2416,96,1135,98,994,227,2963,881,1090,1831,28,1095,914,26,148,926,899,207],[1101,1095,77],[2483,1100,1134,1834,1934,877,2516,2961,67,2965,66,69,2416,2303,893,166,1217,2962,239,2964,1132,179,881,1090,1831,21,28,172,883,1271,199,193,914,1187,147,1575,970],[2416,208,1189,1615,202,169,209,1061,1068,1206,93,167,993],[1134,1100,2303,1217,2416,2483,1834,1934,877,2516,893,166,2961,69,66,67,2965,2966,1833,2954,1132,926,179,207,1171,1167,68,994,148,2967,239,227,1090,1270,172,72,1271,962,193,77,1169],[2593,2596,2597,2598,2595,2592,2956,861,2431,2902,848,2955,1214,2483,1834,1134,1268,847,846,1247,842,742,2960,273,275,269,532,1100,2968,2572,877,17,15,1066],[2598,2596,2597,2593,2595,2592,861,2431,2902,848,1268,847,846,1247,842,2955,1214,2956,2969,2589,1556,481,257,684],[2307,39,226,1284],[893,1372,2450,887,1832,87,74,1171,1127,88,171,1332,1091,157,2971,1189,40,177,884,1186,2800,167,184,25,970,882,208,53,909],[169,209,1068,167,884,992,24,183,957],[2450,1834,2130,1081,154,1041,1837,1126,1458,1450,1447,149,2343,17,162,918,893,876,2972,66,68,1396,1835,67,2454,2931,168,191,1332,1171,1127,88,34,2973,2935,40,884,167,1068,1065,25],[68,157,67,918,1299,148],[68,2307,1189,2935,226,2971,169,33,1068,1187,167,884,24,2975,2454,168,191,1171,2973,957,88,183,1299],[68,67,1299,147,918,161,157,1451],[2450,1834,2130,66,1041,1837,1126,1458,1450,1447,2307,2976,40,227,2977,2454,168,191,1127,34,884,167,1068,184,25,957],[2450,2974,1571,96,1834,2130,1081,154,1041,1837,1126,1450,876,41,1128,68,2978,893,2471,127,63,2670],[167,169,1068],[893,901,127,176,1169],[2450,1834,1041,1837,1126,1450,2974,1571,96,2979,1830,2217,16,887,1128,884,87,41,2188,1127,2981,167,171,2980,1068,1332,2935,25,177,881],[2450,1126,1833,41,1128,2303,136,2454,2935,77,40,884,1832,34,890,1127,168],[2217,16,884],[2450,1834,1041,1837,2130,1126,1450,2982,134,2984,876,2983,64,68,2198,1123,2454,77,890,123,2978,171,154,1330],[2598,2597,2596,2593,2595,2592,2970,861,2431,2902,848,1268,847,846,1247,821,822,292,293,1450,294,709,677,711,1126,2450,1834,1041,2130,2985,141,1623,143,1069,1044,1443,2454,2935,176,2400,41,33,881,1171,26,25,202,1332,1068,901,24,167,884],[2450,1834,1126,887,1832,87,883,1171,1127,85,2188,202,203,1072,2984,1573,89,877,893,1128,2516],[2450,1127,1123,87],[2307,1100,2450,1834,1126,2987,1830,68,67,877,2965,2988,171,893,2516,127,900,1169,225,176,926,881,26],[1833,2450,1126,887,87,1171,1127,88,2965,171,893,2343,900,2981,203,202,1128,1189,1837,40,1070],[1100,2450,1126,2989,2990,68,67,2988,2965,171,893,2471,2343,900,2981,30,202,1189,1069,40,200,884],[2307,1100,2450,1834,1126,2991,2303,135,900,1171,225,2400,201,926,1169,1101,26,2324,2988,34,171,883,901,177,1189,1073,39,175,1065],[2598,2595,2592,2597,2596,2593,2986,2970,861,2431,2902,848,1268,847,846,1247,1126,1383,1100,491,829,2992,142,143,1189],[2598,2595,2592,2597,2596,2593,861,2431,2902,848,1268,847,846,1247,842,829,262,263,261,522],[2597,2592,2598,2595,2596,861,2431,2902,848,1268,2994,254,258,259,257,1895],[2597,2593,2592,2596,2595,2598,2970,861,2431,2902,848,1268,847,846,1247,842,2986,2995,1383,2993,491,2589],[2598,2595,2592,2597,2596,2593,861,2431,2902,848,847,846,1247,1268,2970,2996,1214,818],[2597,2598,2595,2592,2593,861,2431,2902,842,358,364,365,480,487,484,486,1856],[1832,33,2980,2773,993,2822],[1836,875,893,21,2999,1188,2935,32,1065,1972,2933,1169],[1134,2483,1834,1973,2516,1034,1836,16,3000,2303,136,134,2454,1188,1037,77,87,2400,168,993,1135,66,2822,888,1069,97,202,1091,901,179],[1134,2483,1834,1973,2516,1034,3001,1168,1934,2303,3000],[2593,2596,2597,2598,2595,2592,2997,2998,861,2431,2902,2483,1834,1134,848,847,846,1247,568,569,707,708,1973,3002,141,1623,2729,2773,1168,17,143,875,2935,33],[2597,2593,2592,2596,2595,2598,861,2431,2902,848,847,846,1247,842,2555,2591],[2593,2596,2597,2598,2595,2592,2997,2998,861,2431,2902,848,847,846,1247,3003,3004,481,676,675,597],[2597,2593,2592,2596,2595,2598,2997,861,2431,2902,848,847,846,1247,842,2998,3005,336,337,731,693,691,2555,295],[2450,1834,1034,1836,2988,1126,16,1973,2307,1372,893,2082,1832,21,34,887,926,66,225,900,69,999,149,910,53,1066,1065,33,1972,2935,1169,2933],[1126,2450,1834,1973,2522,3007,2303,2454,2307,136,2935,227,1292,182,968,191,1034,2933,1187,40,134,1037,2400,1188,960,55,16,965,110,1372,1066,25,881,1065,175,1069,1283,1290,237,226,202,181,179,1288,1001,229,58,1289,1226,215],[2450,1834,1973,1126,2522,3007,134,1037,2307,1372,136,1188,2935,227,1292,207,3008,32,53,911],[1126,1292,1286,148],[2307,3010,225,3009,900],[1126,2454,968,191,2450,965,110,2307,1839,108,1047,1291,138,223,215,1285,1289,229],[2598,2595,2592,2597,2596,2593,2997,571,570,861,2431,2902,2450,1834,1372,1126,3006,848,847,846,1247,842,827,2307,960,371,524,1034,1973,1836,16,55,2988,3010,225,3011,141,1623,143,140,1069,2773,2454,2935,910,237,226,1837,60,182,33,1452,968,875,195,191,132,134,1187,1290,1037,169,25,901,124,179,3012,1220,1222,97],[1834,2130,141,1623,1044,2454,96,77,176,891],[77,176,891],[1188,1171,209,207,1457],[3014,1834,1041,1837,2130,134,2984,876,1833,2014,2209,1065,135,2454,77,3015,891,1044,175],[77,3015,891,1044,175],[167,74,78,76,993],[893,1834,1041,1837,1833,2014,2209,1065,3018,1169,895,3019,891,177,2935,169,2770,1152,887,67],[2593,2596,2597,2598,2595,2592,861,2431,2902,2450,1834,1126,2997,848,847,846,1247,568,569,3013,490,2130,709,2416,3014,2522,3016,208,3017,893,166,3020,876,1830,2984,887,2800,167,88,74,970],[2595,2592,2596,2593,2597,2598,3006,2997,861,2431,2902,848,847,846,1247,3021,762,761,961,367,370,292,492,605],[2598,2595,2592,2597,2596,2593,3022,3006,2997,861,2431,2902,848,847,846,1247,568,569,708,707,298,302,827],[2598,2597,2596,2593,2595,2592,3006,861,2431,2902,848,847,846,1247,3023,762,761,292,294,293,677],[2597,2598,2595,2592,2593,861,2431,2902,842,341,651,349,1855],[889,1834,1034,1836,141,1623,140,1069,2773,1168,2454,1487,1837,1752,16,143,77,182,241,150,2127,875,1156,963,967,958,132,134,97,110,124,55,1148,1037,1091,1222,137,215,168,26,1839,1287,1047,138],[2387,929,939,940,937,66,3026,889,1834,1034,1836,2529,148,2522,134,133,1037,87,2527,900,2303,136,149,2454,1188,1155,1485,77,168,1837,152,1066,2773,1530,1835,95,189,1091,892,891,1137,179,202,137,215,1484],[134,2303,1037,900,2527],[2593,2596,2597,2598,2595,2592,3024,3006,2997,861,2431,2902,848,847,846,1247,842,570,572,569,571,732,3025,520,523,2387,929,937,939,940,66,889,1834,1034,1836,3026,3027,1168,3028,899,87,2527,1119,900,34,875,17,15,1066],[1834,2130,134,3017,1064],[2127,2209,1062],[2450,1126,2454,77,168,2931,1171,1091,88],[2595,2592,2597,2598,3029,3004,3024,2997,861,2431,2902,848,846,1126,2450,348,344,347,492,1834,3014,605,1041,2130,2522,1837,3030,893,3031,876,1830,887,3032,2008],[3014,143,889,65,68,1579,1156,1042,1837,141,2773],[16,2127,876],[134,884,13,2514,876]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk14 : checkLearnList db 2937 learnChunk14 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk15 : List (List Nat) := [[2593,2596,2597,2598,2595,2592,3033,3029,3024,3006,2997,861,2431,2902,848,847,846,1247,842,694,690,350,599,346,528],[1041,1034,1837,3035],[2593,2596,2597,2598,2595,2592,861,2431,2902,2997,3024,3029,3004,3034,3033,848,847,846,1247,3037,298,691,3038,1834,889,1830,68,876,2037,38,875,1571,64,136,69,1155],[2593,2596,2597,2598,2595,2592,3033,3029,3004,2997,861,2431,2902,848,847,846,1247,597,296,295,693],[1834,1041,1034,1837,2127,876,17,1571,96,234,1144],[2593,2596,2597,2598,2595,2592,2997,861,2431,2902,848,847,846,1247,3024,3029,3004,3033,3040,3037,3039,298,1168,1035,691,1623,1334,3041,889,1830,1549,2171,1833,1606],[2450,134,1072,136,900,96,3015,1128,895,41,135,1171,87,201,883,33,34,1070,1123,1836],[66,893,887,2800,87,1072,1171,2770],[2597,2593,2592,2596,2595,2598,3042,2997,861,2431,2902,848,847,846,1247,842,2589,570,738,571,2583,1126,2450,658,524,929,937,939,66,2572,2522,3044,134,3043,1072,1837,136,1066,1070,2773,900,1836,95,3015,2988,1169,895,34,2933,135,1189,1171,39,201,883],[2450,1834,1041,1837,1126,2130,3014,2522,3017,134,1171,1072,2984,87,136,33,876,1571,884,1833,2014,40,2209,3015,1836,1065,1073,1169,895,1770,175,3043,891,926,76,207,225,992,967,183],[876,1830,2217,887,883,2812],[2593,2596,2597,2598,2595,2592,2997,861,2431,2902,848,847,846,1247,3042,3045,739,255,256,257,754,682,684,1334,1126,2450,1372,1834,3014,1041,2130,2522,1837,3046,1081,893,3044,154,3047,1833,2014,2209,1065,167,3018,1575,1072,1169,895,33,884,1836,40,2988,1073,171,175,1398,891,1067,188,74,237,1378,887,183,67,1150,1396,202,59,162,1196,1571,82,234,1395],[2598,2595,2592,2597,2596,2593,3048,2997,861,2431,2902,848,847,846,1247,2998,824,832,341],[2343,143,141,2729,1189,2935,893,875,142,33,2454,885,1972,39,2493],[1134,2483,1834,1973,1034,16,3050,1836,2343,2307,1552,134,136,2454,1064,1037,2935,77,2400,87,168,40,227,1135,1005,1292,207,182,947,1486,992,964,111,2539,66,2822,191,1426,901,888,885,177,179,102,1837,1187,1091,25,197,97,115,880,1439,161,915,923,37,149,1532,220,1519,163,2952,58,1394,108,241,1516],[168,1972,1171,2493,32],[1134,2483,1834,1973,1034,16,3050,888,2343,3051,893,875,3052,1169,1004,163,1427,151,1832,1836,2307,1188,2935,32,227,177,2823,1292,1159,1037,1535,207,2777,230,1486,992,2539,104,1514,153,159,1231,1222,215,97,1434,220,1534,1531,102],[1134,2343,3051,893,2483,1834,1034,16,875,3052,895,1973,3050,1836,888,3053,169,33,885,996,2822,149,923,161,2923,1835,97,2493,1154,175],[1832,1188,2935,32,227,2823,1292,1037,992,207],[2493,2823,175,1535,1159,230],[1134,2343,3051,893,2483,1834,1034,16,875,3052,895,1973,1004,163,1427,151,3050,1836,2307,3054,67,66,1417,3055,33,885,3056,52,915,161,157,1451],[1134,2343,3051,893,2483,1834,1034,16,875,3052,895,1973,1004,163,1427,151,1832,3050,1836,2307,3057,1837,69,885,996,888,2822,3056,149,3055,1835,32,923,169,209,1064,1171,157,200,1453,1161,173,230,101,1446,1219,111,171,1531,1399,215],[2598,2597,2596,2593,2595,2592,3049,3004,3048,2997,861,2431,2902,848,847,846,1247,824,826,1134,2483,357,359,2343,1834,708,710,1034,1973,16,3050,3051,893,875,1004,163,1427,151,3058,1833,40,888,1189,66,69,39,998,3056],[2595,2592,2597,2598,143,2935,141,885,33,1837,861,2431,2902,1189,142,1100,848,846,966,1787,611,889,1834,77,1034,1013,16,1835,875,1152,132,169,25,901,874,124],[2598,2595,2597,2596,2592,2593,3004,650,3048,2997,861,2431,2902,848,847,846,1247,842,832,338,339,489,1845],[2597,2598,2595,2592,861,2431,2902,846,143,1189,142,1100,848,966,611,3060,14,2014,39,874,1011,126],[2595,2592,2597,2598,3004,143,1189,142,2454,861,2431,2902,1100,3059,3048,2997,848,846,650,647,3061,966,611,3062,1014],[2598,2595,2592,2597,2596,2593,861,2431,2902,848,847,846,1247,987,337,832],[2597,2598,2595,2592,2593,2997,3048,3064,3004,861,2431,2902,842,577,576,340,1846],[2596,2597,2598,2595,2592,2593,2997,3048,3059,3064,3049,3004,861,2431,2902,848,847,846,1247,842,143,1189,142,1100,3063,3065,714,579,580,1852,520,339],[1836,16,1003,874,1841,1831,23,26,24,1013,1363,1835],[3067,1034,1834,23,889,874,1830],[3068,2343,127,900,1187,2400,225,1171,1037,1292,134,227,1189,2935,202,169,2981],[2303,3028,900,889,225,66,935],[1034,1013,16,2520,875],[3069,1169,1016,2454,127,3070,893,167,1037,3071,1834,31,889,875,1830],[1292,938,148],[3072,1014,1973,1834,889,1830,3073,225,900,2343,2303,874,893,875,21],[2595,2592,2597,2598,3066,3059,3004,3048,2997,861,2431,2902,848,846,650,647,3061,2307,966,342,611,1437,3074],[2596,2597,2598,2595,2592,2593,3049,3004,3048,2997,861,2431,2902,848,847,846,1247,842,3059,3064,3075,3065,714,578,579,580,1852,520,339],[2307,142,140,145,1189,1519,40,157,1787,923],[1833,2483,1834,1973,151,1034,1836,2307,3056,885,1837,33,2935,3055,177,104,1088,153,1434,226,97,1406,1222,55],[1134,2303,893,168,1169,171,2483,1834,1973,1004,163,1427,151,1034,3077,2539,1161,1833,87,875,915,34,157,926,207,3078,32,1188,169,33,1399,1453,885,215,173,230,1531,1446,111],[2483,1834,1973,1134,2303,1004,163,1427,151,1034,3077,2539,1161,1833,56,893,168,1169,193,3079,17,15,885,2493,230,167,1535],[1168,1134,2303,1004,2483,1834,1034,1973,163,3077,1471,56,1836,899,87,888,1119,1833,3080,128,126,2493,15,915,157,131,1453],[2598,2597,2596,2593,2595,2592,3076,1168,3049,3004,3048,2997,861,2431,2902,848,847,846,1247,824,826,1134,2483,2307,357,359,2303,1834,708,710,899,1004,1034,1973,1471,163,1836,56,3081,1830,67,66,2841,69,875,999,893,149,168,3055,917,1169,169,157,1453,1451,195],[1837,1831,25,1152],[142,1189,141,132,134,2666,1787,885,889,1834,1013,1835,15,3083,874,124,123,901],[2307,227,1437,2666,1486,1787,34,889,875,1834,15,1013],[168,167,1016],[31,1976,1013,1188,32],[2307,1035,1168,142,141,1189,227,1292,3084,899,207,3085,3086,893,124,126,901,3087,875,12,15,1011],[1830,15,889,1013,1834],[2595,2592,2597,2598,3082,3076,1168,3004,3048,2997,861,2431,2902,848,846,650,647,3061,1035,2307,966,342,611,1437,3088,3070,899,3089,1003,875,1841,1832,31,34,1034,1013,1836,1835,32,1219],[2596,2597,2598,2595,2592,2593,3048,2997,861,2431,2902,848,847,846,1247,842,3004,3049,3082,3064,3090,3065,714,578,579,580,1852,520,339],[234,176,1147],[1334,143,1189,142,2454,3092,1044,1571,141,2343,2729,2130,893,1834,23,1972,889,882,1830,68,1793,875],[2307,134,136,1037,2935,227,1292,207,182,1486,964,34,77,884,889,1836,66,64,992],[32,2823],[1830,16,889,1034,1834],[893,875,168,1972,1171,882,32],[1450,3093,3096,876,41,2014,1833,1334,1447,191,3092,1571,2343,3097,3094,2130,1834,889,1130,69],[1833,2303,2198,1571,1128,38,1837,1041],[1041,1034,33,40,2935],[1450,3093,3096,876,41,3098,2454,3099,875,1832,34,3100,1834,31,889,1121,68],[1450,2014,41,38,39,1443,1010,175],[3101,1035,1168,1334,2307,2303,135,134,1571,1188,1171,225,234,3092,201,1292,1147,1169,227,1189,142,3102,876,1830,13,15,889,884,1834,87,96,24,1041,1010,1143,1837,2667,215,1128,890,179,169,1399],[899,1035,1450,875,1832,34,31,1034,3100,1836,876,1787,1119],[2592,2597,2593,2598,2595,2596,3091,3048,2997,861,2431,2902,848,847,846,1247,493,481,490,825,2307,966,920,306,1905,1334,3101,1168,1035,3103,899,3104,1830,15,889,1834,87,1041,1034,1837,17,1571,225,234,3092,201,96,1292,1147,1143,1169,227,215,24,1189,2935,882,142,126,1128,893,179,169,1399],[3015,96],[2593,2596,2597,2598,2595,2592,3105,3091,2997,861,2431,2902,848,847,846,1247,143,2729,2935,1571,209,2416,710,2450,3106],[2307,891,964,174],[64,134,66,993],[2593,2596,2597,2598,2595,2592,861,2431,2902,1447,191,920,848,847,846,1247,842,876,1833,2014,3108,77,889,2450,2483,63,528,874],[1830,13,16,889,884,1834,134,2130],[2597,2598,2595,2592,861,2431,2902,3091,3111,1458,3105,2997,1100,2454,3107,3110],[2593,2596,2597,2598,2595,2592,3105,3091,861,2431,2902,848,847,846,1247,3112,2303,135,1042,3016,1552,2416,709],[2597,2598,2595,2592,861,2431,2902,846,143,2935,209,2416,710,2450,1834,3106,2130,1044,141],[2593,2596,2597,2598,2595,2592,3091,861,2431,2902,1458,3105,2997,848,847,846,1247,1100,2454,3114,3110,1830,889,1834,3106,1041,1571,17],[143,142,1189],[2593,2596,2597,2598,2595,2592,3105,2997,861,2431,2902,848,847,846,1247,370,578,707],[2595,2592,2597,2598,861,2431,2902,848,846,2008,3089,611],[2593,2596,2597,2598,2595,2592,3091,861,2431,2902,1458,1450,2997,966,3105,3048,848,847,846,1247,3113,3115,3116,3117,3118,3110,876,1169,1833,2014,41,127,874,1443,893,611,304,710,2450,1834,1041,1837,2209,1062,2493,1836,40,175,167,2935,891,209,74,76,887,992,67,148,918,161,157,1451],[2593,2596,2597,2598,2595,2592,3105,3091,2997,861,2431,2902,848,847,846,1247,842,920,3119,367,575,576,357,528],[1834,1041,1837,2130,3106,1044,141,876,1833,2209,3018,2493],[2593,2596,2597,2598,2595,2592,861,2431,2902,3048,848,847,846,1247,3120,825,1134,3091,2483,1834,1041,17,1837,2343,2997,2998,3105,707,710,3121,1169,2454,2303,3116,893,876,2945,2209,67,1062,2493,40,3019,2935,1152,169],[2598,2597,2596,2593,2595,2592,3105,3048,2997,861,2431,2902,848,847,846,1247,3120,825,2998,3122,574,361,711],[2598,2595,2592,2597,2596,2593,3123,1168,861,2431,2902,1126,3105,3091,3048,2997,848,847,846,1247,707,710,2416,304,3016,825,135,1134,2483,899,1834,207,1041,2130,1457,926,1837,17,209,2954,3121,2935,876,1169,177,142,141,1154,1044,128,96,893,891,1153,3019,1835,2493],[2598,2595,2592,2597,2596,2593,3048,2997,861,2431,2902,848,847,846,1247,3105,3123,1126,3124,574,711,361,1433,825],[2598,2597,2596,2593,2595,2592,3091,3048,2997,861,2431,2902,848,847,846,1247,3125,760,758,2998,481,357,675],[2729,1042,1571,134,2400,1037],[3096,143,2935,3127,875,2514,33,1041,885,1834,141,889,1042,68,1579],[3096,3038,876,1834,1833,1606,38,889,875,1571,68,69,64,136,1155],[3129,3116,3128,2454],[1035,141,1044,3127,2400,899],[135,132,1188,901,169],[3130,1035,1168,142,141,1189,1044,3131,1169,177,1154,3132,899,2527,889,1830,65,1549,875,1606],[2303,135,1571,1171,2400],[3133,3130,1035,1168,3028,2303,135,889,1571,1171,1830,1549,64,201,1833,892],[875,876,2514]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk15 : checkLearnList db 3037 learnChunk15 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk16 : List (List Nat) := [[3130,3133,3135,899,3136,1830,889,1834,2527,1041,1571,17],[1834,3106,2130,1044,141],[143,3116,2454,3138,889,65,68,1156,1579,1837,1042,1571,1041,141,38,885],[2014,1833,1834,3018,1041,882,1837,2209],[1044,1571,200,136,2666,2935],[1834,3106,3140,1041,1571,876,17],[2593,2596,2597,2598,2595,2592,1833,861,2431,2902,889,1830,2450,848,847,846,1247,842,1571,2343,69,874,1130,528,41,929],[2593,2596,2597,2598,2595,2592,2997,861,2431,2902,848,847,846,1247,842,1100,2454,3142,889,2450,1830,876,1833,2014,3143,176,38,891,2130,63,66,874,937,528],[2593,2596,2597,2598,2595,2592,861,2431,2902,848,847,846,1247,842,3142,889,2450,2497,1830,1549,67,1833,2014,1543,3143,891,38,63,2130,874,66,528,937],[1833,2014,1606,2209,884,882,167],[2597,2598,2595,2592,3126,3091,3048,2997,861,2431,2902,491,348,3118],[2593,2596,2597,2598,2595,2592,3126,3091,3048,2997,861,2431,2902,848,847,846,1247,1834,1041,2130,1837,3035,3036,893,3146,876,2008,15,17,1571,2527,1171,3147,714,2416,350,208,3118,969],[2593,2596,2597,2598,2595,2592,861,2431,2902,2997,3091,3126,3137,733,848,847,846,1247,842,3139,3144,3145,1169,127,3148,889,2450,2497,1830,1549,2014,3143,874,38,528,2130,937,66],[1168,142,3134,3138,899,889,2400,65,67,1571,1153,69],[1834,2527,2130,1044,141],[1168,142,1189,3150,1169,177,1154,3132,899,3151,889,65,67,891,1153,79],[1168,3134,3142,899,889,2400,168,1571,893,2841],[1834,1041,1837,1044,1571,2303,17,899,876,87,1833,1606,2127,892,884,200],[1168,1171,1167,135],[3154,2527],[2303,69,2841,2127,893,3146],[2593,2596,2597,2598,2595,2592,861,2431,2902,2997,3091,3126,3137,733,848,847,846,1247,842,1126,1168,3152,3155,3156,889,2497,1830,1549,3157,1042,1571,66,38,937,1041,528,1837,1013,2209],[2597,2598,2595,2592,2593,3126,3091,3048,2997,861,2431,2902,842,735,3137,3158,3149,648,577,576,346,1854],[2598,2595,2592,2597,2596,2593,143,861,2431,2902,848,847,846,1247,889,2483,65,68,788,1579,1156,1042,1571,1837,1787,38,1041],[3159,3126,3091,3048,2997,143,3160,1834,3138,3151,1041,2130,1169,2454,1171,1837,141,127,142,135,1044,893,96,1156,1153,78,88,891,892,165],[2598,2595,2592,2597,2596,2593,861,2431,2902,3091,3126,3161,3129,3159,3048,2997,848,847,846,1247,1100,2454,3142,889,2483,1830,788,3110],[2598,2595,2592,2597,2596,2593,861,2431,2902,848,847,846,1247,336,340,788],[2597,2598,2595,2592,3162,861,2431,2902,3091,3126,3161,3129,2997,3048,3159,3163,3142,3148,1169,127],[2598,2595,2592,2597,2596,2593,2997,3048,3126,3159,3163,3091,861,2431,2902,848,847,846,1247,3161,3129,3164,2450,2483,690,693,788,304],[2597,2598,2595,2592,861,2431,2902,846,987,693,691,303],[2598,2597,2596,2593,2595,2592,3048,2997,861,2431,2902,848,847,846,1247,3091,3126,3159,3163,3165,1126,3166,788,481,337,693],[2593,2596,2597,2598,2595,2592,861,2431,2902,2526,939,848,847,846,1247,842,2486,1973,1134,524],[2593,2596,2597,2598,2595,2592,861,2431,2902,848,847,846,1247,842,2526,3116,1014,939,1100,3168,1834,2450,2483,523],[2595,2592,2597,2598,861,2431,2902,848,846,966,289,611],[134,136,1072],[3096,1973,3171,893,875,3097,21],[2593,2596,2597,2598,2595,2592,861,2431,2902,1100,848,847,846,1247,842,1014,939,524],[893,887,3032],[2593,2596,2597,2598,2595,2592,980,861,2431,2902,848,847,846,1247,842,521,713,288],[874,2014,21,883,909,199],[2595,2592,2596,2593,2597,2598,861,2431,2902,1100,1834,3048,848,3167,1192,2997,847,846,1247,830,2307,966,3173,3171,893,3175,1372,656,3044,3174,611,69,1013,999,53,149,3176,1830],[2595,2592,2597,2598,3167,3048,2997,861,2431,2902,848,846,656,365,486,611],[1187,1152,177,97,1154],[2597,2598,2595,2592,1834,2546,877,861,2431,2902,846,929,937,366,41,66,2822,713,888,1073,885,98,1837,3179,169,1575,1072,1063,2493,3095,86,1835,1056,2542,1417,1839,218,1222,1269,159,193,1086],[2593,2596,2597,2598,2595,2592,861,2431,2902,3167,1834,2454,3169,2997,3106,900,2343,3172,77,1100,3048,848,1192,847,846,1247,842,3177,1135,2546,877,3171,893,168,1171,3178,3180,532,579,874,1013,713,2014,21,1835,883,3083,2812,885,2826],[2596,2597,2598,2595,2592,2593,1834,3167,3169,3048,2997,861,2431,2902,848,847,846,1247,842,1100,2454,3106,900,2343,3172,3181,653,655,574,577,576,1858,520,741],[1834,3106,900,2343,3172],[1832,1486,1483,3095,2823,84,1835,1001,1219,1841],[1171,1037,3095],[2597,2598,2595,2592,1169,24,127,1836,861,2431,2902,3096,3167,657,654,3048,2997,2307,3170,1217,57,1101,1612,1292,225,900,2303,893,875,171,3185,207,1486,3184,3095,2823,886,1188,1835,69,169,1152],[1832,1072,992,33,2822,885],[1134,2303,893,2241,166,875,1833,3187,3095,167,2823,1188,1835,169,33,885,2822,972,1229,971,84,75,1001,1154,1841,1613,1470,52],[2595,2592,2596,2593,2597,2598,3182,1834,3167,3169,3048,861,2431,2902,848,1192,2997,847,846,1247,654,657,3096,1034,1973,1836,3183,1169,127,24,3186,874,830,1134,488,2303,611,893,875,2241,1832,166,183,3188,888,67,69,66,1417,1153,972,992,2823,2209,52,1613],[2593,2596,2595,2592,2597,2598,2997,3048,861,2431,2902,848,3167,1192,847,846,1247,830,966,2307,2343,3182,2303,893,3189,1834,3175,3118,1372,656,611,874,1013,1835,53,3083,3176,996,149],[2593,2596,2597,2598,2595,2592,3167,3048,861,2431,2902,848,1192,847,846,1247,830,980,3189,2997,3190,370,578,713],[2598,2595,2592,2597,2596,2593,3189,3048,861,2431,2902,848,3167,1192,2997,847,846,1247,842,830,3191,653,575,369,521],[2593,2596,2597,2598,2595,2592,1834,3167,3169,2997,3106,900,3192,2546,877,861,2431,2902,1135,2343,3182,2303,893,168,1171,77,3189,3048,848,1192,847,846,1247,842,3178,3180,532,579,874,1013,713,2014,21,1835,883,3083,2812,885,2826],[2593,2596,2597,2598,2595,2592,1834,3167,3169,2997,3106,900,3192,2546,877,2343,3182,2303,893,168,1171,77,3189,3048,861,2431,2902,848,1192,847,846,1247,3193,485,578,886,713,67,69,66,2416,1152,166,208,1575,970],[2597,2598,2595,2592,2593,3189,3167,3169,3048,2997,861,2431,2902,842,3106,900,3192,741,3194,655,574,576,363,1859],[2593,2596,2597,2598,2595,2592,861,2431,2902,848,1192,847,846,1247,830,966,127,842,3118,524,874,1013,24,1835,1070,3083],[2593,2596,2597,2598,2595,2592,1834,3048,861,2431,2902,848,3167,1192,847,846,1247,830,2307,3169,3192,900,225,927,980,3195,1169,3189,3182,2997,3196,370,578,713],[2598,2595,2592,2597,2596,2593,3189,1834,3167,3169,3048,861,2431,2902,848,1192,2997,847,846,1247,842,830,3192,2307,900,225,927,3197,653,575,521],[874,1016,24,21,167,884],[1575,76,3179],[888,1134,149,148,1839,62,1222,1525,159,150,1514,1159,101],[2593,2596,2597,2598,2595,2592,3195,1169,127,3167,3169,3198,2546,3182,861,2431,2902,1134,2303,893,3199,1834,877,3189,3048,848,1192,2997,847,846,1247,842,3178,532,2387,929,937,366,147,66,2822,713,888,1073,1833,98,177,885,1837,3200,2493,1835,3201,1056,32,33,1188],[2596,2597,2598,2595,2592,2593,3195,1169,127,3167,3169,3198,2546,3182,861,2431,2902,1134,2303,893,3199,2997,741,3189,3048,848,1192,847,846,1247,842,3202,485,578,581,713,1861,366],[2597,2598,2595,2592,2593,3167,3169,3048,2997,861,2431,2902,842,3182,3189,3195,1169,127,3198,1134,741,2546,2303,893,3199,3203,655,574,363,1859],[3167,3048,2997,654,657,3170],[2598,2595,2592,2597,2596,2593,3048,861,2431,2902,848,3167,1192,2997,847,846,1247,842,3204,2450,2483,2497,830,3205,521,3175,369],[2597,2593,2592,2596,2595,2598,861,2431,2902,848,847,846,1247,842,772,774,2555,357],[2307,225,87,77,168,182,886,964,124,1563,191,901,3132,1290,203,1119],[1834,1034,1836,1035,3155,87,2307,1168,142,141,1189,227,40,1292,1787,885,3208,1169,1101,24,177,1154,3132,1119,171,893,126,1010,15,875,32,33,1188],[1834,1034,1836,1035,3155,87,1168,77,3106,168,900,2303,893,126,2841,128,1119,1187,24,882,1835,15,1152,875,1837,34,926,1438,182,191,964],[900,96,1128,1087,119,137,1394,1141,108],[1834,1034,1169,24,1101,1217,57,1836,87,893,2303,135,134,900,225,201,1292,926,901,183,227,179,1189,1073,226,175,1218,1224,1835,15,39,233,883,34,1219,1841,1001,3211,66,2801,1215,84],[886,1087,84,137,1215,1141,107,104,1223],[134,3213,66,1215,84,891,970,175],[891,970,175],[3209,3210,1101,1168,3155,2307,1035,3212,171,1834,1034,1169,24,1217,57,1836,87,96,225,201,1292,183,227,1189,1073,1615,226,1218,1224,1835,15,39,2632,233,883,1219,33,1841,996,1001,209,3214,1119,66,3215,84,1215,214,1468,1467,173,238,956,1027,36,55,156,1465],[1834,1034,3209,3210,1169,24,1101,1217,57,1836,1035,3155,87,2307,1168,3212,171,3216,900,2303,1119,1830,67,66,69,875,999,3055,149,209,169,905,1152,183,3184],[126,66,63,970],[1835,1834,1034,1836,1035,3155,87,900,225,201,1292,926,183,227,1189,1073,226,39,2632,1224,883,233,34,1219,3218,1119,3211,123,179,901],[2597,2598,2595,2592,2997,3048,861,2431,2902,848,3167,1192,3207,3206,3155,87,1834,2307,1168,1035,3205,1034,1836,3209,3210,1169,1101,24,3217,126,1010,1835,15,3219,2303,2841,128,875,1119,32,171,34,1188,926,33,207,996,1438,149,217,913,984,109,1466,121,1152,84,82,1464],[2593,2596,2597,2598,2595,2592,861,2431,2902,848,847,846,1247,842,521,3175,369],[2593,2596,2597,2598,2595,2592,3167,3048,861,2431,2902,848,1192,847,846,1247,830,980,2997,3207,3206,1126,3221,575,578,713],[2598,2595,2592,2597,2596,2593,2997,3048,861,2431,2902,848,3167,1192,3207,847,846,1247,830,3222,3205,3220,2497],[2303,142,141,1189,40,885,17,875,33,1188,1072,3095,893,1563,128],[2241,3155,1168,1134,2303,893,168,1169,183,2483,1834,1034,24,166,1035,3224,1836,87,888,1119,1833,3188,2542,15,3187,2823],[1168,1134,1035,2483,1834,1034,3224,2241,1836,1471,56,3155,87,2303,893,168,166,1169,24,183,3225,1830,67,66,69,875,3188,972,992,1153,2823,1613,39],[2595,2592,2597,2598,2997,3048,861,2431,2902,848,3167,1192,3207,3206,3155,3223,2483,87,1834,1168,1134,2303,846,654,657,1035,489,488,1471,1034,611,56,1836,2241,3224,3226,126,2841,128,125,888,1119,1187,1833,2542,24,882,1835,15,32,914,1188,174,33,1154,885,226,2822,972],[1154,1153,891,79],[2593,2596,2597,2598,2595,2592,2997,3048,861,2431,2902,848,3167,1192,3207,1189,3227,3206,3155,3223,2483,87,1168,1134,2303,1126,847,846,1247,842,168,1169,177,1154,169,1575,1188,1072,1016,3095,532,937,939,366,363,66,713,2493,1835,3228,98,2542,1119],[2597,2598,2595,2592,2997,3048,861,2431,2902,848,3167,1192,3207,3206,1168,3223,1134,2303,142,3229,893,1563,128],[2593,2596,2597,2598,2595,2592,1833,861,2431,2902,2483,1834,848,847,846,1247,842,1013,532,937,366,363,2822,713,1073,885,2493,1837,3200],[2593,2596,2597,2598,2595,2592,888,1833,861,2431,2902,1134,2303,2483,1126,848,847,846,1247,842,3231,15,2632,3199,1188,532,937,2822,1073,885,98,33,1119,2542],[2593,2596,2597,2598,2595,2592,861,2431,2902,848,847,846,1247,842,939,2524,532],[2593,2596,2597,2598,2595,2592,861,2431,2902,2997,3048,848,3167,1192,3207,3206,1126,3223,2483,1834,3227,3233,3230,3155,87,1168,1134,2303,847,846,1247,842,893,168,3229,1169,3232,1830,66,3199,937,532],[2593,2596,2597,2598,2595,2592,861,2431,2902,2483,1834,848,847,846,1247,842,1013,2493,532,713,366],[2593,2596,2597,2598,2595,2592,3230,3223,2997,3048,861,2431,2902,848,3167,1192,3207,1134,3234,2841,888,1833,128,3206,1126,2483,1834,3227,3233,126,3155,87,1168,2303,847,846,1247,842,890,3235,1835,1152,1837,1070,885,1836,2822,1119,937,2542,532,34,579,926,713,207,2416]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk16 : checkLearnList db 3137 learnChunk16 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk17 : List (List Nat) := [[2597,2598,2595,2592,2997,3048,861,2431,2902,848,3167,1192,3207,3223,1134,3234,128,1187,3230,2841,888,3206,3155,2483,87,1168,2303,3236,78,75,1119,901,2539],[2593,2596,2597,2598,2595,2592,3227,2997,3048,861,2431,2902,848,3167,1192,3207,3206,3155,3223,2483,87,1834,1168,1134,2303,1126,847,846,1247,842,3230,3233,3234,126,2841,888,1833,3237,168,3229,3231,1016,2632,532,1188,937,2822,1073,885,98,33,1119,2542],[2596,2597,2598,2595,2592,2593,3048,861,2431,2902,848,3167,1192,2997,847,846,1247,842,3207,3206,1126,1168,3155,3223,1134,2483,741,2303,1834,87,3227,3238,362,578,581,713,2416,366,207,1861,926,3089,1013,2524,1835,2965,26,874,2841,128,126,1016,77,3106,168,1152,1135,1837,179,1070,901,1836,2539,1119],[2595,2592,2597,2598,3239,3167,3048,861,2431,2902,848,846,283,280,284,654,611],[1169,127,2130,2526,1041,1837,893,3111,2303,135,134,876,1571,1188,1171,2014,2209,201,33,1010,901,2633,175,1073],[2593,2596,2595,2592,2597,2598,861,2431,2902,2997,3167,3239,1834,3240,740,2130,2526,3144,3142,3241,1169,127,1041,1837,3048,848,847,846,1247,842,3111,2303,135,134,1552,876,3199,1571,1188,1171,3016,1833,2014,2209,201,169,33,87,1010,2633,884,1073,1836,175,1151,76,937,992,528,183,653,2241,611],[1834,1041,1837,1571,96,201,234,1128,1147,41,177,883,1615,33],[1833,2014,1010,76,891,177,175,1073],[2595,2592,2597,2598,1013,1169,3239,1041,3167,3048,2997,861,2431,2902,848,846,2387,937,282,147,969,611,1334,3244,876,17,1571,234,1147,165,177,883,1615,33],[2593,2596,2595,2592,2597,2598,3242,861,2431,2902,2997,3167,3239,1834,3240,740,2130,2526,3144,3142,3241,1169,127,3048,848,847,846,1247,842,1013,3245,528,653,656,3047,3044,887,611,2014,68,2241,1010,166,183,167,992],[15,2209,876],[2593,2596,2595,2592,2597,2598,3240,3239,2997,3167,740,3048,861,2431,2902,848,847,846,1247,842,1834,1041,2130,1837,2526,3144,3142,1169,127,3241,3242,3247,1013,3245,3246,528,87,74,653,656,3044,1171,611,88,971,1152,1575],[2593,2596,2597,2598,2595,2592,861,2431,2902,848,847,846,1247,842,2526,3116,1014,939,528],[2593,2596,2597,2598,2595,2592,3239,2997,3167,740,861,2431,2902,848,847,846,1247,842,3240,3248,889,2450,1830,3249,3144,876,3145,2014,1169,3143,127,38,874,2130,528,66,937],[1831,3019,1010],[2593,2596,2597,2598,2595,2592,3239,2997,3167,740,3048,861,2431,2902,848,1192,847,846,1247,3250,1100,2497,575,491,493,578,3116,3145,1834,713,1169,1041,2130,3241,2416,127,1837,3016,166,208,3247,3251,886,67,66,1152,970,1575],[1834,2130,1041,3155,1168,3150,142,141,1169,1189,1044,177,96,201,1154,3228,901,1575,25,1835,882],[2593,2596,2595,2592,2597,2598,3240,3252,3155,1168,861,2431,2902,1126,3239,2997,3167,740,3048,848,847,846,1247,842,1834,1041,2130,1837,3253,3153,3247,1169,1013,528,2387,929,937,282,147,66,3244,969,876,611,17,1334,3243],[2593,2596,2597,2598,2595,2592,3254,3240,3252,3155,861,2431,2902,1126,3239,2997,3167,740,3048,848,1192,847,846,1247,842,935,937,207,528,2416,576,579,713],[2593,2596,2597,2598,2595,2592,3252,1168,861,2431,2902,1126,3239,2997,3167,740,848,847,846,1247,842,3240,3254,889,1830,1549,2014,3255,66,1042,939,2841,528,874],[2593,2596,2597,2598,2595,2592,3239,3048,861,2431,2902,848,3167,1192,2997,847,846,1247,3252,1126,1168,3155,3256,2497,575,493,578,1834,3253,713,1041,2130,3153,2416,1837,1101,3016,207,3247,135,1457,926,209,26,1072,1010,126,167,893],[2598,2595,2592,2597,2596,2593,3257,3239,3048,861,2431,2902,848,3167,1192,847,846,1247,277,481,773],[2595,2592,2596,2593,2597,2598,861,2431,2902,848,847,846,1247,842,773,966,920,604,528,367],[2597,2598,2595,2592,3239,1834,1041,1837,2130,3258,3257,3048,861,2431,2902,848,3167,1192,2997,2526,3142,1169,2454,127,3247,1013,3259,1134,1418,2546,3171,876,2945,893,2014,3244,68,67,1010,167,187,1072,33,884,40,1073,175,1088,153,159,1216],[2598,2595,2592,2597,2596,2593,861,2431,2902,848,1192,847,846,1247,773,3259,278],[1834,2130,3171,142,3138,141,1169,1073,1044,177,96,891,3228,1154,1831,1835,128,1010,893,1575],[2593,2596,2597,2598,2595,2592,861,2431,2902,2997,3048,3167,3239,3257,3258,3261,1134,848,1192,847,846,1247,1834,1041,2130,1837,3260,1126,1168,3155,87,3171,17,3262,3142,3247,876,2945,1169,2014,2954,67,1010,926,2627,207,893,2416,1575,167,683,684,1152,1072,951,78,33,73,1416,1002,1841],[2597,2598,2595,2592,3258,3257,3239,3167,3048,2997,861,2431,2902,3261,3263,2483],[2598,2597,2596,2593,2595,2592,861,2431,2902,848,847,846,1247,2997,3048,3167,1192,3239,3257,3258,3264,482,491,773,980,368,683],[2598,2597,2595,2596,2592,2593,3265,861,2431,2902,847,846,1340,558],[143,3116,2935,1175,2454,136,2343,875,3097,893,21],[2598,2597,2595,2596,2592,2593,3265,861,2431,2902,847,846,559,560,1460],[1187,1176,183,182,1292],[3096,3267],[3270,2485,1035,889,66],[2592,2597,2593,2598,2595,2596,3265,861,2431,2902,460,465,474,478,477,3268,3266,847,833,828,2307,987,647,1910,2241,174,2896,3269,1926,184,996,1837,999,3271,894,125,128,1175,1174,225,1292,938,227,126,2935,882,33,15,875],[2592,2598,2595,2597,2596,2593,861,2431,2902,847,1899,831,290],[2597,2592,2598,2595,2596,3268,3266,3265,861,2431,2902,477,478,474,465,460,3272,654,3273,646,728,1907],[2597,2598,2595,2592,2593,987,3274,3265,861,2431,2902,842,475,649,356,1857],[2597,2592,2598,2595,2596,3266,3265,861,2431,2902,846,714,1910,566],[2598,2595,2592,2597,2596,2593,3274,3268,3266,3265,861,2431,2902,848,847,842,833,828,2307,987,140,2387,3275,533,3276,563],[2598,2595,2596,1899,1898,2241,2416,166],[2597,2598,2595,2592,2593,3274,3268,3266,3265,861,2431,2902,848,842,143,3116,2935,1175,1100,136,2343,893,3277,459,462,1436,3278,561,638,563,1849],[2597,2598,2595,2592,2593,3279,3155,3265,1168,142,1178,201,1189,2400,1169,177,901,861,2431,2902,1126,3274,3268,3266,848,842,3277,462,1436,3278,561,638,563,1849],[2597,2598,2595,2592,3274,3265,861,2431,2902,846,3279,1126,1168,3155,142,1189,1178,2400,1169,1176,177,3132,3280,2497,562,565,461,2485,707],[2597,2598,2595,2592,2593,3265,143,2935,861,2431,2902,3281,1134,2729,2343,893,169,1478,1160,2483,1834,457,468,467,464,3274,3268,846,842,707,710,566,2416,1847,209,996,33,17,58,877,1002,151,163,1427],[2597,2598,2595,2592,2593,3265,861,2431,2902,3281,457,468,467,464,3274,3268,842,3282,561,564,2939,1861],[2597,2598,2595,2592,2593,3265,861,2431,2902,468,467,3274,3268,842,1847,1843,566],[2597,2598,2595,2592,3274,3265,861,2431,2902,846,3281,1134,464,2483,457,2729,1834,3284,2307,729,2939,140,3283,561,1168,3155,710,142,87,2416,1189,1178,207,199,227,2400,96,938,926,1333,991,1169,1176,141,236,1836,24,40,177,128,981,1787,885,1165,901,1160,173,1119,17,229,151,34,1427,163,1002,1841,58,1469,1353,56,193,54,1498],[2598,2595,2596,1899,1894,1898,3278,2241,2307,2416,174,199,901],[2598,2595,2597,2596,2592,2593,3274,3268,3266,3265,861,2431,2902,847,842,828,459,461,462,3286,561,638,563,1849],[2593,2596,2597,2598,2595,2592,3266,3268,861,2431,2902,847,848,3287,1436,833,3265,476,3275],[149,996,2307,174,136,134,133,2935,2796,177,1836,1187,1752,25,880,1449,1448,173],[2935,1598,33,1478,1002,58],[2597,2598,2595,2592,987,2307,3266,861,2431,2902,848,1436,3265,846,714,565,3276,2387,929,939,940,148,2473,225,1160,894,1178,1174,151,150,174,226,2382,149,1427,996,1526,163,1837,62,3289,893,2491,1171,3290,2489,2701,177,1187,1063,25,2952,169,175,167,1448,1841,2796,191,1836,1290,1155,179,88,1363],[2596,2597,2598,2595,2592,2593,3287,3266,3268,861,2431,2902,847,848,1436,833,987,3274,3265,842,561,355,563,1849],[1837,1478,58,1164,1176,2935,33,880,1002,24,26,163,2796,1364,1427,212,104,1459,1136,116,189,1156,1474,102],[2598,2597,2596,2593,2595,2592,3285,3274,3268,3266,3265,861,2431,2902,848,847,846,3287,1436,833,2307,987,3288,3292,714,3291,565,1168,3155,3276,2387,929,937,939,940,66,1552,225,207,889,2491,1178,1174,87,126,128,2726,125,2382,149,983,2493,1063,1176,1164,996,217,1835,77,1837,947,111,1446,107,3293,177,1165,901,230,202,1290,1188,1064,203,33,212,1219,880,1459,26,116,1364],[1134,2343,894,2483,1834,2303,136,2454,2935,77,176,227,1178,1135,991,179,1836,16,994,877,66,888,1091,97],[209,169,996,1478,17,33,58,1002],[888,1091,97],[2416,2307,1830,68,69,877,66,999,994,209,227,2935],[2416,2307,2483,1834,1134,2343,1160,894,174,3295,893,3298,888,96,75,1178,1135,226,97,179,3297,2008,877,151,1427,163,3296,2935,227,177,98,994,1368,1363,111,107,1446],[894,893,168,1169,1176,177,169,2935],[2597,2598,2595,2592,3274,3265,861,2431,2902,846,3285,3294,1134,464,2483,457,3284,1834,2307,729,2939,561,710,2416,199,3299,1168,3155,2303,3300,128,2726,1187,1176,1164,901,177,176,211,174,1189,2935,1135,226,209,179,996,17,33,877,880,126,24,1477,2796,212],[2597,2598,2595,2592,861,2431,2902,848,847,842,2526,3116,1014,1175,1100,2486,533,1834,2450],[2598,2597,2596,2593,2595,2592,3266,3268,861,2431,2902,848,3301,1329,3274,3265,847,846,842,831,2307,980,140,2387,3302,1126,1168,3155,142,1189,1178,2400,201,1169,1176,177,901,1575,1016,533,562,565,713],[2597,2598,2595,2592,861,2431,2902,2526,3302,939],[2597,2592,2598,2595,2596,3266,3268,861,2431,2902,848,3301,1329,3274,3265,3303,644,645,646,728,3304,1168,3155,142,1178,2527,889,2497,1907,937,939,66],[2598,2595,2597,2596,2592,2593,3305,3266,3268,861,2431,2902,848,3301,1329,3274,3265,847,842,2450,475,476,645,656,1834,831,2307,980,1862,2241,174,2896,894,2472,2343,127,125,1175,1174,1187,1169,2242,96,225,1926,184,2314,77,887,938,996,1127,1832,88,126,1837,971,882,1128,2800,2632,203,2633,1189],[2593,2596,2597,2598,2595,2592,3301,3266,3268,861,2431,2902,848,1329,847,831,980,3274,3265,846,713,288,565,3286],[2598,2595,2597,2596,2592,2593,3306,3305,3266,3268,861,2431,2902,848,3301,1329,3274,3265,847,842,831,2307,980,3307,561,564,563,1862,937,939,940,66,225,889,1178,1174,2564,2343,2472,2649,894,893,2632,22,882,175,1575,1073,1187,177],[2597,2598,2595,2592,2593,3265,3301,728,646,3274,3268,861,2431,2902,842,479,567,565,1858],[2597,2592,2598,2595,2596,3305,3301,3266,3265,861,2431,2902,3306,3308,644,646,728,3309,1907,1906,2387,937,939,940,2241,66,125,182,889,2475,2454,2303,135,1174,1171,2527],[2598,2595,2597,2596,2592,2593,3310,3155,861,2431,2902,1126,3305,3266,3268,848,3301,1329,3274,3265,847,842,831,3307,2307,980,561,564,563,1862,937,939,940,66,225,889,1174,87,3171,2626,128,2726,1176,890,77],[2597,2592,2598,2595,2596,3301,3266,3265,861,2431,2902,3305,3310,1126,1168,3155,3311,644,646,728,3309,1907,1906,2387,937,939,2241,66,125,889,2475,2527,2303,1174],[2597,2598,2595,2596,2592,2593,3265,3301,3312,727,736,861,2431,2902,468,467,466,464,3274,3268,3266,842,1901,1859,561],[2486,2729,1168,893,1563,128],[3314,2546,2343,877,893,3171],[2597,2592,2598,2595,2596,3266,3265,861,2431,2902,3301,3312,1134,464,466,468,2483,736,727,1834,3313,2416,655,1902,2241,166,3314,3315,1168,3155,2303,87,207,2626,926,128,125,1187,938,183,991,1836,994,66,888,1119,2542,34],[2597,2598,2595,2592,2593,3265,861,2431,2902,3316,458,463,473,472,471,470,469,3268,846,842,3276,561,564,711,1853,730],[2597,2592,2593,2598,2595,2596,3317,2416,3265,861,2431,2902,3316,463,473,472,471,470,469,3268,3266,842,143,3116,2935,1175,136,2343,893,209,166,1458,2241,1853,1908,561],[201,2416,207,2307,1447,140,227,217,938,991,1333,40,236,1787,974,889,1832,96,981],[2597,2592,2593,2598,2595,2596,3317,2416,3265,861,2431,2902,3316,463,473,472,471,470,469,3268,3266,842,3318,1168,3155,142,207,1189,1178,1457,2400,1176,184,2241,3319,1853,1908,561],[2416,2307,1458,209,2935,227,991,16,40,876],[1175,2454,2343,894,893,176,3111,1178,876,39],[3016,208,2241,969,166,3322,135,893,127,1187,1169,184,182,1457],[2597,2592,2593,2598,2595,2596,3320,3317,2416,3265,861,2431,2902,3316,463,473,472,471,470,469,3268,3266,842,3321,3323,1853,1908,561],[1830,15,12,889,882,1834,126,2130],[2598,2595,2596,1894,1908,3156,2241,889,935,125,66,938],[2597,2598,2595,2592,2593,3265,861,2431,2902,3316,463,473,472,471,470,469,3268,3266,842,3317,2416,3016,3320,3324,1168,3155,135,207,3300,1457,209,2935,3325,876,40,991,227,2307,3326,561,564,1853],[2598,2595,2596,3286,1896,564],[2597,2592,2598,2595,2596,3265,861,2431,2902,3266,3316,469,471,473,463,3327,737,3328,644,646,1907],[2598,2595,2592,2597,2596,2593,861,2431,2902,842,2555,847,353,367,766],[2595,2598,2597,2596,2592,2593,3329,3265,861,2431,2902,847,842,474,475,476,459,2555,3330,794,1856,591],[2593,2597,2592,2598,2595,2596,3329,3265,861,2431,2902,848,847,846,842,2555,1340,461,1436,1898],[2597,2598,2595,2593,2592,3265,861,2431,2902,842,587,588,590,591,2374],[2592,2598,2595,2597,2596,2593,3331,3332,3333,3329,3265,861,2431,2902,847,1900,809,593],[143,1175,2454,2463,875,2514,1551,881,3097,124],[2598,2597,2596,2593,2595,2592,140,2387,3331,3332,3333,3329,3265,861,2431,2902,848,847,846,1436,791,592,694,3096,3335,1623,142,3073,1178,225]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk17 : checkLearnList db 3237 learnChunk17 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk18 : List (List Nat) := [[2598,2595,2592,2597,2596,2593,3331,3329,3265,861,2431,2902,847,140,2387,3332,3333,3336,809,3334,595],[2597,2593,2592,2596,2595,2598,3329,3265,861,2431,2902,842,2555,3332,462],[2596,2593,2597,2598,2595,2592,861,2431,2902,848,847,794,810,1436],[2597,2598,2595,2592,2593,3329,3265,861,2431,2902,842,3331,3337,2307,3338,3339,587,588,590,591,1844],[2592,2595,2598,2597,2596,2593,3329,3265,861,2431,2902,847,842,476,459,2555,3330,794,3333],[2592,2598,2595,2597,2596,2593,3341,3329,3265,861,2431,2902,848,847,846,842,2555,1340,461,462,1436,3339,1899,809,961],[2597,2598,2595,2592,2593,953,3265,861,2431,2902,842,587,588,590,1433,3333,1842,478],[2598,2595,2592,2597,2596,2593,3342,3329,3265,861,2431,2902,847,143,3340,2416,3343,3339,2307,987,140,199,766,809,904,1184,209,225,996,938,1837,141,1623,999,1069,1175,2454,66,226,2463,2516,889,1163,893,77,211,168,169,166,2980,950,1331,192,162,1421,1330,171],[2597,2598,2595,2592,2593,3265,861,2431,2902,842,587,588,590,591,3333,3343,1848,478],[2596,2593,2597,2598,2595,2592,861,2431,2902,848,847,791,809,1436],[3329,3342,3345,3346,3344,1168,1035,1623],[168,77,87,890],[136,134,1037,3348,889,68,64,69,1155],[3096,2516,3349,875,3097,1551],[3096,1175,2454,3350,1973,1834,889,68,69,2037,875,136,64,1155],[3351,135,2198,1171,889,1834,2527,87,1034,1174,1836,136,1150,1155,1835,1837,1066],[3096,3352,875,2037,1836,68,1034,889,1834],[1834,2527,87,1034,1174,1836,136,1150,1155,1835,1837,1066],[135,3354,889,1770,2171,1836,31,1034],[2597,2592,2593,2598,2595,2596,3342,3265,3329,3345,3346,594,593,595,592,3339,2307,3341,861,2431,2902,842,1857,1900,3347,3353,1168,3155,1035,3355,2491,2516,1174,225,2527,935,889,66],[2597,2598,2595,2592,3342,3265,3329,3345,3346,592,3341,861,2431,2902,846,3356,478,462,694],[133,1175,2454,136,1183,207,3348,938,935,889,66],[2593,2596,2597,2598,2595,2592,3342,3345,3329,861,2431,2902,847,3339,3357,987,766,2307,2416,199,3346,3265,3344,898,3358,135,2198,1171,889,87,3348,1169,1176,127,894,177,904,209,169,996,890,1837,25,78,999,1150,76,1835,1065],[140,1623,938],[2598,2595,2592,2597,2596,2593,3329,3265,861,2431,2902,847,3342,3345,3339,2307,3346,3357,2416,987,199,766,3359,1168,3155,1182,207,3360,898,133,135,136,938,904,2516,894,177,1169,902,168],[2598,2595,2592,2597,2596,2593,861,2431,2902,842,2555,847,793,765,351],[2597,2596,2598,2593,2595,2592,3329,3265,861,2431,2902,846,842,3361,464,465,467,468,457,2555,3345,3362,592,595,1855,694,375],[2598,2597,2595,2596,2592,2593,3363,3329,3265,861,2431,2902,848,847,846,842,2555,1340,459,1329,3338,1460,265],[2597,2598,2595,2592,2593,3265,591,588,587,861,2431,2902,842,474,476,367,1860],[3096,143,2526,1973,3073,1834,225,889,1178,65,142,1175,2454,2463,69,23,3097,124,128,63,1151],[182,23,207,31,168,941],[2454,1175,2307,1334,3171,136,1973,3073,1072,1834,49,23,225,889,1178,69,64,3367,1171,2632,882,1972,890,2227,63,894,175,75,998],[3096,2454,3368,2472,875,32,1832,1551,882,3097,1972,890,77,63,889],[2198,889,1834,2564,1973],[894,3097,893,2559],[2307,3096,3366,3369,3370,2472,875,32,1832,1551,882,3371,127,126,1169,1973,1972,1834,890,889,63],[142,141,1178,1073,225,227,1292],[1834,3348,87,1034,2565,1169,1836,24,126,1150,882,1835],[3373,135,3171,1174,225,3374,889,935,66],[2596,2595,2598,1908],[2596,2595,2598,1904],[2596,2595,2598,1896],[2593,2592,1858],[2593,2592,1860],[2593,2592,1861],[2593,2592,1862],[2592,2595,702],[2592,2595,705],[2592,2595,706],[2592,2595,678],[2592,2595,704],[2592,2595,679],[2592,2595,712],[2592,2595,684],[2592,2595,682],[2596,2595,2598,1907],[2596,2595,2598,1909],[2596,2595,2598,1897],[2593,2592,1863],[2592,2595,703],[2592,2595,676],[2592,2595,675],[2593,2592,2596,2595,2597,1432],[2592,2595,694],[2593,2596,2597,800],[2593,2596,2597,779],[2593,2596,2597,776],[2593,2596,2597,825],[2593,2596,2597,829],[2593,2596,2597,819],[2593,2596,2597,820],[2593,2596,2597,778],[2593,2596,2597,826],[2592,2595,2598,2597,1214],[2598,2597,610],[2593,2596,2597,830],[2593,2596,2597,780],[2593,2596,2597,824],[2593,2596,2597,818],[2593,2596,2597,764],[2593,2596,2597,773],[2593,2596,2597,777],[2593,2592,2596,2595,2597,1227],[2593,2592,2596,2595,2597,1340],[2598,2595,2596,2592,2593,2470],[2592,2595,2598,2597,1192],[2592,2595,2598,2597,1329],[2592,2595,2598,2597,1383],[2592,2595,2598,2597,1268],[2592,2598,2595,2597,861],[2597,2598,2595,2592,2431],[2598,2597,620],[2593,2592,2596,2595,2597,1248],[2593,2592,2596,2595,2597,1190],[2593,2596,2597,760],[2593,2596,2597,762],[2593,2596,2597,823],[2593,2596,2597,775],[2593,2596,2597,832],[2593,2596,2597,792]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk18 : checkLearnList db 3337 learnChunk18 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk19 : List (List Nat) := [[2593,2592,1853],[2593,2592,2596,2595,2597,1536],[2593,2592,2596,2595,2597,1456],[2593,2592,2596,2595,2598,2597,1247],[2593,2596,2597,821],[2593,2596,2597,822],[2593,2596,2597,757],[2592,2595,707],[2598,2595,2596,2592,2593,2555],[2598,2595,2596,2592,2593,2589],[1834,3348,1034,1169,1836,24,882,1793,15,875],[3364,3365,3265,591,590,589,588,587,3363,3426,3427,2902,842,3382,672,3377,2307,3372,1168,3155,1035,3373,3375,2626,126,3447,889,66,67,935,2627,225,1174],[3364,3265,3426,3427,2902,842,587,588,590,591,3448,478,369,3379],[3449,3364,3363,3329,3265,3426,3427,2902,842,3446,595,593,459,462,749,3393],[140,2526,1014,938,142,225,1178],[1178,176,2651,903,128],[1175,2454,1014,3171,2472,3452,2632,1013,1834,23,889,882,1830,126,874],[2198,2564,889],[2307,3451,2472,1334,1834,1013,1835,2632,32,1178,234,225,2527,96,2651,926,127,1169,3452,77,176,1149,1139,1836,68,189,1070,884,1837,1128,41,883,203,2188,1442,890,1573],[894,874,22],[2307,3451,3453,3089,3454,2472,3455,889,68,66,67,935,225,1178,2649,3456,127,63,1149],[894,893,874,2559,23],[2307,3451,3453,3089,3457,2524,1834,889,68,67,2198,3458,127,63,1149],[140,142,1178,225,2527,938,935,889,66],[225,2527,935,889,66],[3460,3461,1178,1174,226,3171,2626,126,1016,3348,889,66,67,3218,935,182],[135,1770,64,1836,884,3086,902,890,78],[1834,889,63,31,69,128,1176,168,23,3367,890,938,935,125,86,941,884,199,2127,883],[3426,3427,2902,3364,1334,3363,3329,3265,848,847,842,3449,3450,3423,3401,3403,2307,672,671,354,355,533,3459,1168,3155,3460,3462,2524,1834,49,31,889,3463,2626,3464,1174,38,2602],[3364,3363,3465,673,953,980,3329,3265,3426,3427,2902,847,842,587,588,590,3413,460,462,3381],[3363,3329,3265,3426,3427,2902,847,3364,3465,980,953,673,3466,3402,459,461,462,3378],[3426,3427,2902,842,3329,3265,3467,457,3445,465,464,846,588,336,361,3390],[2486,2546,877,2473,3171,894,2472,2651,1178,2632,2649,2493,1062,40,175,1073],[2954,40,1837,1070],[106,116,1459],[1134,2483,1834,3469,3155,3348,1176,128,1169,1168,2307,1334,140,142,1178,234,225,96,201,938,926,141,3171,1073,893,227,177,1575,2493,1835,3470,883,885,1773,1551,1793,1837,78,3471,1510,59,943,184,1787,1327,923,195,157,1440],[3426,3427,2902,842,3329,3265,3467,457,3445,2483,1834,465,464,1134,3363,846,980,351,3390,3469,3155,3348,1169,1176,128,3472,894,2626,177,136,1615],[3329,3265,3426,3427,2902,847,842,3363,3467,465,468,457,3446,3445,3468,3473,3408,673,352,670,3380],[3265,3426,3427,2902,847,846,3420,3474,458,463,473,470,469,3329,3398,3421,3166,3436],[279,980,752,3394],[3265,3426,3427,2902,3474,463,473,471,469,847,846,3420,3475,3476,3392,3376,285],[3477,3265,3426,3427,2902,3474,458,470,469,3329,846,588,1433,3400],[3477,3265,3426,3427,2902,3474,458,463,470,469,3329,847,846,3416,3397,592],[1450,1445,41,2307,141,2709,1787,1044,885,889,2527,96,1837,2485,1171,1773,143,1156,1836,3471,1062,2796,1441,32,86,59,892,944,199],[2307,140,3480,1042,2130,938,1834,225,889,1178,65,69,142,1168,143,68,1156],[3477,3265,3426,3427,2902,3474,458,470,469,3329,846,1450,3478,3479,987,1445,3400,41,3481,876,1830,889,1834,1041,2130,17,1571,1175,2527,2008,1552,1167],[3482,3477,3265,3426,3427,2902,3474,473,472,470,842,587,588,591,3437],[1623,141,1168,1175,2454,1069,1044,2773,143,2516,1837,2463,893,168,1171,202,904,2980,33,884,1836,1156,1579,96,889],[143,68,1579],[3484,1042,2130,1834,889,3485,3155,207,1457,938,149],[2516,17,893,894,2635,876,1178,1833,1606,22,2659],[1320,2416,3486,1007,72,889,1834,1041,1837,2130,160,3035,1350,3036,93,3487,1571,1175,2527,96,2635,1171,892,3325,202,876,1069,1606,200,884],[3477,3265,3426,3427,2902,3474,458,463,470,469,3329,847,846,3482,3483,3479,3436,592,3400,2416,1320,3486,1007,72,889,1834,1041,2130,1837,3488,3155,2527,1571,17,3487,876,3036,2127],[3489,3265,3426,3427,2902,3474,458,470,469,3329,846,980,276,752,3390],[141,1044,1834,3138,96,1041,1169,1176,1837,177,25,1153,891,1835,882,3251,126,893],[2416,2526,141,1168,3155,1073,142,207,1457,209,1072,134,3491,889,935,66],[175,891,63,76,893,167,2770,993],[32,2543],[1834,889,69,65,1830,2416,143,68,1073,1615,2463,209,1457,207,1171,3493,3494,882,23,2014,2454,1549],[3492,1042,2130,1834,889,65,69,3495,1168,142,67,1153],[3142,2564,1169,127,893,894,2559],[68,1571,1175,2651,67,127,63,1149],[3496,3497,889,1830,68,876,3109,2014,3498,69,2209,882,126,894,2651,175,1044],[3496,2416,3499,1168,3155,207,1457,209,1615,1072,134,2626,3325,126,876,2014,40,882,1070,3247,1837],[3490,3489,3477,3265,3426,3427,2902,3474,473,472,470,842,587,588,591,3395,3496,3500,1042,2130,1834,889,1830,69,876,2209,1833,2014,38,882,1044,175,894,891,63],[2526,141,1168,3155,1044,3151,3460,201,889,988,66,207,935],[3502,1042,2130,1834,889,3485,1168,3155,142,1178,38,2602],[3501,3490,3477,3265,3426,3427,2902,3474,458,463,473,471,469,3329,847,3418,3378,595],[3503,1834,2564,2472,2475,126,127,1169,1332,182,1457,926,184,26,882,2632,1178,903,176],[3503,3505,889,66,935,182,1169,2454,127,3454,2475],[3348,2527,1176,1571,3171,128,2475],[2241,3503,3506,1168,3155,3507,889,1830,66,67,876,1833,1606,2029,2475,126,63,971],[3426,3427,2902,3265,3474,469,471,473,463,3477,3489,3490,3501,3504,673,3503,3393,3508,1042,2130,1834,889,1830,69,876,2127,1833,1606,2890,38,884,1044,1178,200,39,892,988,969,86,208,935,1171,207],[3509,3426,3427,2902,847,846,3430,848,3419,3440,842,357,367,369,368,1433,340,521,3387,3414,299],[3509,3426,3427,2902,847,846,3430,3439,573],[3426,3427,2902,847,846,3509,3419,3004,848,3440,3430,3510,3511,3409,3435,336],[3512,3426,3427,2902,848,847,846,3509,3419,3440,3425,3433,3406,3441,3438,3429,377,299,3383],[3426,3427,2902,848,847,846,3509,3419,3440,842,3512,3425,3441,3406,3433,924,3513,374,376,375,3387,529,299],[3426,3427,2902,847,846,3509,3419,848,3430,3425,3514,3440,3383,303,293,3387,3415,483],[3514,3426,3427,2902,848,847,846,3509,3419,3440,3430,3425,3515,294,304,306,3415,3444,377],[3516,3514,920,3426,3427,2902,848,847,846,3509,3419,3440,842,357,367,368,1433,340,525,3387,303],[3426,3427,2902,847,846,3509,3419,848,3517,3425,3514,3440,293,292,3384],[3426,3427,2902,847,846,3509,3419,848,3517,3425,3516,3514,3440,3518,3415,374,3387,3385,303],[3514,3426,3427,2902,848,847,846,3509,3419,3440,3516,3517,3425,3519,375,294,3415],[3520,3426,3427,2902,848,847,846,3509,3419,3440,3432,3404,3511],[2343,3116,895],[2303,132,895,124,123,901],[2483,1134,1834,1041,17,3121,1034,1836,1837,2130,1418,141,1044,96,3522,3523,875,899,1832,3100,1551,1793,882,126,187,895,142,1549,1153,1119,34,926,207,225,951,111,1426,115,913,149,147,997,1282,76,153,1086],[3509,3426,3427,2902,847,846,3430,3520,3514,848,3419,3440,3521,1134,2483,360,1834,3387,3385,1041,1034,295,17,3431,3524,876,3100,40,875,2935,136],[3509,3426,3427,2902,847,846,3430,3439,601],[1834,3151,3138,2130,1034,1013,1037,1016,1836,1793,134,126,875,895,3089],[65,132,64,892],[3527,889,1830,65,3528,875,1551,874,124,63,891],[1834,3142,1041,1013,1016,1837,3247,126,895],[3509,3426,3427,2902,847,846,3430,3514,848,3419,3440,842,336,344,345,346,527,525,3526,3163,3529,3129,1035,3530,889,1830,876,3136,1833,134,64,1037,892,201,3141],[3509,3426,3427,2902,847,846,3430,3531,3521,3525,361],[3532,3426,3427,2902,848,847,846,3509,3419,3440,3520,3425,3407,3442,3514,3438,3429,483,296,3383],[3532,3426,3427,2902,848,847,846,3509,3419,3440,3520,3425,3407,3442,3514,483,295,3387],[1126,2483,1834,1041,1837,2130,1134,141,143,3522,1044,2935,3348,77,176,96,1127,1132,203,901,169,2980,1187,2796,24,1052,881,1839,2954,1138,926,43,182,943],[134,136,2796,2935,40]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk19 : checkLearnList db 3437 learnChunk19 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk20 : List (List Nat) := [[1044,225,925,997,149],[1833,1837,43,59,1142,1461,88],[2796,1064,40,1189,2935,39,33,2493,175,901,169,1187,24,1052,1839,3538,943,944,166],[3533,3426,3427,2902,3532,848,847,846,3509,3419,3440,3520,3425,3442,1134,3514,2483,1834,1041,17,1837,2130,1418,3407,3443,3534,3385,3384,1126,3535,876,2945,1833,2954,66,68,1132,926,2988,203,3536,3537,3539,213,1112,232,1378,148,925,227,1189,2935,39,33,2980,1062,880,2089],[3426,3427,2902,848,847,846,3509,3419,3440,3514,3520,3532,3425,3442,3407,3533,3540,296,378,298,3396],[3509,3426,3427,2902,847,846,3430,848,3419,3440,3412,3434,3439,573],[3541,3426,3427,2902,848,847,846,3509,3419,3440,842,3430,3542,369,367,368,531,521,289],[3541,3426,3427,2902,848,847,846,3509,3419,3440,842,3543,3410,3405,261,262,263,519],[3426,3427,2902,2483,1834,1134,3541,848,847,846,3509,3419,3440,842,3430,362,360,363,529,531,1973,1034,1013,3171,1836,1793,875,3089,3096,899,3348,1016,895,126],[2483,1135,1132,96],[3426,3427,2902,842,848,847,846,3509,3419,3440,3541,3544,3545,3410,3446,2483,1134,1126,3424,3169,2343,1100,2961,67,69,68,2965,2988,171,3546,203,179,901],[3509,3426,3427,2902,847,846,3419,3541,848,3545,3410,3438,842,3440,3446,2483,1834,1134,1973,1034,270,272,3171,2516,1836,531,1100,1623,1934,2961,875,69,67,1551,2581,3546,2965,179,901,881,30],[3541,3426,3427,2902,848,847,846,3509,3419,3440,842,268,266,530],[3541,3426,3427,2902,848,847,846,3509,3419,3440,842,3544,3545,3410,3547,3548,3549,3389,273,275,530],[3541,3509,3426,3427,2902,847,846,3439,255],[3541,3426,3427,2902,1126,3550,2450,1834,2130,2526,848,847,846,3509,3419,3440,3430,367,372,373,3530,3551,3417,3411,659],[203,201,1127],[3541,883,3426,3427,2902,1100,134,135,2633,2361,1189,1073,886,39,1831,77,1065,1101,175,171,901],[77,74,1101,901,179],[3426,3427,2902,1100,2420,2450,1126,2988,3554,887,3555,886,126,127,1068,1667,25],[3426,3427,2902,2450,1834,1041,1100,2420,3509,847,846,3541,255,3429,1126,2130,2526,1837,1571,96,1128,3553,3556,1836,2324,884,1187,134,25,887,87,3555,1127,886,126,1065,1835,2965,171,179,901],[3541,3426,3427,2902,1835,39,1396,1189,2800,2633],[74,901,1831,3541,3426,3427,2902,3558,1065,175,76,1073,1396,177,88,1185],[149,147,1206],[1386,1833,1837,175,1065,39,53,909,208,1300,1206,233,184,1384,905,61],[1831,94,83,1021,1006,156,160,1308],[3541,3426,3427,2902,1126,1100,2450,1834,1041,2420,3557,2343,17,2130,3171,886,887,3562,2526,876,1833,74,1831,3509,847,846,255,3429,1076,162,154,1837,1061,3555,901,3559,93,1836,2324,884,1187,1185,2800,88,1377,3560,3561],[1835,88,1065,1185,175,177,1073],[1831,2800,76,884,1065,40,39,1189],[74,1831,3541,3426,3427,2902,1396,3564,1059,198,82,1381],[3509,3426,3427,2902,847,846,3541,255,3429,1100,1126,2450,1834,2130,2526,1041,1837,2420,1076,154,3557,2343,17,3171,162,886,876,887,77,1833,87,1101,1127,3562,3563,203,3565,1377,200,884,3566,1836],[22,1189,1073,39,175,1065],[68,72,160,1385],[3426,3427,2902,1126,3567,68,2988,2450,1100,67,2965,171,3541,1834,2130,2526,1830,876,1833,3509,847,846,255,3429,1382,2198,66,1041,1837,1061,901,223,179,22,3568,2633,177,239,1149,3569,1006,83,1377,175,1065,39,1384,61,1375,148,147,1299,1221,154,214,1082],[3568,177],[67,3541,3426,3427,2902,156,71,1415],[1126,1612,1378,1065,188],[3426,3427,2902,1126,3567,68,2988,3570,203,2450,1100,67,2965,171,3541,1834,2130,2526,1830,876,1833,3509,847,846,255,3429,1382,2198,66,1041,1837,890,1078,1149,3571,1059,198,3572,1021,94,1377,200,884,40,57,1189,39,3573,2040],[3568,3571,40,1185,884,202,200,1069],[1189,1069,40,200,884],[3426,3427,2902,1126,3567,68,2988,2450,1100,67,2965,171,3541,1834,2130,2526,1830,876,1833,3509,847,846,255,3429,1382,2198,66,1041,1837,3570,203,3574,1831,3575,1059,198,82,1380,3576,202,1185,1150,1612,3562,57,1377,884,200],[68,63,127,1149],[3550,3541,3426,3427,2902,848,847,846,3509,3419,3440,1126,2450,1834,1041,2130,1837,2526,3552,3410,3424,255,257,256,1100,3429,3386,3567,1830,68,66,67,2198,876,2988,2965,1833,171,3578,3577,1832,2012,1551,1793,890,1061,901,1065,223,179,175,3569,1377,1006,83],[3541,3426,3427,2902,847,846,3509,3419,2995,3551],[3426,3427,2902,847,846,3509,3419,3541,848,3580,3410,3440,842,527,282,3399,3411,284],[3541,2130,2526,1041,1837,3247,3509,3426,3427,2902,847,846,3430,1034,3096,876,2014,3100,40,882,875,1073,3171,134,3099,175,1571,1037,41,201,926,901,207,171,1495],[1834,2130,3426,3427,2902,847,846,3509,3419,3541,848,3580,3410,3440,842,2526,3142,3530,3581,1100,1101,3582,3399,526,282],[3509,3426,3427,2902,847,846,3430,3541,283,582,3399],[3426,3427,2902,889,1834,1034,1836,1041,1837,2130,1100,3509,847,846,3430,3541,3171,134,135,1571,1037,96,3106,87,201,1101,1150,883,2633,1835,2014,1189,1073,882,142,175,1128,901,41,171,926,1495,207],[3426,3427,2902,889,1834,1034,1836,1041,1837,3509,847,846,3430,3541,3585,899,875,3348,87,17,1101,1119,1571,171,96,201,901,883,179,14,1128],[1044,201,225,901,1228,179],[3426,3427,2902,889,1834,2130,1041,1100,3509,847,846,3430,3541,1034,1836,3586,1832,1551,3100,1793,33,882,1188,1072,126,135,167,886,899,1119,77,34,1101,926,3587,200,175,901],[3426,3427,2902,847,846,3509,3419,3541,848,3580,3410,3440,842,3399,526,282],[3509,3426,3427,2902,847,846,3419,3541,848,3580,3410,3430,3584,3581,1100,3589,2497,1834,3583,2130,3588,1830,2171,1549,3100],[3550,3541,3426,3427,2902,848,847,846,3509,3419,3440,3579,3580,3410,3430,3590,3417,279,278,276,368,3411],[3509,3426,3427,2902,847,846,3430,360],[3591,3550,3541,3426,3427,2902,848,847,846,3509,3419,3440,483,3592,3410,3424,742,255,257,379,3391],[3593,3591,3550,3541,3426,3427,2902,848,847,846,3509,3419,3440,3430,740,361,362,3551,3388,283,280,284,3428],[3541,3426,3427,2902,848,847,846,3509,3419,3440,3550,3591,3594,3410,742,255,257,256,3386],[2902,846,847,848,3509,3419,3541,3595,3425,3422,3430,3439,754,344,264,3549],[3427,3596],[3426,3597],[3598,839],[3598,3599,856]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk20 : checkLearnList db 3537 learnChunk20 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem refute_min (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hT3 : ∀ t ∈ T, t.card = 3)
    (hdeg : ∀ a : Fin 7, (Pset.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5)
    (htri : G.CliqueFree 3)
    (hapart : ∀ i j, G.Adj i j → Disjoint (L i) (L j))
    (hhall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (hmin : ∀ g : Fin 24, codeT T ≤ codeT (mapT g T)) : False := by
  have h0 := all_base_sat T G L hT3 hdeg htri hapart hhall hcover hmin
  have h1 := checkLearnList_sound (evalVar T G L hcover) db learnChunk0 1537 h0 learnOk0
  have h2 := checkLearnList_sound (evalVar T G L hcover) db learnChunk1 1637 h1 learnOk1
  have h3 := checkLearnList_sound (evalVar T G L hcover) db learnChunk2 1737 h2 learnOk2
  have h4 := checkLearnList_sound (evalVar T G L hcover) db learnChunk3 1837 h3 learnOk3
  have h5 := checkLearnList_sound (evalVar T G L hcover) db learnChunk4 1937 h4 learnOk4
  have h6 := checkLearnList_sound (evalVar T G L hcover) db learnChunk5 2037 h5 learnOk5
  have h7 := checkLearnList_sound (evalVar T G L hcover) db learnChunk6 2137 h6 learnOk6
  have h8 := checkLearnList_sound (evalVar T G L hcover) db learnChunk7 2237 h7 learnOk7
  have h9 := checkLearnList_sound (evalVar T G L hcover) db learnChunk8 2337 h8 learnOk8
  have h10 := checkLearnList_sound (evalVar T G L hcover) db learnChunk9 2437 h9 learnOk9
  have h11 := checkLearnList_sound (evalVar T G L hcover) db learnChunk10 2537 h10 learnOk10
  have h12 := checkLearnList_sound (evalVar T G L hcover) db learnChunk11 2637 h11 learnOk11
  have h13 := checkLearnList_sound (evalVar T G L hcover) db learnChunk12 2737 h12 learnOk12
  have h14 := checkLearnList_sound (evalVar T G L hcover) db learnChunk13 2837 h13 learnOk13
  have h15 := checkLearnList_sound (evalVar T G L hcover) db learnChunk14 2937 h14 learnOk14
  have h16 := checkLearnList_sound (evalVar T G L hcover) db learnChunk15 3037 h15 learnOk15
  have h17 := checkLearnList_sound (evalVar T G L hcover) db learnChunk16 3137 h16 learnOk16
  have h18 := checkLearnList_sound (evalVar T G L hcover) db learnChunk17 3237 h17 learnOk17
  have h19 := checkLearnList_sound (evalVar T G L hcover) db learnChunk18 3337 h18 learnOk18
  have h20 := checkLearnList_sound (evalVar T G L hcover) db learnChunk19 3437 h19 learnOk19
  have h21 := checkLearnList_sound (evalVar T G L hcover) db learnChunk20 3537 h20 learnOk20
  have hempty := h21 3600 (by decide)
  rw [last_empty] at hempty
  obtain ⟨_, hl, _⟩ := hempty
  cases hl

end R38H4H3H4H3

theorem OMA.solution :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
  unfold OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3
  intro T
  dsimp only
  intro hTcard hT3 hdeg hex
  obtain ⟨G, L, htri, hapart, hhall, hcover⟩ := hex
  obtain ⟨g0, _, hg0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 24))
    (fun g => R38H4H3H4H3.codeT (R38H4H3H4H3.mapT g T)) Finset.univ_nonempty
  have htr := R38H4H3H4H3.transport_H3 g0 T hTcard hT3 hdeg G L htri hapart hhall hcover
  rcases htr with ⟨_, hT3', hdeg', htri', hapart', hhall', hcover'⟩
  refine R38H4H3H4H3.refute_min (R38H4H3H4H3.mapT g0 T) G (fun i => (L i).map (R38H4H3H4H3.aut7Perm g0).toEmbedding)
    hT3' hdeg' htri' hapart' hhall' hcover' ?_
  intro g
  obtain ⟨g3, hg3⟩ := R38H4H3H4H3.mapT_comp_mem g g0 T
  rw [hg3]
  exact hg0_min g3 (Finset.mem_univ g3)
