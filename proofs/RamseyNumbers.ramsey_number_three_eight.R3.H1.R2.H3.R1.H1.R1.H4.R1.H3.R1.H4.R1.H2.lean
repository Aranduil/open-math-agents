import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Kernel-checked pure-RUP LRAT refutation of H2 with full Aut(P) (order 12) lex symmetry breaking.
-/

open Finset SimpleGraph
open scoped Classical

namespace R38H4H3H4H2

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

def Pset : Finset (Finset (Fin 7)) := {{0,1},{0,6},{1,6},{2,6},{3,6},{4,6}}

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
  | 8 => 66
  | 9 => 68
  | 10 => 72
  | 11 => 80
  | 12 => 67
  | 13 => 69
  | 14 => 73
  | 15 => 81
  | 16 => 97
  | 17 => 70
  | 18 => 74
  | 19 => 82
  | 20 => 98
  | 21 => 76
  | 22 => 84
  | 23 => 100
  | 24 => 88
  | 25 => 104
  | 26 => 112
  | 27 => 7
  | 28 => 11
  | 29 => 19
  | 30 => 35
  | 31 => 13
  | 32 => 21
  | 33 => 37
  | 34 => 25
  | 35 => 41
  | 36 => 49
  | 37 => 14
  | 38 => 22
  | 39 => 38
  | 40 => 26
  | 41 => 42
  | 42 => 50
  | 43 => 28
  | 44 => 44
  | 45 => 52
  | 46 => 56
  | _ => 0

def nodeSet (u : Fin 47) : Finset (Fin 7) := decode7 (nodeMask u.val)
def candTriple (i : Fin 35) : Finset (Fin 7) := decode7 (nodeMask (12 + i.val))
def tMask (i : Nat) : Nat := nodeMask (12 + i)

def targetDeg : Nat → Nat
  | 0 => 3
  | 1 => 3
  | 2 => 4
  | 3 => 4
  | 4 => 4
  | 5 => 5
  | 6 => 1
  | _ => 0

def aut7Fun : Fin 12 → Fin 7 → Fin 7
  | ⟨0, _⟩ => ![0, 1, 2, 3, 4, 5, 6]
  | ⟨1, _⟩ => ![0, 1, 2, 4, 3, 5, 6]
  | ⟨2, _⟩ => ![0, 1, 3, 2, 4, 5, 6]
  | ⟨3, _⟩ => ![0, 1, 3, 4, 2, 5, 6]
  | ⟨4, _⟩ => ![0, 1, 4, 2, 3, 5, 6]
  | ⟨5, _⟩ => ![0, 1, 4, 3, 2, 5, 6]
  | ⟨6, _⟩ => ![1, 0, 2, 3, 4, 5, 6]
  | ⟨7, _⟩ => ![1, 0, 2, 4, 3, 5, 6]
  | ⟨8, _⟩ => ![1, 0, 3, 2, 4, 5, 6]
  | ⟨9, _⟩ => ![1, 0, 3, 4, 2, 5, 6]
  | ⟨10, _⟩ => ![1, 0, 4, 2, 3, 5, 6]
  | ⟨11, _⟩ => ![1, 0, 4, 3, 2, 5, 6]

def aut7Inv : Fin 12 → Fin 12
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
  | ⟨8, _⟩ => ⟨8, by decide⟩
  | ⟨9, _⟩ => ⟨10, by decide⟩
  | ⟨10, _⟩ => ⟨9, by decide⟩
  | ⟨11, _⟩ => ⟨11, by decide⟩

theorem aut7_left_inv : ∀ g : Fin 12, ∀ x : Fin 7, aut7Fun (aut7Inv g) (aut7Fun g x) = x := by
  decide +kernel

theorem aut7_right_inv : ∀ g : Fin 12, ∀ x : Fin 7, aut7Fun g (aut7Fun (aut7Inv g) x) = x := by
  decide +kernel

def aut7Perm (g : Fin 12) : Equiv.Perm (Fin 7) :=
  ⟨aut7Fun g, aut7Fun (aut7Inv g), aut7_left_inv g, aut7_right_inv g⟩

theorem aut7_fix6 : ∀ g : Fin 12, aut7Fun g 6 = 6 := by
  decide +kernel

def aut35 : Nat → Nat → Nat
  | 0 => fun
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 4
      | 5 => 5
      | 6 => 6
      | 7 => 7
      | 8 => 8
      | 9 => 9
      | 10 => 10
      | 11 => 11
      | 12 => 12
      | 13 => 13
      | 14 => 14
      | 15 => 15
      | 16 => 16
      | 17 => 17
      | 18 => 18
      | 19 => 19
      | 20 => 20
      | 21 => 21
      | 22 => 22
      | 23 => 23
      | 24 => 24
      | 25 => 25
      | 26 => 26
      | 27 => 27
      | 28 => 28
      | 29 => 29
      | 30 => 30
      | 31 => 31
      | 32 => 32
      | 33 => 33
      | 34 => 34
      | _ => 0
  | 1 => fun
      | 0 => 0
      | 1 => 1
      | 2 => 3
      | 3 => 2
      | 4 => 4
      | 5 => 5
      | 6 => 7
      | 7 => 6
      | 8 => 8
      | 9 => 10
      | 10 => 9
      | 11 => 11
      | 12 => 12
      | 13 => 14
      | 14 => 13
      | 15 => 15
      | 16 => 17
      | 17 => 16
      | 18 => 18
      | 19 => 20
      | 20 => 19
      | 21 => 21
      | 22 => 22
      | 23 => 24
      | 24 => 23
      | 25 => 26
      | 26 => 25
      | 27 => 27
      | 28 => 28
      | 29 => 30
      | 30 => 29
      | 31 => 31
      | 32 => 33
      | 33 => 32
      | 34 => 34
      | _ => 0
  | 2 => fun
      | 0 => 0
      | 1 => 2
      | 2 => 1
      | 3 => 3
      | 4 => 4
      | 5 => 6
      | 6 => 5
      | 7 => 7
      | 8 => 8
      | 9 => 9
      | 10 => 12
      | 11 => 13
      | 12 => 10
      | 13 => 11
      | 14 => 14
      | 15 => 16
      | 16 => 15
      | 17 => 17
      | 18 => 18
      | 19 => 19
      | 20 => 22
      | 21 => 23
      | 22 => 20
      | 23 => 21
      | 24 => 24
      | 25 => 25
      | 26 => 28
      | 27 => 29
      | 28 => 26
      | 29 => 27
      | 30 => 30
      | 31 => 31
      | 32 => 32
      | 33 => 34
      | 34 => 33
      | _ => 0
  | 3 => fun
      | 0 => 0
      | 1 => 3
      | 2 => 1
      | 3 => 2
      | 4 => 4
      | 5 => 7
      | 6 => 5
      | 7 => 6
      | 8 => 8
      | 9 => 10
      | 10 => 12
      | 11 => 14
      | 12 => 9
      | 13 => 11
      | 14 => 13
      | 15 => 17
      | 16 => 15
      | 17 => 16
      | 18 => 18
      | 19 => 20
      | 20 => 22
      | 21 => 24
      | 22 => 19
      | 23 => 21
      | 24 => 23
      | 25 => 26
      | 26 => 28
      | 27 => 30
      | 28 => 25
      | 29 => 27
      | 30 => 29
      | 31 => 31
      | 32 => 33
      | 33 => 34
      | 34 => 32
      | _ => 0
  | 4 => fun
      | 0 => 0
      | 1 => 2
      | 2 => 3
      | 3 => 1
      | 4 => 4
      | 5 => 6
      | 6 => 7
      | 7 => 5
      | 8 => 8
      | 9 => 12
      | 10 => 9
      | 11 => 13
      | 12 => 10
      | 13 => 14
      | 14 => 11
      | 15 => 16
      | 16 => 17
      | 17 => 15
      | 18 => 18
      | 19 => 22
      | 20 => 19
      | 21 => 23
      | 22 => 20
      | 23 => 24
      | 24 => 21
      | 25 => 28
      | 26 => 25
      | 27 => 29
      | 28 => 26
      | 29 => 30
      | 30 => 27
      | 31 => 31
      | 32 => 34
      | 33 => 32
      | 34 => 33
      | _ => 0
  | 5 => fun
      | 0 => 0
      | 1 => 3
      | 2 => 2
      | 3 => 1
      | 4 => 4
      | 5 => 7
      | 6 => 6
      | 7 => 5
      | 8 => 8
      | 9 => 12
      | 10 => 10
      | 11 => 14
      | 12 => 9
      | 13 => 13
      | 14 => 11
      | 15 => 17
      | 16 => 16
      | 17 => 15
      | 18 => 18
      | 19 => 22
      | 20 => 20
      | 21 => 24
      | 22 => 19
      | 23 => 23
      | 24 => 21
      | 25 => 28
      | 26 => 26
      | 27 => 30
      | 28 => 25
      | 29 => 29
      | 30 => 27
      | 31 => 31
      | 32 => 34
      | 33 => 33
      | 34 => 32
      | _ => 0
  | 6 => fun
      | 0 => 0
      | 1 => 5
      | 2 => 6
      | 3 => 7
      | 4 => 8
      | 5 => 1
      | 6 => 2
      | 7 => 3
      | 8 => 4
      | 9 => 9
      | 10 => 10
      | 11 => 11
      | 12 => 12
      | 13 => 13
      | 14 => 14
      | 15 => 15
      | 16 => 16
      | 17 => 17
      | 18 => 18
      | 19 => 25
      | 20 => 26
      | 21 => 27
      | 22 => 28
      | 23 => 29
      | 24 => 30
      | 25 => 19
      | 26 => 20
      | 27 => 21
      | 28 => 22
      | 29 => 23
      | 30 => 24
      | 31 => 31
      | 32 => 32
      | 33 => 33
      | 34 => 34
      | _ => 0
  | 7 => fun
      | 0 => 0
      | 1 => 5
      | 2 => 7
      | 3 => 6
      | 4 => 8
      | 5 => 1
      | 6 => 3
      | 7 => 2
      | 8 => 4
      | 9 => 10
      | 10 => 9
      | 11 => 11
      | 12 => 12
      | 13 => 14
      | 14 => 13
      | 15 => 15
      | 16 => 17
      | 17 => 16
      | 18 => 18
      | 19 => 26
      | 20 => 25
      | 21 => 27
      | 22 => 28
      | 23 => 30
      | 24 => 29
      | 25 => 20
      | 26 => 19
      | 27 => 21
      | 28 => 22
      | 29 => 24
      | 30 => 23
      | 31 => 31
      | 32 => 33
      | 33 => 32
      | 34 => 34
      | _ => 0
  | 8 => fun
      | 0 => 0
      | 1 => 6
      | 2 => 5
      | 3 => 7
      | 4 => 8
      | 5 => 2
      | 6 => 1
      | 7 => 3
      | 8 => 4
      | 9 => 9
      | 10 => 12
      | 11 => 13
      | 12 => 10
      | 13 => 11
      | 14 => 14
      | 15 => 16
      | 16 => 15
      | 17 => 17
      | 18 => 18
      | 19 => 25
      | 20 => 28
      | 21 => 29
      | 22 => 26
      | 23 => 27
      | 24 => 30
      | 25 => 19
      | 26 => 22
      | 27 => 23
      | 28 => 20
      | 29 => 21
      | 30 => 24
      | 31 => 31
      | 32 => 32
      | 33 => 34
      | 34 => 33
      | _ => 0
  | 9 => fun
      | 0 => 0
      | 1 => 7
      | 2 => 5
      | 3 => 6
      | 4 => 8
      | 5 => 3
      | 6 => 1
      | 7 => 2
      | 8 => 4
      | 9 => 10
      | 10 => 12
      | 11 => 14
      | 12 => 9
      | 13 => 11
      | 14 => 13
      | 15 => 17
      | 16 => 15
      | 17 => 16
      | 18 => 18
      | 19 => 26
      | 20 => 28
      | 21 => 30
      | 22 => 25
      | 23 => 27
      | 24 => 29
      | 25 => 20
      | 26 => 22
      | 27 => 24
      | 28 => 19
      | 29 => 21
      | 30 => 23
      | 31 => 31
      | 32 => 33
      | 33 => 34
      | 34 => 32
      | _ => 0
  | 10 => fun
      | 0 => 0
      | 1 => 6
      | 2 => 7
      | 3 => 5
      | 4 => 8
      | 5 => 2
      | 6 => 3
      | 7 => 1
      | 8 => 4
      | 9 => 12
      | 10 => 9
      | 11 => 13
      | 12 => 10
      | 13 => 14
      | 14 => 11
      | 15 => 16
      | 16 => 17
      | 17 => 15
      | 18 => 18
      | 19 => 28
      | 20 => 25
      | 21 => 29
      | 22 => 26
      | 23 => 30
      | 24 => 27
      | 25 => 22
      | 26 => 19
      | 27 => 23
      | 28 => 20
      | 29 => 24
      | 30 => 21
      | 31 => 31
      | 32 => 34
      | 33 => 32
      | 34 => 33
      | _ => 0
  | 11 => fun
      | 0 => 0
      | 1 => 7
      | 2 => 6
      | 3 => 5
      | 4 => 8
      | 5 => 3
      | 6 => 2
      | 7 => 1
      | 8 => 4
      | 9 => 12
      | 10 => 10
      | 11 => 14
      | 12 => 9
      | 13 => 13
      | 14 => 11
      | 15 => 17
      | 16 => 16
      | 17 => 15
      | 18 => 18
      | 19 => 28
      | 20 => 26
      | 21 => 30
      | 22 => 25
      | 23 => 29
      | 24 => 27
      | 25 => 22
      | 26 => 20
      | 27 => 24
      | 28 => 19
      | 29 => 23
      | 30 => 21
      | 31 => 31
      | 32 => 34
      | 33 => 33
      | 34 => 32
      | _ => 0
  | _ => fun _ => 0

theorem aut35_lt : ∀ (g : Fin 12) (i : Fin 35), aut35 g.val i.val < 35 := by
  decide +kernel

def aut35Fin (g : Fin 12) (i : Fin 35) : Fin 35 :=
  ⟨aut35 g.val i.val, aut35_lt g i⟩

theorem aut35_spec : ∀ (g : Fin 12) (i : Fin 35),
    (candTriple (aut35Fin g i)).map (aut7Perm g).toEmbedding = candTriple i := by
  decide +kernel

theorem aut7_preserves_P : ∀ g : Fin 12,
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
  | 19 => (⟨0, by decide⟩, ⟨37, by decide⟩)
  | 20 => (⟨0, by decide⟩, ⟨38, by decide⟩)
  | 21 => (⟨0, by decide⟩, ⟨39, by decide⟩)
  | 22 => (⟨0, by decide⟩, ⟨40, by decide⟩)
  | 23 => (⟨0, by decide⟩, ⟨41, by decide⟩)
  | 24 => (⟨0, by decide⟩, ⟨42, by decide⟩)
  | 25 => (⟨0, by decide⟩, ⟨43, by decide⟩)
  | 26 => (⟨0, by decide⟩, ⟨44, by decide⟩)
  | 27 => (⟨0, by decide⟩, ⟨45, by decide⟩)
  | 28 => (⟨0, by decide⟩, ⟨46, by decide⟩)
  | 29 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 30 => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | 31 => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | 32 => (⟨1, by decide⟩, ⟨5, by decide⟩)
  | 33 => (⟨1, by decide⟩, ⟨7, by decide⟩)
  | 34 => (⟨1, by decide⟩, ⟨9, by decide⟩)
  | 35 => (⟨1, by decide⟩, ⟨10, by decide⟩)
  | 36 => (⟨1, by decide⟩, ⟨11, by decide⟩)
  | 37 => (⟨1, by decide⟩, ⟨13, by decide⟩)
  | 38 => (⟨1, by decide⟩, ⟨14, by decide⟩)
  | 39 => (⟨1, by decide⟩, ⟨15, by decide⟩)
  | 40 => (⟨1, by decide⟩, ⟨16, by decide⟩)
  | 41 => (⟨1, by decide⟩, ⟨21, by decide⟩)
  | 42 => (⟨1, by decide⟩, ⟨22, by decide⟩)
  | 43 => (⟨1, by decide⟩, ⟨23, by decide⟩)
  | 44 => (⟨1, by decide⟩, ⟨24, by decide⟩)
  | 45 => (⟨1, by decide⟩, ⟨25, by decide⟩)
  | 46 => (⟨1, by decide⟩, ⟨26, by decide⟩)
  | 47 => (⟨1, by decide⟩, ⟨31, by decide⟩)
  | 48 => (⟨1, by decide⟩, ⟨32, by decide⟩)
  | 49 => (⟨1, by decide⟩, ⟨33, by decide⟩)
  | 50 => (⟨1, by decide⟩, ⟨34, by decide⟩)
  | 51 => (⟨1, by decide⟩, ⟨35, by decide⟩)
  | 52 => (⟨1, by decide⟩, ⟨36, by decide⟩)
  | 53 => (⟨1, by decide⟩, ⟨43, by decide⟩)
  | 54 => (⟨1, by decide⟩, ⟨44, by decide⟩)
  | 55 => (⟨1, by decide⟩, ⟨45, by decide⟩)
  | 56 => (⟨1, by decide⟩, ⟨46, by decide⟩)
  | 57 => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | 58 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 59 => (⟨2, by decide⟩, ⟨5, by decide⟩)
  | 60 => (⟨2, by decide⟩, ⟨6, by decide⟩)
  | 61 => (⟨2, by decide⟩, ⟨7, by decide⟩)
  | 62 => (⟨2, by decide⟩, ⟨8, by decide⟩)
  | 63 => (⟨2, by decide⟩, ⟨10, by decide⟩)
  | 64 => (⟨2, by decide⟩, ⟨11, by decide⟩)
  | 65 => (⟨2, by decide⟩, ⟨12, by decide⟩)
  | 66 => (⟨2, by decide⟩, ⟨14, by decide⟩)
  | 67 => (⟨2, by decide⟩, ⟨15, by decide⟩)
  | 68 => (⟨2, by decide⟩, ⟨16, by decide⟩)
  | 69 => (⟨2, by decide⟩, ⟨18, by decide⟩)
  | 70 => (⟨2, by decide⟩, ⟨19, by decide⟩)
  | 71 => (⟨2, by decide⟩, ⟨20, by decide⟩)
  | 72 => (⟨2, by decide⟩, ⟨24, by decide⟩)
  | 73 => (⟨2, by decide⟩, ⟨25, by decide⟩)
  | 74 => (⟨2, by decide⟩, ⟨26, by decide⟩)
  | 75 => (⟨2, by decide⟩, ⟨28, by decide⟩)
  | 76 => (⟨2, by decide⟩, ⟨29, by decide⟩)
  | 77 => (⟨2, by decide⟩, ⟨30, by decide⟩)
  | 78 => (⟨2, by decide⟩, ⟨34, by decide⟩)
  | 79 => (⟨2, by decide⟩, ⟨35, by decide⟩)
  | 80 => (⟨2, by decide⟩, ⟨36, by decide⟩)
  | 81 => (⟨2, by decide⟩, ⟨40, by decide⟩)
  | 82 => (⟨2, by decide⟩, ⟨41, by decide⟩)
  | 83 => (⟨2, by decide⟩, ⟨42, by decide⟩)
  | 84 => (⟨2, by decide⟩, ⟨46, by decide⟩)
  | 85 => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | 86 => (⟨3, by decide⟩, ⟨5, by decide⟩)
  | 87 => (⟨3, by decide⟩, ⟨6, by decide⟩)
  | 88 => (⟨3, by decide⟩, ⟨7, by decide⟩)
  | 89 => (⟨3, by decide⟩, ⟨8, by decide⟩)
  | 90 => (⟨3, by decide⟩, ⟨9, by decide⟩)
  | 91 => (⟨3, by decide⟩, ⟨11, by decide⟩)
  | 92 => (⟨3, by decide⟩, ⟨12, by decide⟩)
  | 93 => (⟨3, by decide⟩, ⟨13, by decide⟩)
  | 94 => (⟨3, by decide⟩, ⟨15, by decide⟩)
  | 95 => (⟨3, by decide⟩, ⟨16, by decide⟩)
  | 96 => (⟨3, by decide⟩, ⟨17, by decide⟩)
  | 97 => (⟨3, by decide⟩, ⟨19, by decide⟩)
  | 98 => (⟨3, by decide⟩, ⟨20, by decide⟩)
  | 99 => (⟨3, by decide⟩, ⟨22, by decide⟩)
  | 100 => (⟨3, by decide⟩, ⟨23, by decide⟩)
  | 101 => (⟨3, by decide⟩, ⟨26, by decide⟩)
  | 102 => (⟨3, by decide⟩, ⟨27, by decide⟩)
  | 103 => (⟨3, by decide⟩, ⟨29, by decide⟩)
  | 104 => (⟨3, by decide⟩, ⟨30, by decide⟩)
  | 105 => (⟨3, by decide⟩, ⟨32, by decide⟩)
  | 106 => (⟨3, by decide⟩, ⟨33, by decide⟩)
  | 107 => (⟨3, by decide⟩, ⟨36, by decide⟩)
  | 108 => (⟨3, by decide⟩, ⟨38, by decide⟩)
  | 109 => (⟨3, by decide⟩, ⟨39, by decide⟩)
  | 110 => (⟨3, by decide⟩, ⟨42, by decide⟩)
  | 111 => (⟨3, by decide⟩, ⟨45, by decide⟩)
  | 112 => (⟨4, by decide⟩, ⟨5, by decide⟩)
  | 113 => (⟨4, by decide⟩, ⟨6, by decide⟩)
  | 114 => (⟨4, by decide⟩, ⟨7, by decide⟩)
  | 115 => (⟨4, by decide⟩, ⟨8, by decide⟩)
  | 116 => (⟨4, by decide⟩, ⟨9, by decide⟩)
  | 117 => (⟨4, by decide⟩, ⟨10, by decide⟩)
  | 118 => (⟨4, by decide⟩, ⟨12, by decide⟩)
  | 119 => (⟨4, by decide⟩, ⟨13, by decide⟩)
  | 120 => (⟨4, by decide⟩, ⟨14, by decide⟩)
  | 121 => (⟨4, by decide⟩, ⟨16, by decide⟩)
  | 122 => (⟨4, by decide⟩, ⟨17, by decide⟩)
  | 123 => (⟨4, by decide⟩, ⟨18, by decide⟩)
  | 124 => (⟨4, by decide⟩, ⟨20, by decide⟩)
  | 125 => (⟨4, by decide⟩, ⟨21, by decide⟩)
  | 126 => (⟨4, by decide⟩, ⟨23, by decide⟩)
  | 127 => (⟨4, by decide⟩, ⟨25, by decide⟩)
  | 128 => (⟨4, by decide⟩, ⟨27, by decide⟩)
  | 129 => (⟨4, by decide⟩, ⟨28, by decide⟩)
  | 130 => (⟨4, by decide⟩, ⟨30, by decide⟩)
  | 131 => (⟨4, by decide⟩, ⟨31, by decide⟩)
  | 132 => (⟨4, by decide⟩, ⟨33, by decide⟩)
  | 133 => (⟨4, by decide⟩, ⟨35, by decide⟩)
  | 134 => (⟨4, by decide⟩, ⟨37, by decide⟩)
  | 135 => (⟨4, by decide⟩, ⟨39, by decide⟩)
  | 136 => (⟨4, by decide⟩, ⟨41, by decide⟩)
  | 137 => (⟨4, by decide⟩, ⟨44, by decide⟩)
  | 138 => (⟨5, by decide⟩, ⟨6, by decide⟩)
  | 139 => (⟨5, by decide⟩, ⟨7, by decide⟩)
  | 140 => (⟨5, by decide⟩, ⟨8, by decide⟩)
  | 141 => (⟨5, by decide⟩, ⟨9, by decide⟩)
  | 142 => (⟨5, by decide⟩, ⟨10, by decide⟩)
  | 143 => (⟨5, by decide⟩, ⟨11, by decide⟩)
  | 144 => (⟨5, by decide⟩, ⟨12, by decide⟩)
  | 145 => (⟨5, by decide⟩, ⟨13, by decide⟩)
  | 146 => (⟨5, by decide⟩, ⟨14, by decide⟩)
  | 147 => (⟨5, by decide⟩, ⟨15, by decide⟩)
  | 148 => (⟨5, by decide⟩, ⟨17, by decide⟩)
  | 149 => (⟨5, by decide⟩, ⟨18, by decide⟩)
  | 150 => (⟨5, by decide⟩, ⟨19, by decide⟩)
  | 151 => (⟨5, by decide⟩, ⟨21, by decide⟩)
  | 152 => (⟨5, by decide⟩, ⟨22, by decide⟩)
  | 153 => (⟨5, by decide⟩, ⟨24, by decide⟩)
  | 154 => (⟨5, by decide⟩, ⟨27, by decide⟩)
  | 155 => (⟨5, by decide⟩, ⟨28, by decide⟩)
  | 156 => (⟨5, by decide⟩, ⟨29, by decide⟩)
  | 157 => (⟨5, by decide⟩, ⟨31, by decide⟩)
  | 158 => (⟨5, by decide⟩, ⟨32, by decide⟩)
  | 159 => (⟨5, by decide⟩, ⟨34, by decide⟩)
  | 160 => (⟨5, by decide⟩, ⟨37, by decide⟩)
  | 161 => (⟨5, by decide⟩, ⟨38, by decide⟩)
  | 162 => (⟨5, by decide⟩, ⟨40, by decide⟩)
  | 163 => (⟨5, by decide⟩, ⟨43, by decide⟩)
  | 164 => (⟨6, by decide⟩, ⟨9, by decide⟩)
  | 165 => (⟨6, by decide⟩, ⟨10, by decide⟩)
  | 166 => (⟨6, by decide⟩, ⟨11, by decide⟩)
  | 167 => (⟨6, by decide⟩, ⟨21, by decide⟩)
  | 168 => (⟨6, by decide⟩, ⟨22, by decide⟩)
  | 169 => (⟨6, by decide⟩, ⟨23, by decide⟩)
  | 170 => (⟨6, by decide⟩, ⟨24, by decide⟩)
  | 171 => (⟨6, by decide⟩, ⟨25, by decide⟩)
  | 172 => (⟨6, by decide⟩, ⟨26, by decide⟩)
  | 173 => (⟨6, by decide⟩, ⟨43, by decide⟩)
  | 174 => (⟨6, by decide⟩, ⟨44, by decide⟩)
  | 175 => (⟨6, by decide⟩, ⟨45, by decide⟩)
  | 176 => (⟨6, by decide⟩, ⟨46, by decide⟩)
  | 177 => (⟨7, by decide⟩, ⟨37, by decide⟩)
  | 178 => (⟨7, by decide⟩, ⟨38, by decide⟩)
  | 179 => (⟨7, by decide⟩, ⟨39, by decide⟩)
  | 180 => (⟨7, by decide⟩, ⟨40, by decide⟩)
  | 181 => (⟨7, by decide⟩, ⟨41, by decide⟩)
  | 182 => (⟨7, by decide⟩, ⟨42, by decide⟩)
  | 183 => (⟨7, by decide⟩, ⟨43, by decide⟩)
  | 184 => (⟨7, by decide⟩, ⟨44, by decide⟩)
  | 185 => (⟨7, by decide⟩, ⟨45, by decide⟩)
  | 186 => (⟨7, by decide⟩, ⟨46, by decide⟩)
  | 187 => (⟨8, by decide⟩, ⟨31, by decide⟩)
  | 188 => (⟨8, by decide⟩, ⟨32, by decide⟩)
  | 189 => (⟨8, by decide⟩, ⟨33, by decide⟩)
  | 190 => (⟨8, by decide⟩, ⟨34, by decide⟩)
  | 191 => (⟨8, by decide⟩, ⟨35, by decide⟩)
  | 192 => (⟨8, by decide⟩, ⟨36, by decide⟩)
  | 193 => (⟨8, by decide⟩, ⟨43, by decide⟩)
  | 194 => (⟨8, by decide⟩, ⟨44, by decide⟩)
  | 195 => (⟨8, by decide⟩, ⟨45, by decide⟩)
  | 196 => (⟨8, by decide⟩, ⟨46, by decide⟩)
  | 197 => (⟨9, by decide⟩, ⟨28, by decide⟩)
  | 198 => (⟨9, by decide⟩, ⟨29, by decide⟩)
  | 199 => (⟨9, by decide⟩, ⟨30, by decide⟩)
  | 200 => (⟨9, by decide⟩, ⟨34, by decide⟩)
  | 201 => (⟨9, by decide⟩, ⟨35, by decide⟩)
  | 202 => (⟨9, by decide⟩, ⟨36, by decide⟩)
  | 203 => (⟨9, by decide⟩, ⟨40, by decide⟩)
  | 204 => (⟨9, by decide⟩, ⟨41, by decide⟩)
  | 205 => (⟨9, by decide⟩, ⟨42, by decide⟩)
  | 206 => (⟨9, by decide⟩, ⟨46, by decide⟩)
  | 207 => (⟨10, by decide⟩, ⟨27, by decide⟩)
  | 208 => (⟨10, by decide⟩, ⟨29, by decide⟩)
  | 209 => (⟨10, by decide⟩, ⟨30, by decide⟩)
  | 210 => (⟨10, by decide⟩, ⟨32, by decide⟩)
  | 211 => (⟨10, by decide⟩, ⟨33, by decide⟩)
  | 212 => (⟨10, by decide⟩, ⟨36, by decide⟩)
  | 213 => (⟨10, by decide⟩, ⟨38, by decide⟩)
  | 214 => (⟨10, by decide⟩, ⟨39, by decide⟩)
  | 215 => (⟨10, by decide⟩, ⟨42, by decide⟩)
  | 216 => (⟨10, by decide⟩, ⟨45, by decide⟩)
  | 217 => (⟨11, by decide⟩, ⟨27, by decide⟩)
  | 218 => (⟨11, by decide⟩, ⟨28, by decide⟩)
  | 219 => (⟨11, by decide⟩, ⟨30, by decide⟩)
  | 220 => (⟨11, by decide⟩, ⟨31, by decide⟩)
  | 221 => (⟨11, by decide⟩, ⟨33, by decide⟩)
  | 222 => (⟨11, by decide⟩, ⟨35, by decide⟩)
  | 223 => (⟨11, by decide⟩, ⟨37, by decide⟩)
  | 224 => (⟨11, by decide⟩, ⟨39, by decide⟩)
  | 225 => (⟨11, by decide⟩, ⟨41, by decide⟩)
  | 226 => (⟨11, by decide⟩, ⟨44, by decide⟩)
  | 227 => (⟨12, by decide⟩, ⟨43, by decide⟩)
  | 228 => (⟨12, by decide⟩, ⟨44, by decide⟩)
  | 229 => (⟨12, by decide⟩, ⟨45, by decide⟩)
  | 230 => (⟨12, by decide⟩, ⟨46, by decide⟩)
  | 231 => (⟨13, by decide⟩, ⟨40, by decide⟩)
  | 232 => (⟨13, by decide⟩, ⟨41, by decide⟩)
  | 233 => (⟨13, by decide⟩, ⟨42, by decide⟩)
  | 234 => (⟨13, by decide⟩, ⟨46, by decide⟩)
  | 235 => (⟨14, by decide⟩, ⟨38, by decide⟩)
  | 236 => (⟨14, by decide⟩, ⟨39, by decide⟩)
  | 237 => (⟨14, by decide⟩, ⟨42, by decide⟩)
  | 238 => (⟨14, by decide⟩, ⟨45, by decide⟩)
  | 239 => (⟨15, by decide⟩, ⟨37, by decide⟩)
  | 240 => (⟨15, by decide⟩, ⟨39, by decide⟩)
  | 241 => (⟨15, by decide⟩, ⟨41, by decide⟩)
  | 242 => (⟨15, by decide⟩, ⟨44, by decide⟩)
  | 243 => (⟨16, by decide⟩, ⟨37, by decide⟩)
  | 244 => (⟨16, by decide⟩, ⟨38, by decide⟩)
  | 245 => (⟨16, by decide⟩, ⟨40, by decide⟩)
  | 246 => (⟨16, by decide⟩, ⟨43, by decide⟩)
  | 247 => (⟨17, by decide⟩, ⟨34, by decide⟩)
  | 248 => (⟨17, by decide⟩, ⟨35, by decide⟩)
  | 249 => (⟨17, by decide⟩, ⟨36, by decide⟩)
  | 250 => (⟨17, by decide⟩, ⟨46, by decide⟩)
  | 251 => (⟨18, by decide⟩, ⟨32, by decide⟩)
  | 252 => (⟨18, by decide⟩, ⟨33, by decide⟩)
  | 253 => (⟨18, by decide⟩, ⟨36, by decide⟩)
  | 254 => (⟨18, by decide⟩, ⟨45, by decide⟩)
  | 255 => (⟨19, by decide⟩, ⟨31, by decide⟩)
  | 256 => (⟨19, by decide⟩, ⟨33, by decide⟩)
  | 257 => (⟨19, by decide⟩, ⟨35, by decide⟩)
  | 258 => (⟨19, by decide⟩, ⟨44, by decide⟩)
  | 259 => (⟨20, by decide⟩, ⟨31, by decide⟩)
  | 260 => (⟨20, by decide⟩, ⟨32, by decide⟩)
  | 261 => (⟨20, by decide⟩, ⟨34, by decide⟩)
  | 262 => (⟨20, by decide⟩, ⟨43, by decide⟩)
  | 263 => (⟨21, by decide⟩, ⟨29, by decide⟩)
  | 264 => (⟨21, by decide⟩, ⟨30, by decide⟩)
  | 265 => (⟨21, by decide⟩, ⟨36, by decide⟩)
  | 266 => (⟨21, by decide⟩, ⟨42, by decide⟩)
  | 267 => (⟨22, by decide⟩, ⟨28, by decide⟩)
  | 268 => (⟨22, by decide⟩, ⟨30, by decide⟩)
  | 269 => (⟨22, by decide⟩, ⟨35, by decide⟩)
  | 270 => (⟨22, by decide⟩, ⟨41, by decide⟩)
  | 271 => (⟨23, by decide⟩, ⟨28, by decide⟩)
  | 272 => (⟨23, by decide⟩, ⟨29, by decide⟩)
  | 273 => (⟨23, by decide⟩, ⟨34, by decide⟩)
  | 274 => (⟨23, by decide⟩, ⟨40, by decide⟩)
  | 275 => (⟨24, by decide⟩, ⟨27, by decide⟩)
  | 276 => (⟨24, by decide⟩, ⟨30, by decide⟩)
  | 277 => (⟨24, by decide⟩, ⟨33, by decide⟩)
  | 278 => (⟨24, by decide⟩, ⟨39, by decide⟩)
  | 279 => (⟨25, by decide⟩, ⟨27, by decide⟩)
  | 280 => (⟨25, by decide⟩, ⟨29, by decide⟩)
  | 281 => (⟨25, by decide⟩, ⟨32, by decide⟩)
  | 282 => (⟨25, by decide⟩, ⟨38, by decide⟩)
  | 283 => (⟨26, by decide⟩, ⟨27, by decide⟩)
  | 284 => (⟨26, by decide⟩, ⟨28, by decide⟩)
  | 285 => (⟨26, by decide⟩, ⟨31, by decide⟩)
  | 286 => (⟨26, by decide⟩, ⟨37, by decide⟩)
  | 287 => (⟨27, by decide⟩, ⟨46, by decide⟩)
  | 288 => (⟨28, by decide⟩, ⟨45, by decide⟩)
  | 289 => (⟨29, by decide⟩, ⟨44, by decide⟩)
  | 290 => (⟨30, by decide⟩, ⟨43, by decide⟩)
  | 291 => (⟨31, by decide⟩, ⟨42, by decide⟩)
  | 292 => (⟨32, by decide⟩, ⟨41, by decide⟩)
  | 293 => (⟨33, by decide⟩, ⟨40, by decide⟩)
  | 294 => (⟨34, by decide⟩, ⟨39, by decide⟩)
  | 295 => (⟨35, by decide⟩, ⟨38, by decide⟩)
  | 296 => (⟨36, by decide⟩, ⟨37, by decide⟩)
  | _ => (⟨0, by decide⟩, ⟨0, by decide⟩)

def edgeEndpoints (i : Fin 297) : Fin 47 × Fin 47 := edgeEndpointsNat i.val

set_option maxRecDepth 4000 in
def edgeVarTree : OTree Nat :=
  .n (.n (.n (.o8 0 40 0 51 0 57 0 0) (.o8 35 41 44 52 0 58 0 0) (.o8 36 42 45 53 0 59 0 0) (.o8 37 43 46 0 0 60 0 0) (.o8 38 0 47 0 0 61 0 0) (.o8 39 0 48 0 54 62 0 0) (.o8 0 0 49 0 55 63 0 0) (.o8 0 0 50 0 56 0 0 0)) (.n (.o8 40 0 0 0 223 0 0 0) (.o8 0 0 0 0 224 0 0 0) (.o8 97 0 0 0 225 0 0 0) (.o8 124 0 0 0 226 228 0 0) (.o8 150 0 0 0 227 229 0 0) (.o8 175 0 0 0 0 230 0 0) (.o8 0 0 0 0 0 231 0 0) (.o8 0 0 0 222 0 0 0 0)) (.n (.o8 0 0 0 0 0 280 0 0) (.o8 75 0 0 0 0 0 0 0) (.o8 103 0 0 0 0 0 0 0) (.o8 130 0 0 0 0 281 0 0) (.o8 156 0 0 0 0 0 0 0) (.o8 0 0 0 0 278 0 0 0) (.o8 0 0 0 0 279 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 51 0 0 0 0 0 0 0) (.o8 79 0 0 0 312 0 0 0) (.o8 107 0 0 0 0 0 0 0) (.o8 0 0 0 310 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 188 0 0 0 0 0 0 0) (.o8 205 0 0 311 0 0 0 0) (.o8 0 0 0 0 313 0 0 0)) (.n (.o8 0 223 0 0 0 0 0 0) (.o8 83 0 0 316 0 327 0 0) (.o8 0 245 286 0 0 0 0 0) (.o8 140 0 0 0 0 0 0 0) (.o8 0 0 295 0 0 0 0 0) (.o8 193 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 57 0 280 0 0 0 0 0) (.o8 0 238 0 0 328 0 0 0) (.o8 116 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 197 266 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 215 0 309 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0))) (.n (.n (.o8 35 0 75 79 83 0 0 0) (.o8 0 69 0 80 84 0 0 0) (.o8 64 70 0 81 85 0 0 0) (.o8 65 71 0 0 86 88 0 0) (.o8 66 0 0 0 87 89 0 0) (.o8 67 72 76 0 0 90 0 0) (.o8 0 73 77 0 0 91 0 0) (.o8 68 74 78 82 0 0 0 0)) (.n (.o8 41 0 0 0 0 238 0 0) (.o8 69 0 0 0 0 239 0 0) (.o8 0 0 0 0 235 240 0 0) (.o8 125 0 0 0 236 0 0 0) (.o8 151 0 0 232 237 0 0 0) (.o8 176 0 0 233 0 0 0 0) (.o8 199 0 0 234 0 241 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 44 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 282 0 0 0) (.o8 131 0 0 0 283 0 0 0) (.o8 157 0 0 0 284 0 0 0) (.o8 183 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 285 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 52 0 0 0 316 0 0 0) (.o8 80 0 0 0 0 0 0 0) (.o8 108 0 0 0 0 0 0 0) (.o8 0 0 0 314 0 0 0 0) (.o8 162 0 0 0 0 0 0 0) (.o8 0 0 0 315 0 0 0 0) (.o8 206 0 0 0 317 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 224 0 312 0 328 0 0) (.o8 84 0 0 0 0 0 0 0) (.o8 0 246 287 0 0 0 0 0) (.o8 141 256 291 0 0 0 0 0) (.o8 167 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 58 0 0 0 327 0 0 0) (.o8 0 239 0 0 0 0 0 0) (.o8 117 0 0 0 0 0 0 0) (.o8 0 260 0 0 0 0 0 0) (.o8 171 0 0 0 0 0 0 0) (.o8 0 267 0 0 0 0 0 0) (.o8 0 0 305 0 0 0 0 0) (.o8 216 276 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0))) (.n (.n (.o8 36 97 103 107 0 116 0 0) (.o8 64 0 0 108 0 117 0 0) (.o8 0 98 104 109 113 118 0 0) (.o8 92 99 105 0 114 0 0 0) (.o8 93 100 106 110 115 0 0 0) (.o8 94 0 0 111 0 0 0 0) (.o8 95 101 0 112 0 119 0 0) (.o8 96 102 0 0 0 0 0 0)) (.n (.o8 42 0 0 0 245 0 0 0) (.o8 70 0 0 0 246 0 0 0) (.o8 98 0 0 0 0 250 0 0) (.o8 0 0 0 242 0 0 0 0) (.o8 152 0 0 0 247 0 0 0) (.o8 177 0 0 243 0 251 0 0) (.o8 200 0 0 244 248 0 0 0) (.o8 0 0 0 0 249 0 0 0)) (.n (.o8 45 0 0 0 286 0 0 0) (.o8 0 0 0 0 287 0 0 0) (.o8 104 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 158 0 0 0 288 0 0 0) (.o8 184 0 0 0 0 289 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 53 0 0 0 0 0 0 0) (.o8 81 0 0 0 0 0 0 0) (.o8 109 0 0 0 0 0 0 0) (.o8 136 0 0 318 0 0 0 0) (.o8 0 0 0 319 0 0 0 0) (.o8 0 0 0 0 321 0 0 0) (.o8 207 0 0 0 0 0 0 0) (.o8 0 0 0 320 0 0 0 0)) (.n (.o8 0 225 0 0 0 0 0 0) (.o8 85 235 282 0 0 0 0 0) (.o8 113 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 296 0 0 0 0 0) (.o8 194 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 308 0 329 0 0 0)) (.n (.o8 59 0 0 0 0 0 0 0) (.o8 0 240 0 0 0 0 0 0) (.o8 118 250 0 0 0 0 0 0) (.o8 145 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 268 301 0 0 0 0 0) (.o8 0 272 0 0 0 0 0 0) (.o8 217 0 0 326 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0))) (.n (.n (.o8 37 124 130 0 140 0 0 0) (.o8 65 125 131 0 141 0 0 0) (.o8 92 0 0 136 0 145 0 0) (.o8 0 126 132 137 0 0 0 0) (.o8 120 127 133 0 142 0 0 0) (.o8 121 128 0 138 0 146 0 0) (.o8 122 0 134 139 143 0 0 0) (.o8 123 129 135 0 144 0 0 0)) (.n (.o8 43 0 0 0 0 0 0 0) (.o8 71 0 0 0 256 260 0 0) (.o8 99 0 0 0 0 0 0 0) (.o8 126 0 0 252 257 0 0 0) (.o8 0 0 0 253 0 261 0 0) (.o8 178 0 0 0 258 0 0 0) (.o8 201 0 0 254 0 0 0 0) (.o8 0 0 0 255 259 0 0 0)) (.n (.o8 46 0 0 0 0 0 0 0) (.o8 0 0 0 0 291 0 0 0) (.o8 105 0 0 0 0 0 0 0) (.o8 132 0 0 0 292 0 0 0) (.o8 0 0 0 0 0 293 0 0) (.o8 185 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 290 0 0 0 0)) (.n (.o8 0 0 0 310 0 0 0 0) (.o8 0 0 0 314 0 0 0 0) (.o8 0 242 0 318 0 0 0 0) (.o8 137 252 0 0 0 0 0 0) (.o8 163 0 0 0 0 0 0 0) (.o8 189 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 322 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 226 0 0 0 0 0 0) (.o8 86 236 283 0 0 0 0 0) (.o8 114 0 0 0 0 0 0 0) (.o8 0 257 292 0 0 0 0 0) (.o8 168 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 304 0 330 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 60 228 281 0 0 0 0 0) (.o8 88 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 262 297 0 0 0 0 0) (.o8 198 0 0 0 0 0 0 0) (.o8 208 0 0 325 0 0 0 0) (.o8 218 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0))) (.n (.n (.o8 38 150 156 0 0 0 0 0) (.o8 66 151 157 162 167 171 0 0) (.o8 93 152 158 0 0 0 0 0) (.o8 120 0 0 163 168 0 0 0) (.o8 0 153 159 164 0 172 0 0) (.o8 147 154 160 0 169 0 0 0) (.o8 148 155 0 165 0 0 0 0) (.o8 149 0 161 166 170 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 100 0 0 0 0 0 0 0) (.o8 127 0 0 0 0 262 0 0) (.o8 153 0 0 0 0 263 0 0) (.o8 179 0 0 0 0 264 0 0) (.o8 0 0 0 0 0 265 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 47 0 0 0 295 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 106 0 0 0 296 0 0 0) (.o8 133 0 0 0 0 297 0 0) (.o8 159 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 294 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 232 0 0 0 0 0 0) (.o8 110 0 0 319 0 0 0 0) (.o8 0 253 0 0 0 0 0 0) (.o8 164 0 0 0 0 0 0 0) (.o8 190 0 0 0 0 323 0 0) (.o8 0 0 302 0 0 0 0 0) (.o8 0 0 306 0 0 0 0 0)) (.n (.o8 0 227 0 0 0 0 0 0) (.o8 87 237 284 0 0 0 0 0) (.o8 115 247 288 0 0 0 0 0) (.o8 142 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 300 0 331 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 61 229 0 0 0 0 0 0) (.o8 89 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 261 293 0 0 0 0 0) (.o8 172 263 0 0 0 0 0 0) (.o8 0 0 0 324 0 0 0 0) (.o8 209 0 0 0 0 0 0 0) (.o8 219 277 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0))) (.n (.n (.o8 39 175 0 188 193 197 0 0) (.o8 67 176 183 0 0 0 0 0) (.o8 94 177 184 0 194 0 0 0) (.o8 121 178 185 189 0 198 0 0) (.o8 147 179 0 190 0 0 0 0) (.o8 0 180 186 191 195 0 0 0) (.o8 173 181 187 0 196 0 0 0) (.o8 174 182 0 192 0 0 0 0)) (.n (.o8 0 0 0 0 0 266 0 0) (.o8 72 0 0 0 0 267 0 0) (.o8 0 0 0 0 0 268 0 0) (.o8 128 0 0 0 0 0 0 0) (.o8 154 0 0 0 0 0 0 0) (.o8 180 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 269 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 48 0 0 0 0 0 0 0) (.o8 76 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 301 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 160 0 0 0 300 0 0 0) (.o8 186 0 0 298 0 0 0 0) (.o8 202 0 0 299 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 233 0 315 0 0 0 0) (.o8 111 243 0 0 0 0 0 0) (.o8 138 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 324 0 0) (.o8 191 0 298 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 307 0 0 0 0 0)) (.n (.o8 54 0 278 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 321 0 0 0 0) (.o8 0 258 0 0 0 0 0 0) (.o8 169 0 0 0 331 0 0 0) (.o8 195 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 212 274 0 0 0 0 0 0)) (.n (.o8 62 230 0 0 0 0 0 0) (.o8 90 0 0 0 0 0 0 0) (.o8 0 251 289 0 0 0 0 0) (.o8 146 0 0 0 0 0 0 0) (.o8 0 264 0 323 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 210 273 0 0 0 0 0 0) (.o8 220 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0))) (.n (.n (.o8 0 0 0 205 0 0 0 0) (.o8 0 199 0 206 0 0 0 0) (.o8 95 200 0 207 0 0 0 0) (.o8 122 201 0 0 0 208 0 0) (.o8 148 0 0 0 0 209 0 0) (.o8 173 0 202 0 0 210 0 0) (.o8 0 0 203 0 0 211 0 0) (.o8 0 0 204 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 73 0 0 0 0 0 0 0) (.o8 101 0 0 0 0 272 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 155 0 0 0 0 0 0 0) (.o8 181 0 0 0 0 273 0 0) (.o8 0 0 0 0 270 0 0 0) (.o8 0 0 0 0 271 0 0 0)) (.n (.o8 49 0 0 0 0 0 0 0) (.o8 77 0 0 0 0 305 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 134 0 0 0 304 0 0 0) (.o8 0 0 0 302 0 0 0 0) (.o8 187 0 0 0 0 0 0 0) (.o8 203 0 0 303 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 311 0 0 0 0) (.o8 0 234 0 0 0 0 0 0) (.o8 112 244 0 0 0 0 0 0) (.o8 139 254 0 0 0 325 0 0) (.o8 165 0 0 0 0 0 0 0) (.o8 0 0 299 0 0 0 0 0) (.o8 0 0 303 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 55 0 279 0 0 0 0 0) (.o8 0 0 0 317 0 0 0 0) (.o8 0 248 0 0 0 0 0 0) (.o8 143 0 0 0 330 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 196 0 0 0 0 0 0 0) (.o8 0 270 0 0 0 0 0 0) (.o8 213 0 0 0 0 0 0 0)) (.n (.o8 63 231 0 0 0 0 0 0) (.o8 91 241 285 0 0 0 0 0) (.o8 119 0 0 0 0 0 0 0) (.o8 0 0 0 322 0 0 0 0) (.o8 0 265 0 0 0 0 0 0) (.o8 0 269 0 0 0 0 0 0) (.o8 211 0 0 0 0 0 0 0) (.o8 221 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0))) (.n (.n (.o8 0 0 0 0 0 215 0 0) (.o8 68 0 0 0 0 216 0 0) (.o8 96 0 0 0 0 217 0 0) (.o8 123 0 0 0 0 218 0 0) (.o8 149 0 0 0 0 219 0 0) (.o8 174 0 0 0 212 220 0 0) (.o8 0 0 0 0 213 221 0 0) (.o8 0 0 0 0 214 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 74 0 0 0 0 276 0 0) (.o8 102 0 0 0 0 0 0 0) (.o8 129 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 277 0 0) (.o8 182 0 0 0 274 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 275 0 0 0)) (.n (.o8 50 0 0 0 0 309 0 0) (.o8 78 0 0 0 0 0 0 0) (.o8 0 0 0 0 308 0 0 0) (.o8 135 0 0 0 0 0 0 0) (.o8 161 0 0 306 0 0 0 0) (.o8 0 0 0 307 0 0 0 0) (.o8 204 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 222 0 0 0 0 0 0) (.o8 82 0 0 0 0 0 0 0) (.o8 0 0 0 320 0 326 0 0) (.o8 0 255 290 0 0 0 0 0) (.o8 166 0 294 0 0 0 0 0) (.o8 192 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 56 0 0 313 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 249 0 0 329 0 0 0) (.o8 144 259 0 0 0 0 0 0) (.o8 170 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 271 0 0 0 0 0 0) (.o8 214 275 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)) (.n (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0) (.o8 0 0 0 0 0 0 0 0)))

def edgeVar (u v : Nat) : Nat := oget 0 edgeVarTree (u * 64 + v)

theorem edgeVar_symm : ∀ u v : Fin 47, edgeVar u.val v.val = edgeVar v.val u.val := by
  decide +kernel

theorem edgeVar_spec : ∀ u v : Fin 47, u.val < v.val →
    (nodeMask u.val &&& nodeMask v.val) = 0 →
    35 ≤ edgeVar u.val v.val ∧ edgeVar u.val v.val - 35 < 297 ∧
    edgeEndpointsNat (edgeVar u.val v.val - 35) = (u, v) := by
  decide +kernel

def mapT (g : Fin 12) (T : Finset (Finset (Fin 7))) : Finset (Finset (Fin 7)) :=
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
      g < 12 && k < 35 && pref.length == k &&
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
  else if h2 : v - 35 < 297 then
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
    rw [dif_neg hnot, dif_pos hltE]
    change decide (inR T (edgeEndpointsNat (edgeVar u.val v.val - 35)).1 ∧
      inR T (edgeEndpointsNat (edgeVar u.val v.val - 35)).2 ∧
      G.Adj (idx T L hcover (edgeEndpointsNat (edgeVar u.val v.val - 35)).1)
            (idx T L hcover (edgeEndpointsNat (edgeVar u.val v.val - 35)).2)) = _
    rw [hend]
  · have hdisj' : (nodeMask v.val &&& nodeMask u.val) = 0 := by rw [Nat.and_comm]; exact hdisj
    obtain ⟨hge, hltE, hend⟩ := edgeVar_spec v u hgt hdisj'
    rw [edgeVar_symm u v]
    unfold evalVar
    have hnot : ¬(edgeVar v.val u.val < 35) := by omega
    rw [dif_neg hnot, dif_pos hltE]
    change decide (inR T (edgeEndpointsNat (edgeVar v.val u.val - 35)).1 ∧
      inR T (edgeEndpointsNat (edgeVar v.val u.val - 35)).2 ∧
      G.Adj (idx T L hcover (edgeEndpointsNat (edgeVar v.val u.val - 35)).1)
            (idx T L hcover (edgeEndpointsNat (edgeVar v.val u.val - 35)).2)) = _
    rw [hend]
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
    (hmin : ∀ g : Fin 12, codeT T ≤ codeT (mapT g T))
    (c : Clause) (g k : Nat) (pref : List Nat) (h : checkAx c (.sym g k pref) = true) :
    ClauseSat (evalVar T G L hcover) c := by
  simp only [checkAx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hg12, hk35⟩, hplen⟩, hpref⟩, hmk⟩, hmgk⟩
  let gf : Fin 12 := ⟨g, hg12⟩
  let kf : Fin 35 := ⟨k, hk35⟩
  let a : Fin 35 → Bool := fun i => decide (candTriple i ∈ T)
  let b : Fin 35 → Bool := fun i => decide (candTriple (aut35Fin gf i) ∈ T)
  have hcode_le : codeBool a ≤ codeBool b := by
    have h1 := hmin gf
    unfold codeT at h1
    have hb_eq : (fun i : Fin 35 => decide (candTriple i ∈ mapT gf T)) = b := by
      funext i
      simp only [b, mapT, mem_image, decide_eq_decide]
      constructor
      · rintro ⟨t, htT, heq⟩
        have hmap : t.map (aut7Perm gf).toEmbedding = (candTriple (aut35Fin gf i)).map (aut7Perm gf).toEmbedding :=
          heq.trans (aut35_spec gf i).symm
        have ht_eq : t = candTriple (aut35Fin gf i) :=
          Finset.map_injective (aut7Perm gf).toEmbedding hmap
        exact ht_eq ▸ htT
      · intro hmem
        exact ⟨candTriple (aut35Fin gf i), hmem, aut35_spec gf i⟩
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
    (hmin : ∀ g : Fin 12, codeT T ≤ codeT (mapT g T))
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
    (hmin : ∀ g : Fin 12, codeT T ≤ codeT (mapT g T))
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

theorem transport_H2 (g : Fin 12)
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
  have hfix6 : σ 6 = 6 := aut7_fix6 g
  have hsymm6 : ∀ a : Fin 7, σ.symm a = 6 ↔ a = 6 := by
    intro a
    constructor
    · intro h
      have := congrArg σ h
      simpa [hfix6] using this
    · intro h
      subst h
      apply σ.injective
      simp [hfix6]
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
    rw [h1, h2]
    simpa [hsymm6 a] using hdeg (σ.symm a)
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
          have ha6 : a ≠ 6 := (mem_erase.mp ha).1
          have hsymm_ne : σ.symm a ≠ 6 := mt (hsymm6 a).mp ha6
          have hmem_e : σ.symm a ∈ (univ : Finset (Fin 7)).erase 6 := mem_erase.mpr ⟨hsymm_ne, mem_univ _⟩
          obtain ⟨i, hi⟩ := hcover {σ.symm a} (mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨σ.symm a, hmem_e, rfl⟩))))
          refine ⟨i, ?_⟩
          dsimp only; rw [hi]; ext x; simp [σ]
        · rw [← hPeq] at hrP
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hrP
          obtain ⟨i, hi⟩ := hcover p (mem_insert_of_mem (mem_union_left _ (mem_union_right _ hp)))
          exact ⟨i, by dsimp only; rw [hi]⟩
      · obtain ⟨t0, ht0, rfl⟩ := mem_image.mp hrT'
        obtain ⟨i, hi⟩ := hcover t0 (mem_insert_of_mem (mem_union_right _ ht0))
        exact ⟨i, by dsimp only; rw [hi]⟩

theorem mapT_comp_mem (g1 g2 : Fin 12) (T : Finset (Finset (Fin 7))) :
    ∃ g3 : Fin 12, mapT g1 (mapT g2 T) = mapT g3 T := by
  have hgrp : ∀ a b : Fin 12, ∃ c : Fin 12, ∀ x : Fin 7, aut7Fun a (aut7Fun b x) = aut7Fun c x := by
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
  .n (.n (.p [4,7] [37,64,55,51,43,49,46,7]) (.v [50,52,58,60]) (.v [28,42,54,58,64,66]) (.v [24,30,50,64,195,215,459,621]) (.v [28,36,54,56,133,163,301,331,341]) (.v [42,67,51,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [77,301,351,121,339,106,329,241,294,141,639,48,36,62,302,50,32,28]) (.v [242,196,250,131,83,129,189,48,64,60,30,50,42,24])) (.n (.p [72,238,126] [64,62,38,49,55,7]) (.v [42,50,52,62,66]) (.v [9,17,23,27,29,37,55,59,61,65,69]) (.v [28,241,243,273,295,305,355]) (.v [298,138,60,54,50,62,83,46,44,42,28]) (.v [64,66,189,84,63,46,45,42,50,34,33,28,27,25,19,13,5]) (.v [54,39,48,66,46,43,50,31,28,23,21,19,11,3]) (.v [55,62,50,33,15,7])) (.o8 [130,250,138] [3,11,19,21,23,31,41,43,55,63,65,67] [9,23,27,29,37,43,47,55,59,61,65] [32,42,46,87,403,507,513,515] [57,51,55,48,46,42,37,35,33,31,28,27,25,23,21,17,15,13,11,9,7,5,3] [188,643,163,382,195,184,129,68,54,50,34,28] [51,53,48,39,42,46,16,33,27,25,19] [131,188,83,46,401,245,50]) (.o8 [188,354,196] [38,46,50,58,64] [46,75,79,243] [32,44,56,115] [142,62,60,55,84,83,42,53,50,41,44,39,31,28,23,21,19,11,3] [134,251,142,244,400,36,64,302,28] [74,189,83,298,87,79,85,94,48,62,66,50,46,296,402,16] [62,59,52,40,54,39,51,33,27,24,19]) (.o8 [250,480,290] [5,13,19,25,27,39,45,47,57,59,63,69] [62,64,66,197,503] [16,50,64,141,179,459] [73,85,83,64,62,56,54,42,44,36,28] [188,141,196,194,135,58] [50,55,47,42,34,16,33,27,25,19] [46,33,15,7]) (.o8 [32,36,40,48] [28,34,44,52,66] [48,66,73,77,125,187,231] [42,44,62,77,79,121,295,335,389,397] [128,85,87,62,56,52] [124,128,66,52,28] [31,34,47,51,42,33,15,7] [43,248,75,186,72,37,138,54,33,7]) (.o8 [1,3,5,7,9,31,33,35,39,41,43,45,47] [34,48,62,66,68] [44,68,75,79,127,243,389] [38,42,66,68,73,125,127,239] [49,47,45,43,5,3,7,9,33,39,41,35] [187,79,73,142,272,48,54,188,129,62,42,50,244,28] [129,87,135,79,116,75,66,296,402,353,62,54,357,242,58,42,304] [67,43,51,21,23,19,39,31,41,55]) (.o8 [30,36,50,58] [7,21,25,29,35,41,45,49,53,57,63,67] [50,64,129,135,179,189,391] [24,36,42,48,103,411,623,625] [87,66,58,48,64,62,50,38,36,28] [129,188,60,62,66,46,42,50,32,28] [83,48,40,58,188,50,42,24] [38,63,55,46,33,7])
set_option maxRecDepth 4000 in
def db_0_1 : OTree Clause :=
  .n (.n (.p [6,11,13,15] [52,69,55,37,49,7]) (.v [1,11,13,15,17,31,33,35,37,53,55,57,61]) (.v [42,46,48,54,58,66]) (.v [48,347,349,351,357,403,455]) (.v [16,66,441,461,503]) (.v [84,68,64,54,44,42,50,34,28]) (.v [41,61,57,55,49,63,53,43,35,31,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [189,68,48,64,60,30,50,42,24])) (.n (.p [74,272,106] [49,55,51,7]) (.v [42,54,62,64,66]) (.v [9,17,23,27,29,43,47,55,59,67,69]) (.v [38,50,191,195,399,445]) (.v [60,54,28,50,62,83,46,44,42]) (.v [179,169,295,185,399,135,241,296,402,68,64,52,139,188,131,46,42,50,28]) (.v [187,52,64,48,66,46,50,32,28]) (.v [187,83,199,131,189,58,64,40,66,50,24])) (.o8 [132,302,138] [3,11,19,21,23,39,41,43,51,53,63,67] [4,6] [42,66,193,199,441,513] [41,39,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [165,131,184,129,38,50] [192,463,183,68,62,54,138,196,188,79,50,46,16] [41,54,58,47,35,39,43,33,45,7]) (.o8 [190,400,196] [38,46,58,62,68] [62,185,187,241] [38,42,46,85,493] [135,68,62,54,85,83,42,50,44,28] [141,36,64,66,62,54,44,32,28] [189,242,353,351,248,298,62,66,83,54] [85,214,83,75,295,242,52,48,24]) (.o8 [294,350,300] [5,13,19,27,33,39,45,47,51,57,59,65] [40,46,66,73,75,125,185,229,281,293] [16,66,133,135,139,181,295,303,319,353] [73,84,82,64,62,56,54,42,44,36,28] [62,40,55,52,43,47,28,27,23,17,9] [75,266,135,242,295,79,83,140,62,44,42,16] [63,46,55,52,39,51,33,7]) (.o8 [32,38,46,48] [28,34,48,52,66] [54,135,139,351,353] [32,36,44,64,75,85,123,279,489] [134,78] [84,87,353,78,129,189,56,133,64,52] [79,87,242,75,48,24] [64,46,43,51,33,7]) (.o8 [1,3,5,7,9,31,33,37,39,41,45,47,49] [40,44,52,60,62] [24,68,243,355,377] [14,36,46,66,77,79,93,125,295,331,337,371,585] [61,59,57,13,11,17,31,15,35,37,53,55] [129,67,39,62,47,53,42,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [34,62,65,54,41,53,58,46,39,51,42,24,19] [49,37,43,35,7,33,31,41,45]) (.o8 [30,52,58,60] [16,42,46,48,54,66] [34,50,62,75,77,109,121,241,277,339] [24,52,64,68,303,345,483,523] [135,129,241,184,139,48,68,54,28] [53,42,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [131,141,83,46,188,50] [79,135,439,349,189,129,64,36,48,46,516,50,87])
set_option maxRecDepth 4000 in
def db_0_2 : OTree Clause :=
  .n (.n (.p [42,40,3,5,11,13,21,23,25,27,31,33,47] [129,188,60,66,62,64,42,46,7]) (.v [1,11,13,15,31,33,35,37,51,53,57,59,61]) (.v [42,46,58,60,66,68]) (.v [32,50,73,75,109,185,221]) (.v [38,42,64,66,68,385]) (.v [84,54,62,46,42,50,34,28]) (.v [39,54,48,63,53,66,47,43,50,35,32,31,28,23,21,19,11,9,7,5,3]) (.v [129,68,48,64,60,30,50,42,24])) (.n (.p [76,318,94] [52,62,69,37,48,55,7]) (.v [3,11,19,21,23,31,39,41,43,51,63,65]) (.v [9,17,23,27,29,47,49,55,59,61,65]) (.v [50,54,66,68,129,181,183,239]) (.v [87,188,168,133,135,50,56,83,46,44,42,28]) (.v [302,68,64,52,82,188,85,46,42,50,34,28]) (.v [401,32]) (.v [69,40,66,47,35,50,33,15,7])) (.o8 [134,376,158] [24,46,50,58,62] [14,24] [28,52,66,461,497,503] [302,299,86,83,50,44] [54,46,38,50] [66,51,48,39,44,52,47,33,27,25,19] [130,242,58,48,24]) (.o8 [192,442,238] [44,46,50,56,68] [60,66,129,133,181,187,237] [14,36,50,141,401,489] [62,55,56,53,50,41,44,39,31,28,23,21,19,11,3] [53,63,43,51,31,23,21,19,17,15,13,11,9,7,5,3] [242,350,87,213,189,129,75,85,64,66,62,48,38,34,16] [75,189,242,52,48,54,46,24]) (.o8 [296,418,344] [5,13,19,27,33,39,45,47,57,63,65,69] [44,56,131,171,245] [28,52,54,139,163] [82,62,84,58,42,52,44,28] [243,129,28,56,302,62,54,42,46,32] [253,298,87,62,44] [52,39,51,33,7]) (.o8 [34,36,38,48] [28,34,60,62,66] [42,54,79,113,347] [42,54,62,191,199,399,403,417,513,519] [180,124] [79,107,142,355,305,73,295,188,36,302,62,46,32,28] [243,135,75,68,48,54,62,58,42,24] [74,189,62,46,54,38]) (.o8 [1,3,5,7,9,31,35,37,41,43,45,47,49] [40,44,60,66,68] [28,52,54,195,219] [36,54,68,131,135,183,243,249,279,289,351,463] [59,61,57,13,11,31,33,17,35,37,51,53] [139,68,243,129,66,62,42,50,32,28] [68,51,42,33,15,7] [65,43,31,21,23,19,53,39,41,55]) (.o8 [32,50,52,54] [16,42,48,54,58,64] [34,50,54,135,347,351,383,391] [48,68,243,247,285,349,355,443,495] [279,243,285,134,131,247,129,184,75,79,58,48,50,38,36] [139,189,68,193,298,42,50,32] [36,49,67,63,34,53,50,42,15,7] [124,353,371,135,139,351,66,14])
set_option maxRecDepth 4000 in
def db_0_3 : OTree Clause :=
  .n (.n (.p [44,38,3,5,7,9,11,13,15,17,53,55,57] [55,51,49,46,7]) (.v [30,40,50,54,62]) (.v [46,48,54,64,66,68]) (.v [64,68,185,187,239,241,345]) (.v [68,295,305,355,357]) (.v [67,131,84,62,46,41,42,50,34,33,31,28,27,23,21,19,17,15,13,11,9,3]) (.v [54,48,59,53,66,47,43,50,35,32,31,28,27,25,23,21,19,17,15,11,9,7,5,3]) (.v [83,58,188,48,50,42,24])) (.n (.p [78,370,92] [55,51,7]) (.v [3,11,19,21,23,31,39,41,43,53,65,67]) (.v [9,17,23,27,37,43,47,55,59,61,67]) (.v [38,62,75,85,87,121,253,511]) (.v [50,61,57,62,52,46,44,42,37,35,33,31,17,15,13,11]) (.v [67,59,188,63,45,42,50,34,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [44,66,52,50,46,16]) (.v [129,131,189,60,190,398,64,48,66,46,50,24])) (.o8 [136,442,182] [24,50,58,62,64] [24,28] [50,60,66,131,135,181,243,291,293,391] [56,250,184,192,84,44] [82,68,64,52,54,42,44,32,28] [350,300,77,48] [83,193,116,85,172,185,131,64,58,46]) (.o8 [196,500,236] [44,46,62,64,68] [46,48,64,66,79,123,125] [36,42,83,399,469] [54,57,82,42,53,50,41,44,39,36,35,33,28,27,25,21,19,15,13,7,5] [251,77,141,56,48,64,62,54,42,28] [242,252,246,79,87,48] [63,190,398,59,52,48,54,46,39,51,33,27,24,19]) (.o8 [300,458,344] [14,48,52,62,68] [52,64,66,68,129,179,181,183,239] [36,42,44,75,245,247,279,283] [42,52,51,41,44,39,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [129,68,62,54,52,42,46,32,28] [356,243,75,185,62,68,64,54,44,42,34,16] [125,295,188,282,243,83,56,66,42,46,14]) (.o8 [34,38,44,46] [28,40,52,62,66] [38,50,129,165,191] [62,66,68,187,239] [460,124] [352,241,78,273,184,346,302,52,32,28] [130,75,135,48,58,24] [46,43,51,33,7]) (.o8 [14,32,36,56] [44,48,60,62,66] [48,133,135,175,295,297,347] [64,66,68,189,239] [54,65,57,46,42,50,45,39,36,33,28,27,25,19,13,5] [72,346,68,189,129,66,50,32,28] [178,473,83,85,64,46] [69,59,49,17,27,23,29,55,61,37]) (.o8 [32,50,56,60] [28,36,42,46,54,64] [32,40,46,77,297,299,329,337] [36,52,58,66,133,143,181,331,343,509,521] [54,66,63,45,41,53,50,36,35,28,25,21,15,7] [139,188,68,66,46,52,42,50,32,28] [188,83,34,47,53,42,33,15,7] [188,66,68,36,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_0_4 : OTree Clause :=
  .n (.n (.p [38,3,5,7,9,11,13,15,17,19,21,27,29,33,35,53] [83,188,62,46,7]) (.v [30,50,54,64,66]) (.v [9,17,23,27,29,37,43,47,59,61,69]) (.v [32,42,50,64,131,169,179,283]) (.v [139,54,52,48,28]) (.v [64,82,57,59,73,188,85,62,46,42,50,34,33,31,28,17,15,13,11]) (.v [53,55,3,67,46,43,50,32,31,23,21,19,17,15,13,11,9,7,5]) (.v [189,60,64,66,34,46,50,42,24])) (.n (.p [80,460,124] [63,51,7]) (.v [3,11,19,21,23,31,39,41,51,53,63,67]) (.v [9,17,23,27,37,43,49,55,59,61,69]) (.v [36,54,73,79,113,189,225]) (.v [72,84,50]) (.v [59,63,45,42,50,34,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [66,48,39,41,52,51,44,43,46,33,27,25,19]) (.v [41,55,35,50,33,15,7])) (.o8 [140,502,180] [32,38,50,58,62] [129,139,195] [54,66,195,199,461,519] [53,49,42,45,41,38,35,25,21,17,15,13,11,9,7,5,3] [67,63,54,42,44,47,39,51,32,31,28,27,25,23,21,19,13,11,5,3] [51,48,39,42,53,47,35,16,33,27,25,15,19] [248,187,347,188,64,52,58,398,48,46,24]) (.o8 [240,294,242] [5,13,19,25,27,33,39,45,51,57,59,65] [42,79,83,349,353] [36,46,85,401,489] [349,439,123,48,64,304,77,86,85,302,83,28] [53,54,42,47,51,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [141,134,64,50,38,16] [58,53,48,41,54,46,39,51,43,33,27,24,19]) (.o8 [346,398,352] [24,34,48,52,62] [28,48,79,107,349] [34,38,46,75,77,241,247,277,299,333,337] [188,84,64,62,54,46,52,44,36,28] [243,129,60,64,62,52,42,46,32,28] [47,42,34,16,33,27,25,19] [64,39,51,33,7]) (.o8 [34,42,44,46] [28,44,48,52,68] [64,79,83,85,123,349,353,355,439] [50,62,195,199,457,517] [440,180] [133,129,188,40,52,28] [47,51,42,33,15,7] [64,63,46,42,53,54,38,7]) (.o8 [14,32,54,56] [7,15,21,25,35,41,45,49,53,57,61,63] [46,48,62,64,75,121,123,285] [28,56,295,301,305,351,355,395] [42,53,50,45,39,36,35,33,31,28,27,25,23,21,19,15,13,11,7,5,3] [38,53,42,35,32,25,21,17,15,13,11,9,7,5,3] [62,47,34,54,50,42,27,29,23,17] [65,49,59,17,27,23,29,61,37,47]) (.o8 [34,36,50,58] [28,36,42,60,64,66] [52,66,189,195,351,353,393,461] [24,36,60,64,243,279,291,355,377,489,501,623] [84,302,52,50,38] [59,61,49,67,47,43,50,32,27,23,17,9] [143,353,357,351,335,135,48,66,139,42] [229,191,131,78,73,243,64,42,46,50])
set_option maxRecDepth 4000 in
def db_0_5 : OTree Clause :=
  .n (.n (.p [70,130,74] [253,243,357,294,241,68]) (.v [38,42,50,54,66]) (.v [9,17,23,27,29,37,43,59,61,65,69]) (.v [34,52,73,77,111,187,223]) (.v [87,138,178,192,83,56,50,64,298,48,44,42]) (.v [82,78,62,46,41,42,50,34,33,31,28,27,23,21,19,17,15,13,11,9,3]) (.v [185,347,188,68,40,302,46,50,32,28]) (.v [52,50,24])) (.o8 [84,500,118] [3,11,19,21,23,31,39,41,53,55,65,67] [9,17,23,27,37,47,49,55,59,65,67] [50,56,64,66,129,179,181,233] [50,57,63,83,52,46,44,42,41,39,37,35,33,31,28,27,25,23,21,19,17,15,13,11,5,3] [47,62,43,50,34,33,31,28,27,25,23,21,19,17,13,11,9,7,5,3] [240,197,302,186] [55,35,50,33,15,7]) (.o8 [184,244,190] [32,44,50,62,64] [187,195,199,301,303] [42,64,75,83,123,247,251,283,439] [83,54,46,50,38] [139,163,251,248,301,142,83,302,54,42,28] [143,68,141,188,129,50,44] [184,189,66,357,186,133,52,24]) (.o8 [240,340,288] [5,13,19,25,27,33,39,47,51,57,59,63] [36,42,129,169,191,225] [38,42,64,73,123] [54,83,3,43,53,50,41,44,39,36,35,33,31,28,25,23,21,19,15,11,9,7,5] [302,250,243,355,248,129,68,64,52] [192,184,135,350,64,68,66,44,54,38,34,16] [61,64,35,33,15,7]) (.o8 [350,450,388] [24,34,52,66,68] [48,68,75,77,127,241,285] [34,46,50,56,66,133,173,181,337,339] [41,44,39,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [129,60,28,64,62,52,42,46,32] [87,131,56,75,64,46,42,34,16] [36,65,46,43,52,55,38,14]) (.o8 [36,38,46,48] [28,44,52,56,66] [52,133,139,301,303] [34,38,48,62,241,253,277,285,333,511] [43,47,39,45,5,3,7,9,33,31,35,37] [41,189,63,52,43,46,39,51,35,32,31,28,23,21,19,11,9,7,5,3] [189,79,54,42] [63,69,39,59,27,19,33,25,57,45]) (.o8 [14,36,52,54] [7,15,21,25,35,41,45,49,57,61,63,67] [62,185,199,251,253] [28,62,64,66,219] [128,62,52,50] [59,40,5,67,63,47,39,53,42,50,35,32,28,27,25,23,21,19,17,15,13,9,7] [84,87,83,188,68,48,64,34,54,50,42,24] [47,42,21,23,25,27,31,33,45]) (.o8 [34,50,52,60] [28,36,48,54,66,68] [32,58,135,347,381] [24,64,68,251,483] [73,83,298,84,46,54,42,62,28] [139,199,188,68,40,298,50,32,28] [75,291,24,36,214,355,60,64,302,83,188,48,131,50,42] [179,353,291,191,169,241,402,355,131,189,294,60,64,351,129,135,42,50,14])
set_option maxRecDepth 4000 in
def db_0_6 : OTree Clause :=
  .n (.n (.p [70,176,120] [185,241,129,188,68,60,64,66,38,42,7]) (.v [40,42,50,54,62]) (.v [9,17,23,27,29,37,47,49,55,65,69]) (.v [46,68,85,87,127,443,515]) (.v [131,135,188,129,58,50]) (.v [513,179,64,66,56,351,355,188,84,42,50,28]) (.v [130,295,60,40,302,46,50]) (.v [67,55,35,62,50,33,15,7])) (.o8 [102,626,112] [3,11,19,21,23,31,39,43,51,55,65,67] [9,17,23,27,37,49,59,61,65,67,69] [36,48,64,75,79,123,243,247,279,285,349,439] [57,44,41,39,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [39,59,67,41,46,62,43,50,34,33,31,28,27,23,21,19,17,11,9,7,5,3] [66,51,48,39,42,46,16,33,27,25,19] [82,48,46,54,50,24]) (.o8 [184,278,224] [32,46,50,64,68] [16,135,351] [32,42,48,79,347,349,381] [37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [139,131,79,186,142,141,83,58,42,28] [185,353,345,125,487,399,191,305,129,193,142,350,85,66,38,64,68,46,34,16] [82,85,36,64,66,58,52,40,46,24]) (.o8 [242,382,276] [5,13,19,25,27,33,39,51,57,59,63,69] [32,42,46,73,191,221,229] [24,52,58,135,139,159,351,353,377,393,479] [42,52,50,44,36,28,27,23,17,9] [251,243,355,302,246,244,129,68,64,62,52,42,28] [184,64,68,66,44,54,38,34,16] [40,46,33,15,7]) (.o8 [370,580,384] [24,40,48,66,68] [46,50,60,131,173,245,249,291,453] [38,54,75,79,113,243,245,289,347,385] [187,250,56,199,128,133,62] [295,193,79,242,189,66,62,52,42,32,28] [33,27,7,25,23,21,19,31,15] [188,75,58,48,62,38,14]) (.o8 [38,42,46,48] [28,48,52,56,66] [16,54,64,141,179,459,499] [14,36,64,135,139,179,351,353,371,459,469,587] [49,47,45,43,5,3,7,9,33,39,31,35] [180,107,299,77,40,66,28] [75,64,68,34,54,52,46,42,24] [69,59,65,17,27,23,29,43,55,37]) (.o8 [14,54,56,60] [7,15,21,25,35,41,49,53,57,61,67,69] [38,42,46,75,283] [36,64,68,243,247,279,349,355,439,443,489] [188,135,194,163,186,133,28] [130,425,218,188,355,78,106,135,141,133,56,302,50,32,28] [64,47,34,54,53,42,33,15,7] [60,295,62,75,188,46,42,38,133]) (.o8 [36,50,52,56] [28,42,46,48,58,66] [56,64,66,131,135,179,181,243,293,395] [14,54,66,135,181,351,371,461] [87,349,188,192,83,85,56,46,42,62,34,28] [54,62,66,47,43,50,35,32,31,28,9,7,5,3] [191,248,356,237,86,195,193,75,243,199,184,129,60,36,64,189,50,42] [64,48,62,42,46,50,7])
set_option maxRecDepth 4000 in
def db_0_7 : OTree Clause :=
  .n (.n (.p [72,196,84] [458,127,75,333,68,64,38,7]) (.v [40,50,54,62,64]) (.v [9,17,23,27,29,37,47,55,65,67,69]) (.v [36,50,52,139,399,469]) (.v [138,83,54,58,50,62,48,44,42,28]) (.v [56,55,188,84,63,46,41,42,50,34,31,28,23,21,19,11,3]) (.v [187,189,184,60,40,302,66,46,50,32]) (.v [83,46,54,131,62,50,252])) (.o8 [128,214,158] [3,11,19,21,23,31,41,43,51,53,63,65] [9,17,23,27,47,49,55,59,61,67,69] [28,46,75,77,85,107,241,273,305,337] [131,188,85,56,50,83,48,28] [62,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [128,52,42,16] [68,188,40,46,50,24]) (.o8 [186,318,212] [38,44,46,50,58] [34,77,297] [28,64,66,241,253,273,293,345,523] [142,62,54,84,57,83,42,53,50,41,44,36,35,28,25,21,15,7] [129,381,135,248,251,355,141,139,36,54,32] [51,55,38,53,46,41,43,61,37,33,31,23,21,15,19] [353,84,351,141,189,68,64,357,346,52,40,54,24]) (.o8 [246,428,288] [5,13,19,25,27,39,45,47,51,57,59,63] [14,60,135,351,371] [42,58,64,131,169,179,245,283,419] [62,84,83,56,54,42,53,51,41,44,39,36,31,28,23,21,19,11,3] [49,64,67,62,41,52,42,45,47,39,51,35,32,31,28,27,25,21,19,15,13,9,7,5,3] [184,75,350,212,50,44,42,34,16] [85,509,75,224,83,377,292,185,242,357,295,36,66,62,46,401,24]) (.o8 [30,36,46,48] [24,48,52,62,66] [42,54,129,169,191] [64,66,68,243,293] [73,83,189,87,84,42,52,51,33,31,27,25,23,21,17,15,13,11,9,7,5,3] [243,129,188,56,64,66,52,42,46,32,28] [79,351,77,135,75,48,58,250,54,42,304] [56,58,46,42,38,14]) (.o8 [1,3,5,7,9,31,33,35,37,39,41,45,49] [28,52,62,66,68] [50,54,131,135,243,289,391] [16,34,50,68,183,423,463] [43,49,41,45,5,3,7,9,31,35,37,39] [248,79,58,40,189,64,129,66,52,46,32,28] [34,63,68,41,55,52,39,51,24,19] [67,53,41,21,23,19,31,55,51,39]) (.o8 [16,34,54,56] [7,15,21,29,35,41,45,53,57,63,67,69] [28,42,83,87,107,513] [24,34,42,46,77,103,299,335,337,625] [42,45,38,36,33,31,27,25,23,21,13,11,5,3] [82,188,129,68,40,302,50] [34,54,53,42,33,15,7] [64,69,48,43,38,55,46,50,14]) (.o8 [36,52,54,56] [28,42,46,54,64,68] [30,42,129,135,169,189,379] [30,42,50,60,64,237,481] [188,186,194,402,142,85,58,46,28] [192,273,184,439,639,381,355,188,64,243,32,28] [129,60,36,64,189,48,62,50,42,24] [84,188,68,64,66,48,38,36,50,14])
def db0 : OTree Clause := .n db_0_0 db_0_1 db_0_2 db_0_3 db_0_4 db_0_5 db_0_6 db_0_7

set_option maxRecDepth 4000 in
def db_1_0 : OTree Clause :=
  .n (.n (.p [12,5,7,15] [36,55,51,43,46,7]) (.v [50,54,56,58]) (.v [28,42,54,64,66,68]) (.v [24,30,48,64,199,215,231,475,505,523,621]) (.v [28,44,243,247,273,349,355,389]) (.v [67,51,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [142,522,199,131,329,294,344,247,84,639,195,396,64,48,36,62,302,50,32,28]) (.v [84,376,127,189,68,48,60,50,42,24])) (.n (.p [74,240,76] [38,49,55,51,7]) (.v [42,50,52,64,66]) (.v [9,17,23,27,29,37,55,59,61,67,69]) (.v [28,48,133,143,163,175,297,403,415]) (.v [135,129,169,54,42]) (.v [84,63,45,42,50,34,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [62,48,66,46,43,50,32,31,28,23,21,19,11,3]) (.v [47,37,61,59,62,43,27,24])) (.o8 [130,252,142] [3,11,19,21,23,31,41,51,53,55,63,65] [9,23,27,29,37,43,47,55,59,61,67] [28,50,52,139,163,399,415,643] [83,41,39,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [79,108,195,184,138,349,129,68,54,48,50,34,28] [64,46,35,25,15,7] [41,46,54,34,63,50,43,33,24,7]) (.o8 [188,356,198] [38,46,50,58,68] [48,77,79,295] [32,42,44,83,85,465,471,493] [131,77,143,64,60,73,141,83,42,50,44,36,28] [251,349,139,87,141,129,36,64,302,62,54,44,32,28] [189,83,298,87,79,85,94,48,62,66,50,46,296,402,16] [134,243,46]) (.o8 [252,504,274] [5,13,19,25,27,39,45,47,57,59,65,69] [42,64,243,247,283,349,355,439,493] [62,64,66,187,345] [83,56,54,42,53,51,41,44,39,36,31,28,23,21,19,11,3] [67,62,42,47,51,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [63,51,55,39,44,47,41,34,16,33,27,25,19] [33,15,7]) (.o8 [32,36,42,44] [28,34,44,56,62] [42,48,66,77,125,335] [16,34,54,68,143,183,463,519] [87,62,56,42,52,51,45,39,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [295,334,111,353,242,244,248,400,187,163,351,199,77,139,135,193,73,56,64,66,52,42,28] [34,47,51,42,33,15,7] [52,51,33,7]) (.o8 [1,3,5,7,9,31,33,35,39,41,43,45,49] [40,44,48,52,62] [34,44,75,245,277] [60,79,87,119,347,349,357,403,435] [61,57,51,13,11,17,31,33,15,35,37,55] [79,73,142,272,48,54,188,129,62,42,50,244,28] [87,135,79,75,66,245,34,353,62,54,357,58,46,42,304] [65,67,63,21,23,19,41,31,43,55]) (.o8 [30,36,50,60] [7,21,25,29,35,41,45,49,53,57,63,69] [52,64,68,131,133,179,183,241,287,345] [36,52,68,133,135,143,183,295,331,357,393,509] [84,66,58,48,64,62,50,38,36,28] [188,60,62,66,46,42,50,32,28] [129,75,139,48,58,188,50,24] [49,42,39,63,33,7])
set_option maxRecDepth 4000 in
def db_1_1 : OTree Clause :=
  .n (.n (.p [8,11,13,15,17] [186,83,129,188,60,42,14]) (.v [1,11,13,15,17,31,33,35,37,53,57,59,61]) (.v [42,46,48,54,58,68]) (.v [24,349,351,353,355,357,377]) (.v [32,38,64,68,75,123,127,247,439,443]) (.v [184,304,188,240,303,68,28]) (.v [76,40,302]) (.v [84,376,353,127,135,83,68,48,60,50,42,24])) (.n (.p [74,286,110] [63,68,43,55,51,7]) (.v [3,11,19,21,23,31,39,41,43,51,53,55]) (.v [9,17,23,27,29,43,47,59,61,65,67]) (.v [28,54,129,133,163,187,195,219,301,341]) (.v [57,62,83,53,46,44,42,37,35,33,31,28,17,15,13,11,9,7,5,3]) (.v [169,295,185,302,68,64,52,82,188,85,46,42,50,34,28]) (.v [4]) (.v [83,184,131,189,58,64,40,66,50,24])) (.o8 [132,304,140] [3,11,19,21,23,39,41,43,51,53,65,67] [6,12] [52,66,133,135,181,295,393] [73,298,83,40] [47,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [46,35,25,15,7] [47,35,33,15,7]) (.o8 [190,402,198] [38,46,62,64,68] [64,185,189,243] [64,131,135,139,179,243,249,251,351,353,459] [54,85,57,83,42,53,50,41,44,39,36,35,33,28,27,25,21,19,15,13,7,5] [135,251,36,64,66,62,54,44,32,28] [187,461,295,185,357,351,301,298,131,87,75,44,129,62,66,64,54,46,296] [214,75,295,188,353,242,131,52,48,54,46,24]) (.o8 [294,352,302] [5,13,19,27,33,39,45,47,51,57,59,69] [54,73,79,113,189,191,347] [44,46,64,75,123,245,247,419,439] [72,139] [55,52,43,45,47,39,51,35,31,28,27,25,23,21,19,17,13,11,9,7,5,3] [350,83,185,300,58,64,62,44,42,296,16] [189,75,242,68,64,353,36,62,42,46,186,129,72,193,302,52,300]) (.o8 [32,40,42,44] [28,34,48,62,66] [50,54,135,141,351,355,391,499] [36,44,66,77,125,297,299,331,421,441] [138,82] [295,353,347,244,78,129,189,56,302,64,52,42,32,28] [87,135,75,58,62,110,48,52,42,24] [75,79,188,295,68,36,66,62,46,54,38,14]) (.o8 [1,3,5,7,9,31,33,37,41,43,45,47,49] [40,44,52,60,68] [34,42,46,79,347,349,383] [42,64,185,193,247,251,283,439] [61,55,53,13,11,31,33,15,35,37,57,51] [67,39,62,47,53,42,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [53,51,42,33,15,7] [20,25]) (.o8 [32,36,50,52] [16,42,46,48,58,66] [28,46,62,64,75,85,107,121,123,273] [42,349,351,353,355,357,449,493,513] [188,330,351,187,294,356,355,349,129,196,346,54,36,28] [355,243,185,79,188,68,64,48,52,42,50,32,28] [141,75,60,83,46,54,50,42,252] [390,121,78,330,184,187,73,141,417,189,66,62,36,50,14])
set_option maxRecDepth 4000 in
def db_1_2 : OTree Clause :=
  .n (.n (.p [38,3,5,7,9,11,13,15,17,51] [188,60,66,62,64,42,46,7]) (.v [1,11,13,15,31,33,35,37,51,55,57,59,61]) (.v [42,48,54,58,60,64]) (.v [32,42,48,52,111,427]) (.v [14,32,507]) (.v [82,131,54,62,46,42,50,28]) (.v [64,38,57,61,41,63,53,50,35,32,25,21,15,7]) (.v [242,355,85,351,75,135,197,188,48,60,24])) (.n (.p [76,338,108] [72,188,42,48,14]) (.v [3,11,19,21,23,31,39,41,43,51,63,67]) (.v [9,17,23,27,29,47,49,55,59,65,67]) (.v [48,54,66,189,191,231,347,421]) (.v [75,79,85,188,50,129,46]) (.v [67,82,188,63,45,42,50,34,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [34,32]) (.v [47,55,35,50,33,15,7])) (.o8 [134,384,164] [24,46,50,58,64] [14,26] [32,42,44,73,191,193,221,227] [83,50,44,40] [53,38,41,46,63,43,50,31,23,21,19,17,15,13,11,9,7,5,3] [140,48,44,42,52,16] [184,189,131,66,52,357,24]) (.o8 [194,450,226] [44,46,50,58,62] [16,58,131,249,267] [14,36,50,68,135,183,351,371,391,463] [188,273,196,251,247,184,192,64,66,42,50,44,28] [54,44,47,51,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [350,142,58,64,66,62,48,38,34,16] [74,242,48,24]) (.o8 [298,424,338] [5,13,19,27,33,39,45,51,57,59,63,65] [40,46,64,66,73,123,125,229] [28,36,299,301,305,331,489,509] [87,299,188,129,62,141,58,52,28] [188,242,302,62,28] [184,252,141,131,212,188,62,135,16] [58,36,49,64,42,53,46,7]) (.o8 [34,36,40,42] [28,34,62,66,68] [42,44,48,87,403,513] [28,54,195,199,219,519] [182,126] [83,107,87,125,355,73,188,66,64,62,46,28] [79,242,75,48,54,62,42,24] [75,186,14,189,62,46,54,38]) (.o8 [1,3,5,7,9,31,35,39,41,43,45,47,49] [40,44,62,66,68] [62,197,199] [38,46,64,85,123,439] [59,61,57,13,11,31,33,17,35,51,53,55] [348,184,294,83,77,68,243,188,66,50,28] [62,34,69,55,52,46,42,27,24] [67,65,39,21,23,19,31,55,41,53]) (.o8 [32,50,52,56] [16,42,48,54,58,66] [34,48,135,175,347,383] [42,347,349,351,353,399,449] [304,469,330,351,294,353,349,36,28] [67,47,52,42,50,32,28,27,25,23,19,17,13,9,5] [49,67,63,34,47,55,53,50,42,15,7] [129,188,64,66,62,36,48,46,50,14])
set_option maxRecDepth 4000 in
def db_1_3 : OTree Clause :=
  .n (.n (.p [44,42,38,3,5,7,9,11,13,15,17,53,57] [141,129,66,68,62,54,42,46,7]) (.v [30,40,50,54,64]) (.v [9,17,23,27,29,37,43,47,49,55,65]) (.v [50,52,64,68,185,239,287]) (.v [62,303,305]) (.v [66,59,55,62,37,34,33,31,28,17,15,13,11]) (.v [59,53,47,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [143,448,353,357,351,135,133,139,48,66,42])) (.n (.p [78,376,102] [49,54,7]) (.v [3,11,19,21,23,31,39,41,43,55,63,65]) (.v [9,17,23,27,37,43,47,55,59,61,69]) (.v [36,38,48,58,117,433]) (.v [294,242,188,62]) (.v [139,56,302,83,85,50]) (.v [45,43,35,25,15,7]) (.v [128,189,60,64,46,50,304])) (.o8 [138,470,170] [24,50,58,62,68] [26,28] [32,247,249] [83,42,44,38,33,31,27,25,23,21,17,15,13,11,9,7,5,3] [139,188,83,52,54,42,28] [39,43,35,25,15,7] [248,198,354,295,245,186,185,64,66,52,58,48,46,24]) (.o8 [198,506,220] [44,50,56,62,64] [16,46,85,95,401] [36,42,46,50,109] [184,240,249,60,64,62,140,303,42,50,44,36,28] [241,188,129,163,135,142,56,133,62,32,28] [85,350,298,87,68,64,66,50,48,38,296,16] [52,35,33,15,7]) (.o8 [302,464,328] [14,48,52,66,68] [68,135,141,143,183,351,355,357,463] [28,42,77,83,107,299,303,335] [82,141,54,46,52,44,28] [68,62,28,54,52,42,46,32] [283,73,243,75,185,62,68,64,54,44,42,34,16] [184,188,83,74,264,240,346,62,46,14]) (.o8 [34,38,44,48] [28,40,52,62,68] [44,62,73,77,121,187,227] [28,42,66,193,219,441] [462,126] [84,295,353,241,78,273,184,243,64,52,32,28] [79,75,48,52,58,42,24] [295,62,68,48,54,38,14]) (.o8 [14,32,50,54] [44,48,62,66,68] [46,58,135,173,347] [16,34,42,46,95] [57,62,42,53,50,45,39,36,35,33,31,28,27,25,23,21,19,15,13,11,7,5,3] [184,272,243,68,189,66,62,28] [141,83,188,66,64,34,52,58,46,42,24] [65,59,49,17,27,23,29,67,55,37]) (.o8 [32,50,58,60] [28,36,42,46,54,68] [28,40,66,77,107,125,299,441] [24,52,195,197,215,497] [49,64,63,43,45,41,53,50,38,35,33,31,25,21,15,9,7,5,3] [188,68,66,46,52,42,50,32,28] [67,62,34,47,39,55,53,50,42,27,24,19] [79,75,189,66,346,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_1_4 : OTree Clause :=
  .n (.n (.p [42,40,3,5,7,9,11,13,15,17,19,21,27,29,33,35,53,55] [188,51,46,7]) (.v [30,52,54,62,64]) (.v [9,17,23,27,29,37,43,49,55,59,69]) (.v [28,60,133,163,301]) (.v [43,41,39,37,35,33,31,28,23,21,19,11,9,7,5,3]) (.v [65,67,59,55,39,37,49,41,50,34,31,27,23,21,19,17,11,9,3]) (.v [49,67,46,43,50,32,31,27,23,21,19,17,15,13,11,9,7,5,3]) (.v [131,83,188,60,135,46,50,304])) (.n (.p [80,462,126] [83,68,51,7]) (.v [3,11,19,21,23,31,39,41,51,53,65,67]) (.v [9,17,23,27,37,43,49,55,59,65,69]) (.v [36,38,48,54,113,429]) (.v [84,133,58,50,83,52,46,44,42,28]) (.v [42,50,34,33,31,28,27,25,23,21,19,17,15,13,11,9,5,3]) (.v [72,138,54,62,48,52,44,46]) (.v [84,131,40,50,304])) (.o8 [142,510,164] [32,38,50,62,68] [131,141,249] [48,66,83,87,125,441,475] [57,42,45,41,38,35,33,31,27,25,23,21,17,15,13,11,9,7,5,3] [141,194,82,56,302,54,42,44,32] [63,57,66,55,48,39,42,53,47,16,33,27,25,19] [187,347,188,64,52,58,398,48,46,24]) (.o8 [240,296,244] [5,13,19,25,27,33,39,45,51,57,59,69] [32,85,401] [36,50,68,131,135,183,243,249,279,351,391,463] [348,192,54,129] [54,42,47,51,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [45,55,38,47,43,34,16,33,27,25,7] [63,59,53,48,41,54,46,39,51,43,33,45,27,57,23,21,19]) (.o8 [346,400,354] [24,34,48,60,62] [50,73,75,109,185,191,245] [34,38,52,75,77,111,241,277,287,333] [84,64,62,54,46,52,44,36,28] [188,242,28,62] [54,51,25,15,7] [39,51,33,7]) (.o8 [34,42,44,48] [28,44,48,56,62] [40,42,46,79,347,349,387] [28,68,243,273,355] [442,182] [132,40,52] [62,34,54,52,59,39,51,42,33,27,24,19] [57,63,51,33,7]) (.o8 [14,32,54,58] [7,15,21,25,35,41,45,49,53,57,61,67] [46,64,83,85,123,439,473] [52,58,64,66,185,235,287,293] [56,62,46,43,53,50,41,39,36,31,23,21,19,11,3] [41,67,63,39,53,42,50,35,32,31,25,23,21,19,15,11,7,3] [84,79,298,87,83,188,48,50,42,304] [61,67,37,17,27,23,29,47,59,49]) (.o8 [34,36,50,60] [28,36,42,60,66,68] [64,189,197,353,355] [62,64,68,185,239] [35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [58,62,53,67,43,50,32,31,23,21,19,11,3] [303,342,78,199,523,185,351,135,197,58,64,66,82,245,296,50,24] [175,294,60,48,135,133])
set_option maxRecDepth 4000 in
def db_1_5 : OTree Clause :=
  .n (.n (.p [70,132,76] [193,252,292,185,211,83,64,66,38,42,7]) (.v [38,42,50,64,66]) (.v [9,17,23,27,29,37,43,61,65,67,69]) (.v [28,34,42,52,68,133,163,169,183,335]) (.v [75,85,77,298,44]) (.v [73,62,46,41,42,50,34,33,31,28,27,23,21,19,17,15,13,11,9,3]) (.v [188,68,40,66,46,50,32,28]) (.v [42,33,15,7])) (.o8 [84,502,124] [3,11,19,21,23,31,39,41,53,63,65,67] [9,17,23,27,37,47,49,55,61,65,67] [28,36,64,131,135,163,179,243,249,273,279,351,459] [54,58,51,57,63,46,42,39,33,28,27,25,19,13,5] [44,46,62,43,50,34,31,28,23,21,19,11,3] [52,43,46,35,25,15,7] [189,48,129,40,54]) (.o8 [184,246,192] [32,44,50,62,68] [191,193,195,399] [32,42,50,64,75,109,123,283] [78,86,60] [355,349,398,135,163,450,506,252,251,133,301,83,64,302,42,44,32,28] [57,35,25,15,7] [180,349,473,83,79,469,353,36,66,46]) (.o8 [242,346,244] [5,13,19,25,27,33,39,47,51,57,59,65] [36,42,64,131,135,169,179,243,279,283] [38,42,46,64,123] [55,43,53,50,41,44,39,31,28,27,23,21,19,17,11,9,3] [188,186,198,28] [346,193,184,188,243,87,298,68,44,195,75,296] [60,295,78,135]) (.o8 [350,456,396] [24,34,62,66,68] [46,48,68,75,127,285] [28,34,135,163,347,351,383,415] [50,44,40] [188,185,128,60,64,62,52,28] [75,64,59,62,55,51,42,34,16,33,27,25,15,19] [46,43,52,55,51,33,7]) (.o8 [36,40,46,48] [28,44,52,60,62] [52,54,68,133,141,183,301,305,341,463,497,499] [38,48,64,73,123,191,193,231,419,439] [49,43,39,45,5,3,7,9,33,31,35,37] [243,194,58,189,64,46] [87,135,79,75,64,68,34,54,52,46,42,24] [69,59,47,27,23,29,37,67,61,55]) (.o8 [14,36,52,56] [7,15,21,25,35,41,45,49,57,61,63,69] [24,131,133,159,241,249,301] [28,349,351,353,355,357] [79,75,83,73,86,46,42,62,28] [67,47,53,42,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [87,83,188,68,48,64,34,54,50,42,24] [49,47,35,41,7,39,31,45,43]) (.o8 [34,50,54,56] [28,36,48,64,66,68] [28,66,189,219,353] [24,68,295,357,377] [84,56,46,54,64,42,62,34,28] [188,68,40,64,54,48,50,32,28] [83,59,188,67,62,47,53,42,33,15,7] [121,345,123,187,184,73,75,64,48,62,46,77])
set_option maxRecDepth 4000 in
def db_1_6 : OTree Clause :=
  .n (.n (.p [70,178,122] [241,129,188,68,60,64,66,38,42,7]) (.v [40,42,50,54,64]) (.v [9,17,23,27,29,37,47,49,55,67,69]) (.v [52,139,143]) (.v [188,192,87,138,83,58,50,48,44,42,28]) (.v [344,169,179,347,298,296,64,130,138,46,42]) (.v [188,185,60,40,66,46,50,28]) (.v [47,55,35,62,50,33,15,7])) (.o8 [106,642,108] [3,11,19,21,23,31,39,43,53,55,63,65] [9,17,23,27,37,55,59,61,65,67,69] [36,50,64,75,79,109,123,243,279,391] [129,251,304,133,248,139,52] [59,67,3,41,46,62,43,50,34,33,31,28,27,23,21,19,17,11,9,7,5] [189,129,56,64,62,52,48,42,16] [131,188,83,68,46,50,24]) (.o8 [184,284,230] [32,46,56,62,64] [24,253] [28,68,141,143,163,183,463] [142,130,44] [73,354,242,79,83,42] [140,66,38,64,68,52,46,34,16] [85,36,64,66,58,52,40,46,24]) (.o8 [242,386,280] [5,13,19,25,27,33,39,51,57,63,65,69] [42,46,73,85,193,197,229,493] [58,64,139,141,179,459,479] [50,41,44,39,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [186,353,297,294,241,399,272,243,355,246,244,64,42,28] [38,47,43,34,16,33,27,25,7] [63,41,33,15,7]) (.o8 [376,620,378] [24,40,52,60,68] [48,60,133,175,297] [38,48,79,83,347,349,353,385,399,475] [186,56,196,194,133,141] [79,242,189,186,66,62,52,42,32,28] [25,15,7] [295,189,58,48,62,66,38,14]) (.o8 [40,42,44,46] [28,48,52,62,66] [16,60,143] [14,36,50,64,179,419,459,587] [49,47,45,43,5,3,7,9,33,31,41,35] [461,403,497,181,400,521,143,58,66,52,28] [243,179,79,241,135,74,64,68,296,54,42] [69,59,67,17,27,23,29,43,55,37]) (.o8 [16,34,50,52] [7,15,21,25,35,45,49,53,57,61,63,67] [42,66,77,79,125,295,335] [24,401,403,411] [79,77,241,75,85,48,46,28] [188,78,48,64,56,66,50,32,28] [47,34,54,53,42,33,15,7] [51,33,7]) (.o8 [36,50,52,58] [28,42,46,48,64,66] [50,56,64,66,131,179,181,293] [14,66,193,195,197,211,441,461,503] [73,56,46,54,64,42,62,34,28] [68,55,62,53,66,43,50,32,31,28,23,21,19,11,3] [190,403,214,196,24] [188,75,58,48,129,62,135,46,50,77])
set_option maxRecDepth 4000 in
def db_1_7 : OTree Clause :=
  .n (.n (.p [72,198,86] [179,169,381,243,459,131,248,351,135,60,64,42,32]) (.v [40,50,54,62,66]) (.v [9,17,23,27,29,37,47,59,61,65,67]) (.v [28,36,50,52,139,163,469,643]) (.v [83,54,58,50,62,48,44,42,28]) (.v [199,303,300,52]) (.v [295,75,140,241,60,46,28]) (.v [129,135,85,79,75,46,54,50])) (.o8 [128,218,162] [3,11,19,21,23,31,41,43,51,53,63,67] [9,17,23,27,49,55,59,61,65,67,69] [28,46,56,66,75,77,107,115,125,241,273,293,337] [130,85] [54,44,47,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [55,51,52,46,35,25,15,7] [35,50,33,15,7]) (.o8 [186,328,220] [38,44,46,50,64] [34,133,297] [28,46,56,64,66,241,273,293,337,345] [131,240,303,68,188,141,129,50] [141,82,218,36,64,302,62,54,44,32,28] [55,38,46,43,25,15,7] [189,68,64,242,36,52,40,54,46,24]) (.o8 [246,440,292] [5,13,19,25,27,39,45,47,51,57,59,65] [14,73,77,83,93,187,191,211,297,303,399] [24,58,133,135,159,295,301,343,351,377] [63,54,42,53,51,41,39,36,31,28,23,21,19,11,3] [143,79,302,298,48,52,42] [185,129,68,50,44,42,16] [87,125,331,186,77,509,623,83,214,36,66,34,24]) (.o8 [30,40,46,48] [24,48,52,62,68] [54,58,129,141,195,197,235,499] [38,44,64,66,68,293] [242,352,356,62] [196,79,242,194,186,188,56,133,46,32] [135,75,48,58,62,54,34,42,24] [64,55,51,33,7]) (.o8 [1,3,5,7,9,31,33,35,37,39,41,47,49] [34,44,52,62,66] [56,62,129,133,177,187,233] [16,34,50,66,68,181,183,461,463] [49,47,41,43,5,3,7,9,31,35,37,39] [79,58,40,189,64,129,66,52,46,32,28] [64,68,59,51,42,33,15,7] [67,43,55,21,23,19,31,51,53,41]) (.o8 [16,34,54,58] [7,15,21,29,35,41,45,57,61,63,67,69] [58,64,129,135,179,189,235] [24,46,83,85,103,399,401,411,473] [163,60,48,28] [84,83,188,68,58,40,302,42,50,28] [49,41,47,39,35,54,50,33,45,7] [52,38,50,14]) (.o8 [36,52,54,58] [28,42,46,58,60,64] [42,50,60,131,133,169,241,245,283,291,297,335,339] [42,44,64,83,87,123,439,471,513,523] [189,193,82,85,58,42] [398,355,64,356,346,62,244] [67,62,47,53,42,33,15,7] [178,511,199,441,193,64,66,38,142])
def db1 : OTree Clause := .n db_1_0 db_1_1 db_1_2 db_1_3 db_1_4 db_1_5 db_1_6 db_1_7

set_option maxRecDepth 4000 in
def db_2_0 : OTree Clause :=
  .n (.n (.p [26,5,7,13,15,19,21,29] [55,51,43,49,46,7]) (.v [50,54,56,60]) (.v [28,42,58,64,66,68]) (.v [24,62,185,197,215]) (.v [28,44,62,64,247,273,437,439]) (.v [59,42,51,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [300,294,344,355,64,298,302,28]) (.v [78,85,376,135,60,24])) (.n (.p [74,242,78] [72,353,188,349,42]) (.v [42,50,54,62,64]) (.v [9,17,23,27,29,43,47,49,55,59,61]) (.v [28,52,54,143,163,519]) (.v [134,138,83,42]) (.v [54,63,46,45,42,50,34,33,28,27,25,19,13,5]) (.v [297,295,175,187,188,111,135,77,73,52,133,48]) (.v [62,50,33,15,7])) (.o8 [130,272,162] [3,11,19,21,23,31,41,51,53,55,63,67] [9,23,27,29,37,43,47,55,59,61,69] [32,50,139,399,465] [74,50,82] [54,48,38,45,47,63,43,50,34,33,28,27,25,23,19,17,13,9,5] [189,50,42,46,16] [50,33,15,7]) (.o8 [188,370,210] [38,46,50,62,64] [50,129,131,185] [32,44,56,249,451] [84,57,83,42,53,50,41,44,39,36,35,33,31,28,27,25,23,21,19,17,15,13,11,7,5,3] [135,296,506,279,131,244,36,32,28] [140,48,64,62,66,50,46,34,16] [243,68,197,186,129,40,54,46,252]) (.o8 [252,508,278] [5,13,19,25,27,39,45,51,57,59,63,65] [46,243,247,349,355] [50,64,189,195,351,353,391,459] [388,403,199,352,513,251,191,188,73,84,82,185,64,62,56,42,44] [62,42,47,51,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [75,295,83,184,85,58,66,44,42] [15,7]) (.o8 [32,36,42,46] [28,34,44,56,66] [44,50,129,133,171,187,191,227,297,339] [62,64,68,243,397] [188,85,75,86,64,62,46,42,52,28] [188,56,64,66,52,42,46,32,28] [59,62,54,47,51,42,33,15,7] [36,64,46,53,54,38,7]) (.o8 [1,3,5,7,9,31,33,35,39,41,43,47,49] [40,44,48,52,68] [34,42,44,68,87,127,443,513] [14,38,66,129,133,165,181,187,191,211,297,333,421,581] [59,61,57,13,11,17,31,33,15,35,37,51] [85,192,50,32] [83,86,79,75,353,62,242,42] [67,63,53,21,23,19,39,55,41,31]) (.o8 [30,36,52,58] [7,21,25,29,35,41,45,49,53,61,67,69] [42,46,64,189,229] [52,54,133,135,295,341,393] [66,58,28,48,64,62,50,38,36] [82,189,60,302,42,50,32] [47,54,53,42,33,15,7] [52,50,14])
set_option maxRecDepth 4000 in
def db_2_1 : OTree Clause :=
  .n (.n (.p [32,5,7,13,15,19,21,27,29,35] [83,129,241,84,188,60,62,42,46,14]) (.v [1,11,13,15,17,31,33,35,37,55,57,59,61]) (.v [42,46,48,54,60,64]) (.v [64,349,351,353,355,357,439,459,523]) (.v [38,42,83,87,399,403,511,513]) (.v [82,85,68,54,44,42,50,34,28]) (.v [72,188,40,68,346,66,50,32,28]) (.v [250,135,184,131,83,68,48,64,60,30,50,42,24])) (.n (.p [74,288,112] [68,43,55,51,7]) (.v [3,11,19,21,23,31,39,41,43,51,53,63]) (.v [9,17,23,27,29,43,49,55,59,61,65]) (.v [28,50,54,129,163,191,195,219,415,643]) (.v [62,83,3,53,46,44,42,37,35,33,31,28,17,15,13,11,9,7,5]) (.v [295,185,302,68,64,52,82,188,85,46,42,50,34,28]) (.v [2]) (.v [131,129,189,58,64,40,66,50,24])) (.o8 [132,334,168] [3,11,19,21,23,39,41,43,51,55,63,65] [6,14] [32,50,52,68,183,423,463] [298,83,50,44,40] [141,79,131,129,54,46,50] [39,40,51,44,43,52,47,35,16,33,27,25,7] [31,48,41,55,39,51,43,24,19]) (.o8 [190,410,214] [38,50,56,62,64] [66,187,189,295] [14,56,131,249,265] [58,74,184,83,42,50] [251,36,64,66,62,54,44,32,28] [142,44,62,66,64,54,46,34,16] [215,185,62,24]) (.o8 [294,354,304] [5,13,19,27,33,39,45,47,51,57,63,65] [40,73,87,193,199] [16,64,79,83,87,95,123,349,353,357,439,523] [42,53,51,41,44,39,36,31,28,23,21,19,17,15,13,11,9,7,5,3] [47,51,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [124,139,143,66,16] [75,242,68,64,36,62,42,46,52,14]) (.o8 [32,40,42,46] [28,34,48,62,68] [50,139,141] [32,36,44,64,85,123,439,489] [140,84] [129,56,64,66,52,42,46,32,28] [79,83,73,353,42] [242,251,140,79,188,46,54,38]) (.o8 [1,3,5,7,9,31,33,39,41,43,45,47,49] [40,44,52,62,66] [54,64,68,133,135,179,183,295,341,345] [42,46,64,243,283] [59,61,57,13,11,31,33,15,35,37,51,53] [82,87,59,243,129,66,39,62,47,42,50,32,28,27,25,19,13,5] [134,79,347,166,40,46,42] [22,27,25]) (.o8 [32,36,50,54] [16,42,46,48,60,64] [46,50,62,64,75,85,109,121,123] [24,46,48,243,285,355,377,495] [224,330,351,508,187,294,355,349,196,36,28] [354,185,79,188,68,48,52,42,50,32,28] [75,60,83,46,54,50,42,252] [84,83,64,66,62,36,48,46,50,14])
set_option maxRecDepth 4000 in
def db_2_2 : OTree Clause :=
  .n (.n (.p [40,3,5,7,9,11,13,15,17,51,53] [185,131,241,141,370,349,189,62,64,42,14]) (.v [1,11,13,15,31,33,35,37,53,55,57,59,61]) (.v [42,48,54,58,64,68]) (.v [48,68,85,87,127,443,495]) (.v [14,56,141]) (.v [73,184,83,54,62,46,42,28]) (.v [82,185,38,50]) (.v [67,63,41,35,55,53,50,42,15,7])) (.n (.p [76,340,112] [83,73,188,58,62,135,7]) (.v [3,11,19,21,23,31,39,41,43,51,65,67]) (.v [9,17,23,27,29,47,49,55,59,67,69]) (.v [38,64,73,79,123,189,385]) (.v [74,86,56]) (.v [129,56,77,302,75,139,188,85,46,50,34,28]) (.v [399,30]) (.v [67,46,55,39,63,50,43,27,24,19])) (.o8 [134,386,166] [24,46,50,58,68] [14,28] [44,56,133,143,171,297,403] [42,40,33,31,27,25,23,21,13,11,5,3] [33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [55,67,51,59,48,39,44,41,52,35,37,33,31,23,21,15,19] [84,355,52,58,48,46,24]) (.o8 [194,452,228] [44,46,50,58,64] [64,66,185,187,241,293,345] [14,50,62,141,177,457] [84,64,66,56,83,42,50,44,28] [53,55,43,51,31,23,21,19,17,15,13,11,9,7,5,3] [142,58,64,66,62,48,38,34,16] [72,188,242,52,48,24]) (.o8 [298,428,340] [5,13,19,27,33,39,45,51,57,59,63,69] [32,46,50,64,75,109,123] [24,50,129,133,159,187,195,215,301,339] [302,143,352,188,129,52,28] [189,129,54,42] [122,499,141,64,54,16] [242,355,251,139,56,66,62,64,42,46,14]) (.o8 [34,36,42,46] [28,40,44,52,56] [56,133,141,301,305] [28,42,54,62,64,219] [72,194] [186,188,36,66,64,62,52,46,32,28] [242,75,48,54,62,58,42,24] [295,68,14,38,36,66,62,46,54]) (.o8 [1,3,5,7,9,33,35,37,39,41,43,45,47] [44,48,52,56,62] [24,73,75,77,83,103,185,187,215,241,251,303] [34,38,46,66,87,125,441,511,515] [29,27,17,25,5,3,11,13,7,9,19,21,23,15] [59,188,129,57,45,66,39,62,47,42,50,32,28,27,25,19,13,5] [87,83,185,79,64,34,52,58,46,42,24] [65,61,37,17,27,23,29,47,59,67]) (.o8 [32,50,52,58] [16,42,48,54,60,64] [34,48,135,143,175,351,357,383,455] [42,54,347,351,353,399,449] [84,58,48,66,50,38,36,28] [47,52,42,50,32,28,27,25,23,19,17,13,9,5] [30,34] [128,62,50,142])
set_option maxRecDepth 4000 in
def db_2_3 : OTree Clause :=
  .n (.n (.p [46,3,5,7,9,11,13,15,17,51,53,55,57,59] [83,513,193,241,246,66,68,62,188,42,46,87]) (.v [30,40,50,64,66]) (.v [9,17,23,27,29,37,43,47,55,59,61]) (.v [28,32,64,241,249,273,301,305,329,345,459,639]) (.v [14,52,303]) (.v [64,252,143,57,59,78,135,83,55,62,37,46,42,50,33,31,28,17,15,13,11]) (.v [49,53,47,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [47,53,42,33,15,7])) (.n (.p [78,390,108] [126,355,371,141,68,48,14]) (.v [3,11,19,21,23,31,39,41,43,55,63,67]) (.v [9,17,23,27,37,43,47,55,59,67,69]) (.v [36,38,48,75,79,243,247,279,285,349,385]) (.v [87,188,58,62,83,46,44,42,28]) (.v [59,188,63,45,42,50,34,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [52,39,50,44,43,46,16,31,23,21,19]) (.v [199,355,187,251,189,64,66,252])) (.o8 [138,472,172] [24,50,58,64,68] [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] [32,44,77,297,329] [42,44,38,37,33,31,28,27,25,23,21,17,15,13,11,9,7,5,3] [142,168,135,188,83,52,42,28] [66,68,55,40,44,53,35,37,33,31,15] [75,83,85,295,245,185,131,64,52,357,58,48,46]) (.o8 [198,508,224] [44,50,58,62,64] [34,87,403] [14,68,135,141,183,351,355,371,463] [57,82,42,53,50,41,44,39,36,35,33,31,28,27,25,23,21,19,15,13,11,7,5,3] [357,48,28] [122,141,64,50,16] [63,58,53,48,41,54,46,39,51,43,33,45,27,57,23,21,19]) (.o8 [302,468,330] [14,48,56,62,66] [30,139,399] [28,36,42,44,79,107,349,389] [242,352,185,199,356,62] [54,52,42,46,39,51,35,32,28,27,25,21,19,15,13,7,5] [73,243,75,185,62,68,64,54,44,42,34,16] [294,240,298,46,188,62]) (.o8 [34,38,46,48] [28,40,52,66,68] [28,54,139,143,163,519] [32,36,75,79,243,279,381] [128,192] [295,353,186,78,273,189,346,64,52,32,28] [87,188,349,85,78,357,52,68,24] [79,75,188,62,68,64,48,36,54,38,14]) (.o8 [14,32,50,56] [7,15,21,25,29,35,41,45,57,61,67,69] [24,46,48,77,103,299,337] [28,42,52,77,87,107,111,297,335,403,415,513] [87,302,56,62,46,42,53,50,41,39,36,31,23,21,19,11,3] [59,129,45,66,39,62,47,53,42,50,35,32,31,28,27,25,19,17,15,13,11,9,7,5,3] [83,188,66,64,34,52,58,46,42,24] [69,59,65,17,27,23,29,55,37,49]) (.o8 [32,52,54,56] [28,36,42,46,58,66] [52,66,129,135,181,189,393] [24,40,52,64,66,215] [84,56,133,302,50,38] [139,189,68,302,52,42,50,32] [62,189,129,34,47,39,55,53,50,42,27,24,19] [84,83,75,66,68,36,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_2_4 : OTree Clause :=
  .n (.n (.p [40,3,5,7,9,11,13,15,17,21,23,25,27,31,33,51,57] [134,48,142]) (.v [30,54,62,64,66]) (.v [9,17,23,27,29,37,43,49,55,67,69]) (.v [28,60,135,163,351]) (.v [139,50,52,44]) (.v [184,192,46,188,28,62]) (.v [54,39,41,48,67,46,43,50,31,28,23,21,19,11,3]) (.v [83,188,60,401,245,135,46,50,24])) (.n (.p [82,476,114] [68,51,7]) (.v [3,11,19,21,23,31,39,41,51,55,63,65]) (.v [9,17,23,27,37,43,49,59,61,65,67]) (.v [36,50,54,139,399,469]) (.v [58,50,63,83,52,46,44,42,41,39,31,28,23,21,19,11,3]) (.v [44,47,62,43,50,34,28,27,23,17,9]) (.v [143,301,134,48]) (.v [83,131,189,40,66,46,50,24])) (.o8 [142,512,168] [32,38,50,64,68] [133,143,301] [46,64,73,85,123,193,197,229,439] [42,45,41,38,37,35,33,31,27,25,23,21,17,15,13,11,9,7,5,3] [191,218,295,493,227,299,85,129,77,79,139,54,42,44,32,28] [140,66,48,44,42,16] [248,353,245,297,295,185,347,64,52,58,48,46,24]) (.o8 [240,298,246] [5,13,19,25,27,33,39,45,51,59,63,69] [32,42,64,129,131,169,179,185,221,283] [42,50,68,135,139,169,183,351,353,391,449,463,483] [67,85,302,62,61,57,54,83,43,53,50,41,44,39,35,31,28,25,23,21,19,15,11,7,3] [69,57,36,49,67,41,52,45,47,39,51,35,27,25,21,19,15,13,7,5] [55,38,47,43,34,16,33,27,25,7] [129,184,139,189,242,54,46]) (.o8 [346,402,356] [24,34,48,60,66] [42,46,73,75,185,229,283] [34,38,46,75,245,247,277] [356,188,349,86,85,62,46] [79,353,294,186,189,52,42] [78,16] [189,68,353,66,459,64,46,248,75,197,186,72,193,302,14]) (.o8 [34,42,46,48] [28,44,48,56,66] [24,52,139,141,159,497] [50,249,251] [43,45,39,41,5,3,7,9,33,31,35,37] [128,40,52] [141,299,131,168,188,129,135,243,68,34,52,46,42,24] [140,46,42,54,38]) (.o8 [14,32,54,60] [7,15,21,25,35,41,45,49,53,57,63,67] [48,54,73,77,113,187,191,231,297,341] [58,64,249,251,459,479] [64,62,48,46,43,53,50,41,45,39,36,35,31,28,25,23,21,19,15,11,7,3] [56,59,37,49,67,47,50,32,27,23,17,9] [141,302,85,79,298,439,123,83,188,68,64,50] [61,65,49,17,27,23,29,43,55,59]) (.o8 [34,36,52,54] [28,36,42,64,66,68] [40,52,64,66,189,353,387,393] [62,64,68,241,345] [67,53,44,51,34,31,28,23,21,19,17,15,13,11,9,7,5,3] [49,59,62,67,47,43,50,32,27,23,17,9] [188,34,47,53,42,33,15,7] [198,514,131,402,78,73,243,64,42,46,50])
set_option maxRecDepth 4000 in
def db_2_5 : OTree Clause :=
  .n (.n (.p [70,134,78] [236,347,192,403,79,72,357,349,60,87]) (.v [38,42,52,54,66]) (.v [9,17,23,27,29,37,47,49,55,59,61]) (.v [50,52,64,139,179,399,419,459]) (.v [86,56,298,44]) (.v [79,60,193,75,138,189,85,62,46,42,28]) (.v [129,185,189,54,46,50]) (.v [41,47,67,55,35,62,50,33,15,7])) (.o8 [86,516,108] [3,11,19,21,23,31,39,41,55,63,65,67] [9,17,23,27,37,47,49,55,61,65,69] [28,36,64,135,139,163,179,351,353,459,469] [57,83,44,41,39,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [82,48,54,46,62,50,28] [55,39,40,53,51,44,43,35,37,33,31,23,21,15,19] [131,188,68,48,439,123,64,40,50,24]) (.o8 [184,248,194] [32,44,56,62,64] [245,247,249,401] [42,50,64,66,189,353,391] [107,60,246,75,48,46,28] [349,398,135,163,450,506,252,251,304,84,133,301,400,83,64,302,42,44,32,28] [35,25,15,7] [83,331,77,79,141,185,36,64,66,58,52,40,46,24]) (.o8 [242,348,246] [5,13,19,25,27,33,39,47,51,57,59,69] [36,46,131,135,173,243,279] [38,48,64,85,123,401,419,439,495] [53,50,41,44,39,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [189,198,304,399,243,355,248,244,75,68,64,52,42] [184,135,350,64,68,66,44,54,38,34,16] [65,62,59,53,48,41,39,51,43,33,27,24,19]) (.o8 [352,466,382] [24,40,48,52,62] [46,131,135,173,243,245,347] [34,56,141,401,487] [44,39,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [60,64,28,32,62,52,42,46] [52,74,64,62,46,42,34,16] [43,52,55,51,33,7]) (.o8 [36,42,44,46] [28,44,52,62,66] [46,48,68,79,127] [34,48,66,129,133,175,181,187,223,231] [47,49,39,43,5,3,7,9,33,31,35,37] [141,479,281,460,139,58,40,64,66,46,32] [84,355,112,135,122,75,64,401,245,54,46] [61,65,47,17,27,23,29,37,59,55]) (.o8 [14,36,52,58] [7,15,21,25,35,41,45,49,57,61,67,69] [50,52,131,133,241,287,339] [28,36,349,351,353,355,469,489] [188,294,111,346,77,73,52] [56,44,41,66,63,39,53,42,50,32,31,28,23,21,19,11,3] [84,300,351,77,75,83,188,68,48,64,401,245,296,54,50,42,252] [49,47,39,31,7,37,45,41,35]) (.o8 [34,50,54,58] [28,42,46,48,54,58] [28,40,52,64,66,219] [66,295,301,303,351,353,357,461] [185,400,74,251,129,179,73,131,54,64,42] [129,139,189,40,54,48,28] [129,59,188,67,62,47,53,42,33,15,7] [120,141,62,50,14])
set_option maxRecDepth 4000 in
def db_2_6 : OTree Clause :=
  .n (.n (.p [70,180,124] [240,7]) (.v [40,42,50,54,66]) (.v [9,17,23,27,29,37,47,49,59,61,65]) (.v [42,46,50,135,169,173,347,391]) (.v [134,79,138,83,42]) (.v [79,64,66,56,188,84,46,42,50,34,28]) (.v [130,242,185,60,40,302,46,50,32]) (.v [83,60,40,46,66,250,62,50,252])) (.o8 [128,184,130] [3,11,19,21,23,31,39,43,53,55,63,67] [9,17,23,27,43,47,49,55,59,61,67] [36,44,48,64,75,123,247,279,285,439] [44,41,39,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [67,41,3,5,46,62,43,50,34,33,31,28,27,23,21,19,17,11,9,7] [86,79,188,56,62,48,46] [184,192,248,188,46,50]) (.o8 [184,290,236] [32,46,58,62,64] [24,305] [32,42,73,87,191,193,199,221,403,507,513] [300,248,75,44] [87,301,141,83,58,302,52,42,44,28] [130,138,75,38] [355,351,141,353,377,357,58,24]) (.o8 [242,392,286] [5,13,19,25,27,33,39,57,59,63,65,69] [42,46,64,73,123,229] [24,52,58,64,139,159,179,459,479] [188,302,185,64,84,83,56,54,42,44,36,28] [132,302,52] [55,44,39,53,47,41,43,34,16,31,23,27,21,19] [52,62,41,54,34,39,43,33,24,7]) (.o8 [398,482,422] [24,40,52,62,66] [42,44,64,73,77,123,187,227,335,345] [16,68,131,133,141,183,241,267,305,319] [356,64,489,56,355,351,135,128,82,73,87,141,62,46,42,52,36,28] [295,172,349,85,78,242,189,133,62,52,42,46,28] [64,59,62,54,47,51,42,33,15,7] [84,242,135,349,294,58,351,48,62,87]) (.o8 [40,42,46,48] [28,48,52,62,68] [42,48,83,87,475,513] [36,64,66,189,193,225,349,353,439,441,469] [47,43,37,45,5,3,7,9,33,39,31,41] [135,248,400,141,521,79,299,73,143,58,40,189,129,66,52,46,244,28] [79,193,241,74,64,68,296,402,54,52,46,42,24] [61,65,59,17,27,23,29,43,55,47]) (.o8 [16,34,50,54] [7,15,21,25,35,45,49,53,57,61,63,69] [42,46,66,68,79,125,127] [24,34,36,66,77,87,103,125,331,509,623] [87,64,48,46,62,52,50,36,28] [185,189,355,351,135,298,64,56,66,42,50,32,28] [62,49,37,61,59,54,50,42,27,29,23,17] [49,43,38,55,46,33,7]) (.o8 [36,50,52,60] [28,42,46,54,58,64] [56,141,143] [14,195,199,211] [67,53,45,39,51,34,33,31,28,27,25,23,21,19,15,13,11,7,5,3] [142,344,250,77,381,351,82,241,400,131,139,355,522,64,48,36,32,28] [75,85,243,83,214,302,196,129,60,36,64,189,48,131,50,42,24] [84,189,58,42,50])
set_option maxRecDepth 4000 in
def db_2_7 : OTree Clause :=
  .n (.n (.p [72,210,92] [178,443,247,127,75,68,64,38,32]) (.v [40,50,54,64,66]) (.v [9,17,23,27,29,37,49,55,59,61,65]) (.v [62,75,77,83,121,241,247,251,299,303,437]) (.v [48,44,41,39,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [79,143,300,52,349,188,83,46,42,34,28]) (.v [304,353,294,186,189,64]) (.v [35,62,50,33,15,7])) (.o8 [128,228,172] [3,11,19,21,23,31,41,43,51,53,65,67] [9,23,27,29,37,43,47,49,55,59,61] [28,46,77,85,107,299,305,337] [62,56,50,53,83,48,46,42,41,39,31,28,23,21,19,11,3] [39,55,44,63,43,50,34,31,28,27,23,21,19,17,11,9,3] [51,52,46,35,25,15,7] [48,59,66,38,55,34,53,15,7]) (.o8 [186,330,224] [38,44,46,50,68] [36,79,347] [32,56,247,253,431,507] [54,59,84,57,83,42,53,50,41,44,39,36,35,33,28,27,25,21,19,15,13,7,5] [132,140,77,44] [194,248,75,38] [134,278,85,131,68,64,357,36,52,40,54,46,24]) (.o8 [248,448,282] [5,13,19,25,27,39,45,47,51,57,59,69] [42,64,73,83,85,123,197,493] [24,36,52,58,133,159,301,331,343,623] [187,519,224,493,346,188,302,192,85,83,185,62,56,54,42,44,36,28] [135,302,243,129,58,48,62,52,42,28] [350,212,68,50,44,42,34,16] [186,248,84,509,75,224,83,377,292,214,36,64,66,62,54,34,24]) (.o8 [30,42,46,48] [24,48,52,66,68] [40,52,73,111,191] [28,58,141,143,163,521] [184,56,198,138,186,133,62] [79,129,188,56,64,66,52,42,46,32,28] [134,48,58,62,34,42,304] [59,66,62,65,49,37,53,55,51,33,14]) (.o8 [1,3,5,7,9,31,33,35,37,39,43,45,47] [34,44,52,62,68] [54,64,131,135,179,243,289] [38,64,66,193,199,439,441,511,523] [49,47,41,45,5,3,7,9,31,35,37,39] [64,63,52,43,46,39,51,35,32,31,28,27,25,23,21,19,13,11,9,7,5,3] [68,59,51,42,33,15,7] [63,43,51,21,23,19,39,31,41,55]) (.o8 [16,50,52,54] [7,15,21,29,35,45,49,53,57,61,63,67] [34,52,129,191,223] [24,34,42,46,103,411,625] [60,48,28] [188,129,68,58,40,302,42,50,32,28] [184,68,62,188,24] [43,38,63,55,46,33,7]) (.o8 [36,52,56,58] [28,42,46,58,64,66] [60,68,131,133,183,241,291] [34,42,62,301,303,335,449,457,467,513] [129,188,402,139,85,58,46,52,28] [187,399,138,355,191,188,64,243,298,62,66,50,32,28] [59,65,66,62,41,35,47,39,55,50,33,15,7] [390,349,108,48,516,87])
def db2 : OTree Clause := .n db_2_0 db_2_1 db_2_2 db_2_3 db_2_4 db_2_5 db_2_6 db_2_7

set_option maxRecDepth 4000 in
def db_3_0 : OTree Clause :=
  .n (.n (.p [2,5] [54,43,49,46,7]) (.v [50,54,58,60]) (.v [28,46,48,54,64,66]) (.v [24,62,251]) (.v [28,44,56,62,64,273]) (.v [42,51,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [199,187,64,48,36,62,66,50,32,28]) (.v [196,250,131,83,129,189,68,48,64,60,30,50,42,24])) (.n (.p [74,248,80] [192,489,279,238,439,349,62,64,68,355,243,36,298]) (.v [42,50,54,62,66]) (.v [9,17,23,27,29,43,47,49,55,59,67]) (.v [54,189,195,351,353]) (.v [128,83]) (.v [418,179,197,242,128,185,241,296,402,68,64,52,139,188,131,28]) (.v [295,188,185,52,64,48,66,46,50,32,28]) (.v [67,47,55,35,50,33,15,7])) (.o8 [130,282,168] [3,11,19,21,23,31,41,51,53,55,65,67] [9,23,27,29,37,43,49,55,59,61,65] [28,50,52,68,139,163,183,463,483,643] [129,58,163,52,50,82,298,46,42,28] [67,55,61,41,47,63,37,43,50,34,31,27,23,21,19,17,11,9,3] [192,138,129,56,62,196,188,79,50,46] [199,62,66,353,346,190,24]) (.o8 [188,376,214] [38,46,50,62,68] [52,129,133,187] [42,64,79,85,123,349,355,439,493] [141,68,54,85,83,42,50,44] [139,87,141,83,36,64,302,62,54,44,32,28] [142,138,141,48,62,46,16] [40,35,33,15,7]) (.o8 [252,512,282] [5,13,19,25,27,39,45,51,57,59,63,69] [42,64,73,75,123,185,283] [62,64,66,189,397] [178,107,513,142,64,42,44,28] [36,64,66,63,52,42,45,47,39,51,32,28,27,25,19,13,5] [74,83,184,86,58,62,42,296,16] [40,14]) (.o8 [32,36,42,48] [28,34,44,60,62] [54,66,129,133,181,187,341] [16,64,249,251,267,459] [62,56,42,52,51,45,39,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [243,129,189,56,133,64,52,42,46,32] [64,48,41,53,58,62,54,35,42,15,7] [188,303,356,294]) (.o8 [1,3,5,7,9,31,33,35,39,41,45,47,49] [40,44,48,56,62] [16,131,135,141,243,267,355] [32,42,60,64,135,169,179,351,381,449,459] [59,57,53,13,11,17,31,33,15,35,37,55] [142,272,48,54,188,129,62,42,50,32,28] [135,79,75,66,245,34,353,62,54,357,58,46,42,304] [65,63,39,21,23,19,53,41,31,55]) (.o8 [30,36,54,58] [7,21,25,29,35,41,45,49,57,61,63,67] [50,195,197] [36,52,54,133,297,331,341] [64,62,43,45,53,38,36,35,33,31,28,25,21,17,15,13,11,9,7,5,3] [142,349,512,355,192,138,129,189,62,46,42,50,244] [83,131,62,46,188,50,252] [43,38,46,33,7])
set_option maxRecDepth 4000 in
def db_3_1 : OTree Clause :=
  .n (.n (.p [38,5,7,13,15,19,21,27,29,33,35,41] [194,248,62,300]) (.v [1,11,13,15,17,31,33,35,53,55,57,59,61]) (.v [42,46,48,54,64,68]) (.v [50,60,66,131,133,181,241,291,293,339]) (.v [38,42,68,83,87,127,443,483,511,513]) (.v [68,64,28,54,44,42,50,34]) (.v [188,40,68,346,66,50,32,28]) (.v [135,131,83,129,68,48,64,60,30,50,42,24])) (.n (.p [74,292,124] [37,43,55,51,7]) (.v [3,11,19,21,23,31,39,41,43,51,53,65]) (.v [9,17,23,27,29,43,49,55,59,61,69]) (.v [32,48,68,131,135,175,183,243,285,381]) (.v [58,50,63,53,46,44,42,41,39,31,28,23,21,19,11,3]) (.v [168,243,294,77,128,353,78,241,68,52,193,140,139,188,85,46,42,34,28]) (.v [12]) (.v [130,189,48,58,64,40,50,24])) (.o8 [132,336,172] [3,11,19,21,23,39,41,43,51,55,63,67] [8,14] [50,52,197,199,497,517] [47,49,40,39,37,35,33,31,27,25,23,21,13,11,9,7,5,3] [79,131,66,64,54,44,46,296,402,50,28] [69,55,49,44,43,47,16,23,27] [67,52,59,37,48,41,55,39,51,43,27,24,19]) (.o8 [190,414,218] [38,50,58,64,68] [68,241,243,295] [14,60,66,187,199,211,237] [302,138,135,352,60] [184,246,74,83] [87,44,62,66,64,54,46,34,16] [242,64,62,52,48,54,46,24]) (.o8 [294,380,328] [5,13,19,27,33,39,45,47,51,57,63,69] [44,56,75,115,245] [16,34,79,87,95,349,357,383] [53,51,41,44,39,36,35,33,31,28,23,21,19,17,15,13,11,9,7,5,3] [64,54,53,41,49,45,42,46,35,28,25,21,15,7] [83,58,66,64,62,44,42,34,16] [242,68,64,36,62,42,46,52,14]) (.o8 [32,40,42,48] [28,34,48,66,68] [44,46,68,75,127] [62,64,66,199,523] [142,86] [42,51,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [135,75,64,58,62,110,48,52,42,24] [197,251,62]) (.o8 [1,3,5,7,9,31,35,37,39,41,43,45,47] [40,44,52,66,68] [14,34] [46,56,62,64,247,431,437,439] [61,57,59,13,11,31,33,15,35,37,51,55] [44,66,62,47,42,50,32,28,27,23,17,9] [79,353,40,54,52,46,42] [6,15]) (.o8 [32,36,50,56] [16,42,46,48,64,66] [16,42,83,95,399] [24,42,64,83,87,103,123,439,513,523,625] [87,48,68,54,62,50,38,36,28] [185,79,188,68,64,48,52,42,50,32,28] [83,54,53,42,33,15,7] [246,83,64,66,62,36,48,46,50,14])
set_option maxRecDepth 4000 in
def db_3_2 : OTree Clause :=
  .n (.n (.p [40,38,3,5,7,9,11,13,15,17,53] [193,191,83,195,84,62,244]) (.v [1,11,13,15,31,33,37,51,53,55,57,59,61]) (.v [42,48,54,58,66,68]) (.v [32,50,52,133,297,329,339]) (.v [64,66,129,135,179,181,189,191,195,347,351,419,421,459,461]) (.v [54,62,28,46,42,50,34]) (.v [185,38,50]) (.v [64,48,66,63,41,35,47,39,42,33,15,7])) (.n (.p [76,344,122] [128,188,58,62,135,351,142]) (.v [3,11,19,21,23,31,39,41,43,53,55,63]) (.v [9,17,23,27,29,47,55,59,61,67,69]) (.v [38,64,75,79,123,243,385]) (.v [138,302,54,50,56,83,46,44,42,28]) (.v [87,56,246,131,34]) (.v [191,30]) (.v [84,356,294,83,131,46,50,24])) (.o8 [134,388,170] [24,46,50,62,64] [16,24] [32,44,56,171] [298,85,75,44] [53,67,62,42,44,51,32,31,23,21,19,17,15,13,11,9,7,5,3] [51,48,39,42,52,47,35,16,33,27,25,15,19] [248,85,355,187,189,64,52,58,46,304]) (.o8 [194,454,230] [44,46,50,62,64] [38,185,193,247,251] [36,48,64,73,79,123,189,193,225,231,349,439] [64,66,28,56,83,42,50,44] [62,52,55,43,44,47,28,27,23,17,9] [384,277,241,294,177,134,131,62,38,34] [242,68,190,52,48,54,46,24]) (.o8 [298,432,342] [5,13,19,27,33,39,45,51,57,59,65,69] [60,66,129,135,181,189,237] [24,64,66,199,215,523] [73,62,84,58,42,52,44,28] [129,56,28,32,302,62,54,42,46] [282,463,319,240,301,248,513,68,42,34,16] [82,56,346,66,62,64,42,46,14]) (.o8 [34,36,42,48] [28,40,44,52,66] [42,54,135,169,347] [44,56,62,64,251,471,477] [74,248] [188,36,66,64,62,52,46,32,28] [75,68,48,54,62,58,42,24] [188,294,62,46,54,38,298]) (.o8 [1,3,5,7,9,33,35,37,39,41,45,47,49] [44,48,52,56,66] [24,75,77,103,241,247,299] [16,64,131,135,139,179,243,251,267,353] [62,48,43,52,51,45,39,36,33,31,28,27,25,23,21,19,13,11,5,3] [139,196,58,188,129,50] [83,188,79,64,34,52,58,46,42,24] [65,59,37,17,27,23,61,29,43,47]) (.o8 [32,50,52,60] [16,42,48,54,66,68] [42,66,77,83,125,299,303,335,441] [24,34,58,66,131,133,159,181,241,277,293,343] [135,87,58,48,66,62,50,38,36,28] [67,41,49,45,37,61,59,57,55,52,42,50,35,27,25,23,21,17,15,9,7] [67,63,34,47,55,53,50,42,15,7] [43,55,46,33,7])
set_option maxRecDepth 4000 in
def db_3_3 : OTree Clause :=
  .n (.n (.p [46,42,3,5,7,9,11,13,15,17,51,53,57,59] [129,66,68,62,54,42,46,7]) (.v [30,40,52,54,64]) (.v [9,17,23,27,29,37,43,47,55,61,65]) (.v [28,68,241,273,305]) (.v [53,51,48,44,43,41,39,31,28,23,21,19,11,3]) (.v [84,62,46,41,42,50,34,33,31,28,27,23,21,19,17,15,13,11,9,3]) (.v [62,41,58,53,43,50,32,31,23,21,19,11,3]) (.v [35,53,42,33,15,7])) (.n (.p [78,392,110] [250,455,284,347,371,353,349,48,7]) (.v [3,11,19,21,23,31,39,41,43,55,65,67]) (.v [9,17,23,27,37,43,47,55,61,67,69]) (.v [36,38,48,75,245,247,279,285]) (.v [84,188,135,58,62,52,46,28]) (.v [188,63,45,42,50,34,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [63,66,53,48,39,41,43,46,16,31,23,21,19]) (.v [242,248,130,60,252])) (.o8 [138,474,174] [32,38,44,50,64] [71] [32,42,44,79,347,349,381,389] [134,142,48,28] [79,335,73,83,52,54,42,28] [55,49,40,44,43,53,47,35,16,33,31,23,27,21,15,19] [74,249,295,131,58,48,24]) (.o8 [198,514,228] [44,50,62,64,68] [16,34,48,95] [14,36,50,68,183,423,463] [42,53,3,5,50,41,44,39,36,35,33,31,28,27,25,23,21,19,17,15,13,11,7] [129,356,250,163,135,142,56,133,62,54,32,28] [189,511,350,87,68,64,66,50,48,38,34,16] [129,186,143,139,189,48,54]) (.o8 [302,472,336] [14,48,60,62,66] [32,141,401] [36,50,60,141,401,489,501] [242,489,355,351,185,346,199,356,349,75,62,46,36,28] [188,186,133,60,52,28] [72,304,86,212,62,83,42,296,16] [49,55,39,51,33,7]) (.o8 [34,40,42,46] [28,40,60,62,66] [42,48,66,79,125] [62,66,68,241,293] [130,246] [84,294,353,241,186,78,243,64,52,32] [188,349,78,357,135,48,52,68,58,24] [198,355,184,243,188,68]) (.o8 [14,32,50,58] [7,15,21,25,29,35,41,53,57,61,63,67] [42,46,83,85,473,493] [28,36,87,107,403,415,509] [129,188,86,302,56,46,42,50,36,28] [79,356,58,189,62,42,50,32] [188,66,64,34,52,58,46,42,24] [59,47,49,17,27,23,29,61,55,37]) (.o8 [32,52,54,58] [28,36,42,46,58,68] [40,52,133,167,297] [24,62,187,199,215] [53,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [86,305,130,78,135,68,133,302,50,28] [186,83,34,50,304] [186,141,72,241,131,129,50,14])
set_option maxRecDepth 4000 in
def db_3_4 : OTree Clause :=
  .n (.n (.p [40,38,3,5,7,9,11,13,15,17,21,23,25,27,31,33,57] [51,46,7]) (.v [38,42,50,52,54]) (.v [9,17,23,27,29,37,43,49,59,61,65]) (.v [36,48,77,297,331]) (.v [52,47,48,44,39,33,28,27,25,19,13,5]) (.v [83,73,188,131,62,46,50,28]) (.v [67,46,43,50,32,31,28,27,23,21,19,17,15,13,11,9,7,5,3]) (.v [129,133,85,75,188,60,64,66,34,46,50,42,252])) (.n (.p [82,478,116] [51,7]) (.v [3,11,19,21,23,31,39,41,51,55,63,67]) (.v [9,17,23,27,37,43,49,59,61,65,69]) (.v [36,54,139,399,469]) (.v [87,192,84,50,129,52,44]) (.v [39,67,41,45,47,62,43,50,34,33,31,28,23,21,19,11,9,7,5,3]) (.v [134,349,48,44,46]) (.v [131,189,60,40,66,46,50,24])) (.o8 [142,514,172] [32,38,58,62,68] [137] [46,64,193,197,229,439,473] [58,57,53,46,43,45,41,50,38,35,31,25,23,21,19,15,11,7,3] [190,251,244,400] [57,66,55,48,39,42,53,47,35,16,33,27,25,15,19] [41,55,35,33,15,7]) (.o8 [240,300,248] [5,13,19,25,27,33,39,45,51,59,65,69] [66,77,79,83,87,125,295,303,353,357] [46,48,243,247,253,285,349,357,515] [188,46,304,192,184,62,28] [142,240,295,252,251,415,135,141,129,36,64,52,42,32,28] [350,267,349,62,48,131,141,54,34,16] [82,189,242,62,48,54,46,24]) (.o8 [346,410,376] [24,34,48,62,66] [42,46,50,73,109,191,229] [16,52,64,141,143,179,459,497,523] [188,304,349,163,86,85,62,46,52,28] [294,186,302,189,60,52,42] [195,193,186,129,459,64,62,94,296,16] [224,371,295,79,36,52,14]) (.o8 [34,44,46,48] [28,44,48,60,62] [54,58,139,141,479,499] [28,40,42,83,107] [43,47,39,41,5,3,7,9,33,31,35,37] [140,134,46] [243,75,64,68,34,54,52,46,42,24] [67,65,51,21,23,19,39,41,31,53]) (.o8 [14,32,58,60] [7,15,21,25,35,41,45,49,53,57,63,69] [52,54,62,64,129,177,179] [32,46,58,249,453] [62,48,46,53,50,45,39,36,35,33,31,28,27,25,23,21,19,15,13,11,7,5,3] [83,60,40,42,28] [79,298,87,83,188,68,48,64,54,50,42,24] [69,59,55,17,27,23,29,43,61,49]) (.o8 [34,36,52,58] [28,36,46,48,58,66] [40,46,66,75,77,125,241,281,293,337] [24,62,64,68] [53,44,51,34,31,28,23,21,19,17,15,13,11,9,7,5,3] [54,59,62,53,67,47,43,50,35,32,28,27,25,23,21,17,15,9,7] [34,47,53,42,33,15,7] [346,253,355,196,291,249,402,82,243,294,60,64,351,48,62,42,50,77])
set_option maxRecDepth 4000 in
def db_3_5 : OTree Clause :=
  .n (.n (.p [70,138,82] [512,252,243,79,185,221,131,75,129,64,42,7]) (.v [38,42,52,64,66]) (.v [9,17,23,27,29,37,47,49,55,59,65]) (.v [28,64,193,197,199,219,439,523]) (.v [192,56,54,50,64,298,48,44,42]) (.v [59,62,46,41,42,50,34,33,31,28,27,23,21,19,17,15,13,11,9,3]) (.v [185,189,77,40,54,46,50]) (.v [47,67,48,55,35,62,50,33,15,7])) (.o8 [86,518,112] [3,11,19,21,23,31,39,43,51,53,55,63] [9,17,23,27,37,47,49,59,61,65,67] [50,60,129,143,191,195,199,237,403,517] [50,67,56,52,46,44,37,27,23,17,9] [188,356,187,138,73,83,133,46,62,50,28] [56,54,40,44,46,16] [64,47,35,50,33,15,7]) (.o8 [184,252,198] [32,46,50,56,62] [297,299,301,403] [28,32,64,243,247,273,349,355,381,439,639] [60,246,75,48,46,28] [141,56,64,66,54,42,44,32,28] [52,44,40,43,34,16,23,27] [84,189,36,64,66,58,52,40,46,24]) (.o8 [242,350,248] [5,13,19,25,27,33,39,47,51,57,63,69] [36,42,46,64,135,169,173,179] [66,135,139,143,181,351,353,357,461] [84,302,52,50,44] [135,141,129,68,36,64,62,52,42,32,28] [192,185,350,461,64,298,68,66,301,54,38,296,402,16] [78,60,83,243,62,54,46,304]) (.o8 [352,470,388] [24,40,48,52,66] [50,64,131,135,179,243,391] [34,38,68,83,87,127,443,467,483,511] [42,53,51,45,39,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [64,62,55,52,42,46,51,35,32,31,28,17,15,13,11] [64,59,62,55,51,42,34,16,33,27,25,15,19] [60,351,42,52,14]) (.o8 [36,42,44,48] [28,44,52,62,68] [50,52,62,129,177] [34,50,58,131,245,249,277] [43,47,41,45,5,3,7,9,33,31,35,37] [295,79,82,58,40,189,64,129,66,52,46,32,28] [135,79,75,64,68,34,54,52,46,42,24] [61,59,47,17,27,23,29,37,67,55]) (.o8 [14,36,54,56] [7,15,21,25,35,41,45,53,57,61,63,67] [24,50,52,139,159] [32,36,349,351,355,381,489] [133,162,143,68,62,52,50,28] [142,64,60,188,44,302,42,50,32] [83,188,68,48,64,34,54,50,42,24] [49,47,41,43,7,31,45,37,35]) (.o8 [34,50,54,60] [28,42,46,48,54,60] [34,44,66,77,79,125,295,299,349,383,389,441] [54,66,187,195,301,303,341,461] [302,245,240,87,129,82,85,46,54,64,42,62] [139,189,40,54,48,50,28] [59,188,67,62,47,53,42,33,15,7] [198,84,75,60,64,48,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_3_6 : OTree Clause :=
  .n (.n (.p [70,182,126] [185,128,82,38]) (.v [40,42,50,62,64]) (.v [9,17,23,27,29,37,47,49,59,61,67]) (.v [14,52,139]) (.v [192,87,138,83,54,58,50,48,44,42,28]) (.v [240,295,78,218,302,296,142,188,84,46,42,50,34,28]) (.v [185,60,64,40,66,46,50,32,28]) (.v [199,189,193,73,75,40,46,66,62,24])) (.o8 [128,186,132] [3,11,19,21,23,31,39,43,53,55,65,67] [9,17,23,27,43,47,49,55,59,61,69] [50,54,62,129,177,191,195,417,457] [54,62,57,50,48,46,45,42,39,33,28,27,25,19,13,5] [54,66,41,45,46,62,43,50,34,33,31,28,9,7,5,3] [350,83,188,129,56,62,52,48,46] [126,357,355,351,141,143,135,68]) (.o8 [186,294,188] [32,46,62,64,68] [28,295,357] [56,64,66,133,135,179,181,295,345,395] [58,135,84,129,42,53,50,41,44,39,36,31,28,23,21,19,11,3] [301,141,28,83,58,302,52,42,44] [350,248,75,46] [55,35,33,15,7]) (.o8 [244,398,250] [5,13,19,25,27,33,45,47,51,57,59,63] [14,129,133,139,187,211,303] [24,34,46,295,301,337,351,357,377,383,453,515] [302,185,64,84,83,56,54,42,44,36,28] [346,243,302,246,244,400,129,68,64,62,52,42,28] [43,25,15,7] [135,303,139,502,214,189,353,357,295,66,54,24]) (.o8 [400,502,420] [24,40,52,62,68] [42,46,64,83,123,439,473] [38,48,54,62,64,68,231,239] [294,240,298,355,188,62,46] [129,58,66,62,52,42,46,32,28] [59,62,54,47,51,34,42,33,15,7] [79,242,75,58,48,36,64,62,66,38,14]) (.o8 [42,44,46,48] [28,48,52,66,68] [42,54,191,195,399,449] [36,38,50,66,193,225,425,441,469] [49,43,37,45,5,3,7,9,33,39,31,41] [355,353,349,241,351,242,189,64,186,28] [193,241,24,74,64,68,296,402,54,52,46,42] [61,67,59,17,27,23,29,43,55,47]) (.o8 [16,34,50,56] [7,15,21,25,41,45,49,53,57,61,67,69] [38,42,46,83,473] [34,42,50,129,169,191,195,223,449] [62,52,50,45,39,36,35,33,31,28,27,25,23,21,19,17,13,11,9,7,5,3] [240,294,355,64,302] [141,79,83,68,46,34,54,50,42,24] [68,48,43,38,63,55,46,50,7]) (.o8 [36,50,54,56] [28,42,46,54,58,66] [16,50,56,66,141,181,461,503] [14,54,66,195,211,461] [42,53,51,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [294,459,439,351,355,64,298,302,28] [243,83,291,214,302,196,129,60,36,64,189,48,250,50,42,24] [55,46,33,7])
set_option maxRecDepth 4000 in
def db_3_7 : OTree Clause :=
  .n (.n (.p [72,212,94] [250,72,83,129,68,60,64,66,38,42,7]) (.v [40,50,62,64,66]) (.v [9,17,23,27,29,37,49,55,59,61,69]) (.v [36,46,48,64,79,123,349,439]) (.v [79,240,75,133,138,60,83,46,42]) (.v [188,84,63,45,42,50,34,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [139,73,129,60,64,40,66,46,50,32,28]) (.v [41,39,47,55,34,62,53,43,33,24,7])) (.o8 [128,230,174] [3,11,19,21,23,31,41,43,51,55,63,65] [9,23,27,29,37,43,47,49,55,59,69] [28,42,66,83,107,125,441] [54,63,48,46,45,42,39,33,28,27,25,19,13,5] [52,49,55,47,37,43,50,34,27,23,17,9] [66,50,52,48,39,42,46,16,33,27,25,19] [59,41,47,55,50,33,15,7]) (.o8 [186,336,228] [38,44,50,56,68] [36,135,347] [42,44,73,77,87,187,191,199,227,297,335,403,513] [302,355,243,349,64,60,75,138,83,42,44] [75,288,123,489,331,224,187,129,133,85,77,36,64,66,62,54,44,32] [142,95,353,248,66,68,62,83,38,46,34,16] [78,110,143,135,75,85,509,331,295,68,357,36,133,52,46,24]) (.o8 [248,454,284] [5,13,19,25,27,39,45,47,51,57,63,69] [42,64,83,85,123,439,493] [36,46,75,245,279] [76,143] [302,243,129,58,48,62,52,42,28] [83,79,267,134,68,50,44,42,34,16] [75,131,242,36,64,66,62,46,54,34,24]) (.o8 [32,36,38,42] [24,48,60,62,66] [40,52,129,167,191] [28,48,299] [56,356,346,298,198,138,197,186,189,87,75,62,55,46,42,52,51,41,39,31,28,23,21,19,11,3] [251,244,253,185,129,188,56,133,52,32,28] [62,54,47,51,34,42,31,33,15,7] [188,75,60,242,62,42,38,133]) (.o8 [1,3,5,7,9,31,33,35,37,39,43,45,49] [34,44,52,66,68] [32,54,62,129,177,191,195,221,417,457] [38,50,68,241,249,301,305,333,339,445,463] [49,47,45,43,5,3,7,9,31,35,37,39] [51,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [34,67,62,69,55,52,46,42,27,24] [63,67,51,21,23,19,39,41,31,55]) (.o8 [16,52,54,56] [7,15,21,29,35,45,49,53,57,63,67,69] [58,64,129,141,179,195,197,235,459] [34,42,66,133,135,169,181,295,335,383] [85,135,142,73,66,58,64,62,50,38,36] [82,189,58,42,50,32] [130,250,50] [64,42,38,63,46,50,7]) (.o8 [36,52,58,60] [28,42,46,64,66,68] [60,68,131,135,183,243,291] [16,34,42,68,301,319,335,449,463,513] [82,85,62,58,46,42,52,34,28] [188,64,48,36,62,66,50,32,28] [189,58,66,250,50,42,252] [188,68,64,66,48,38,36,50,14])
def db3 : OTree Clause := .n db_3_0 db_3_1 db_3_2 db_3_3 db_3_4 db_3_5 db_3_6 db_3_7

set_option maxRecDepth 4000 in
def db_4_0 : OTree Clause :=
  .n (.n (.p [10,3,5,13] [43,49,46,7]) (.v [1,11,13,15,17,31,33,35,37,51,53,59,61]) (.v [36,42,46,54,64,68]) (.v [24,48,68,295,297,299,347,349,377,411,423,443]) (.v [44,56,297,301,403,451]) (.v [51,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [187,64,48,36,62,66,50,32,28]) (.v [194,184,131,83,189,68,60,50,42,24])) (.n (.p [74,250,82] [188,66,62,64,68,36,42,7]) (.v [42,50,54,64,66]) (.v [9,17,23,27,29,43,47,49,55,61,67]) (.v [52,54,62,64,189,353,393,397]) (.v [87,168,299,60,83,42,28]) (.v [79,241,296,402,68,64,52,82,188,85,46,42,50,28]) (.v [188,185,52,64,48,66,46,50,32,28]) (.v [196,356,68,190,346,66,24])) (.o8 [130,284,174] [3,11,19,21,23,31,43,51,53,55,63,67] [9,23,27,29,37,43,49,55,59,61,69] [28,52,66,139,163,181,461] [62,52,50,82,48,46,45,42,39,33,28,27,25,19,13,5] [188,194,196,184,58] [129,56,62,195,188,79,50,46] [294,185,62,64,189,353,304]) (.o8 [188,380,220] [38,46,50,64,68] [54,129,135,189] [54,66,135,143,181,351,357,461,519] [75,62,85,83,50,44] [251,87,141,36,64,66,62,54,44,32,28] [55,39,53,46,41,43,34,16,33,31,23,21,7] [58,52,41,54,35,39,43,33,45,7]) (.o8 [252,518,288] [5,13,19,25,27,39,45,51,57,59,65,69] [42,64,75,79,123,243,283] [44,46,64,85,123,401,419,439] [135,129,302,73,84,82,64,62,56,54,42,44,36,28] [42,47,51,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [83,184,300,58,66,62,44,42,296,16] [43,52,39,46,51,55,33,7]) (.o8 [32,38,40,42] [28,34,44,62,66] [50,54,58,129,235] [62,64,68,251,483] [42,51,39,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [352,79,129,56,64,66,52,42,46,32,28] [53,62,54,31,47,51,42,33,15,7] [140,48,46,54,38,14]) (.o8 [1,3,5,7,9,31,33,35,39,43,45,47,49] [40,44,48,56,66] [36,54,129,191,195,225] [60,243,249,253,291,351,355,357,501] [61,59,57,13,11,17,31,33,15,35,37,53] [79,68,48,54,188,129,62,42,50,32,28] [87,177,168,85,112,141,349,79,66,34,62,54,357,58,42,24] [49,43,41,39,7,33,45,35,31]) (.o8 [30,50,54,58] [7,21,25,29,35,41,45,53,57,61,63,67] [14,52,195,211] [36,52,64,135,143,179,351,357,393,459,509,523] [182,475,511,138,87,48,68,38] [84,129,60,62,66,46,42,50,32,28] [62,46,35,54,53,50,42,15,7] [38,46,33,7])
set_option maxRecDepth 4000 in
def db_4_1 : OTree Clause :=
  .n (.n (.p [46,5,7,13,15,19,21,27,29,33,35,39,41,49] [129,195,241,84,188,60,62,42,46,14]) (.v [1,11,13,15,17,31,33,37,53,55,57,59,61]) (.v [42,46,48,58,60,64]) (.v [48,60,135,175,347]) (.v [32,60,64,135,141,179,351,355,381,459,501]) (.v [54,63,44,42,50,34,33,28,27,25,19,13,5]) (.v [72,189,68,346,66,50,32,28]) (.v [131,83,129,68,48,64,60,30,50,42,24])) (.n (.p [76,294,78] [43,55,51,7]) (.v [3,11,19,21,23,31,39,41,43,51,53,67]) (.v [9,17,23,27,29,43,49,55,61,65,67]) (.v [28,32,50,133,141,163,301,305,329,339,639,643]) (.v [57,63,53,46,44,41,39,37,35,33,31,28,23,21,19,17,15,13,11,9,7,5,3]) (.v [162,169,347,197,128,135,402,142,64,85,46,42,28]) (.v [10]) (.v [128,40,50])) (.o8 [134,348,136] [3,11,19,21,23,39,41,43,53,55,63,65] [8,16] [28,66,199,219] [62,57,53,46,50,44,40,37,35,33,31,28,17,15,13,11] [131,66,64,54,44,46,296,402,50,28] [55,49,40,44,43,52,47,16,23,27] [59,48,41,55,46,33,15,7]) (.o8 [190,422,238] [38,50,62,64,68] [38,83,85] [14,131,133,141,241,265,305] [303,135,188,60,140,62,143] [191,195,441,421,125,186,297,399,77,129,36,66,54,44] [350,86,240,143,141,62,66,64,54,46,16] [82,243,250,54,46]) (.o8 [294,384,332] [5,13,19,27,33,39,45,47,51,57,65,69] [40,46,64,66,75,123,125,281,293] [28,36,52,64,133,163,179,301,331,345,459] [54,42,52,51,36,33,31,27,25,23,21,17,15,13,11,9,7,5,3] [87,403,244,299,131,56] [350,319,188,139,133,300,143,140,62,16] [78,243,68,64,42,186,72,302,52,87]) (.o8 [32,40,46,48] [28,34,52,56,62] [46,68,77,79,127,295,337] [28,62,64,243,273,355,397] [158,102] [53,43,46,51,35,32,31,28,23,21,19,17,15,13,11,9,7,5,3] [134,48,52,42] [79,188,295,68,36,66,62,46,54,38,14]) (.o8 [1,3,5,7,9,31,35,37,39,41,43,45,49] [40,44,56,62,66] [42,64,193,197,439,493] [36,52,64,68,129,179,183,195,225,239,459,463] [61,59,57,13,11,31,33,15,35,37,53,55] [56,45,41,66,39,62,47,50,35,32,31,28,9,7,5,3] [68,54,51,42,33,15,7] [69,59,45,63,27,19,39,25,47,51]) (.o8 [32,36,50,58] [16,42,46,48,64,68] [34,42,68,129,133,143,169,183,187,199,223,239,335,513] [24,56] [84,86,48,68,54,50,38,36,28] [219,329,243,294,197,241,135,199,193,133,64,52,42,50,32,28] [54,53,42,33,15,7] [83,64,66,62,36,48,46,50,14])
set_option maxRecDepth 4000 in
def db_4_2 : OTree Clause :=
  .n (.n (.p [42,3,5,7,9,11,13,15,17,51,53,55] [197,247,184,349,294,189,62,64,46]) (.v [1,11,13,17,31,33,35,37,51,53,55,57,59]) (.v [42,54,58,64,66,68]) (.v [42,135,139,169,347,351,353,399,449]) (.v [42,48,64,66,68]) (.v [188,84,62,46,42,50,28]) (.v [197,38,50,32]) (.v [129,58,48,189,66,50,42,24])) (.n (.p [78,350,80] [188,58,62,42,48,7]) (.v [3,11,19,21,23,31,39,41,43,53,55,65]) (.v [9,17,23,27,37,43,47,49,55,59,61]) (.v [28,60,143,163]) (.v [83,53,46,44,41,39,37,35,33,31,28,23,21,19,17,15,13,11,9,7,5,3]) (.v [356,252,86,75,46]) (.v [30,27,21,23,25]) (.v [247,85,401,245])) (.o8 [134,396,176] [24,46,50,62,68] [16,28] [28,32,42,46,75,107,247,273,283,639] [62,46,50,44,40,37,35,33,31,28,17,15,13,11] [67,62,54,42,44,47,51,32,31,28,27,23,21,19,17,15,13,11,9,7,5,3] [52,35,25,15,7] [187,189,64,66,52,58,48,46,24]) (.o8 [194,462,238] [44,46,50,64,68] [40,187,193,299,303] [38,48,64,73,87,123,193,199,231,439,511,523] [83,42,3,53,50,41,44,39,36,35,33,31,28,27,25,23,21,19,17,15,13,11,7,5] [44,47,51,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [87,385,344,242,349,79,189,193,64,62,48,38,34] [82,243,68,64,48,54,46,24]) (.o8 [298,438,344] [5,13,19,27,33,39,45,51,57,63,65,69] [32,52,73,75,77,111,185,187,221,241,287,329] [36,44,64,243,247,279,349,355,389,439,489] [62,84,58,42,52,44,28] [56,302,28,32,46,62,54,42] [73,319,240,238,185,248,513,87,68,64,54,44,42,34,16] [198,449,195,186,79,371,295,93,36,42,14]) (.o8 [34,38,40,44] [28,40,44,60,62] [42,46,50,75,109,245,283] [44,56,297,299,403,431] [76,300] [243,186,79,189,346,218,302,64,62,46,32,28] [242,188,102,83,87,79,249,48,245,62,190,42,24] [83,242,75,189,46,54,38]) (.o8 [1,3,5,7,9,33,35,39,41,43,45,47,49] [44,48,52,60,62] [24,46,68,75,103,127,247,443] [34,60,135,347,383] [51,39,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [188,129,45,66,39,62,47,42,50,35,32,31,28,27,25,19,13,9,7,5,3] [479,139,122,64,52,58,24] [61,67,47,17,27,23,37,29,43,59]) (.o8 [32,50,54,56] [16,42,48,58,64,66] [34,42,46,66,77,125,299,335,337,441] [24,34,54,58,62,66,159,177,181,627] [87,58,48,66,62,50,38,36,28] [79,334,163,351,197,125,82,246,139,68,66,108,46,52,42,50,244,28] [131,36,64,68,66,188,129,34,50,42,24] [188,198,74,247,240,131,56,48,64,66,42,46,50,77])
set_option maxRecDepth 4000 in
def db_4_3 : OTree Clause :=
  .n (.n (.p [46,44,42,3,5,7,9,11,13,15,17,51,53,59] [51,49,46,7]) (.v [30,40,52,64,66]) (.v [9,17,23,27,29,37,43,47,55,61,69]) (.v [32,62,64,75,77,85,121,123,241,305,329,345]) (.v [51,48,3,44,43,41,39,31,28,23,21,19,11]) (.v [79,82,188,85,62,46,50,28]) (.v [53,47,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [62,37,49,46,55,50,27,24])) (.n (.p [78,394,114] [72,188,64,38,68,48,7]) (.v [3,11,19,21,23,31,39,41,51,53,55,63]) (.v [9,17,23,27,37,43,47,59,61,65,67]) (.v [38,62,83,87,121,437,511]) (.v [246,85,86,188,135,58,62,46,28]) (.v [52,348,246,139,59,63,39,45,50,34,33,27,25,19,13,5]) (.v [72,83,62,50,44]) (.v [189,60,190,398,64,48,66,46,50,24])) (.o8 [138,482,182] [32,38,46,50,62] [73,83,193] [28,44,79,85,107,349,355,389] [135,58,54,131,129,50] [73,301,83,52,54,42,28] [43,35,25,15,7] [189,64,66,52,58,398,48,46,24]) (.o8 [198,520,234] [46,50,56,62,64] [46,48,62,64,66,121,123,125] [36,42,189,195,225,351,353,449,469] [240,79,388,279,355,243,163,187,439,123,48,64,247,195,301,184,133,75,302,54,129,44,36,28] [67,62,41,53,54,42,45,47,39,51,35,32,31,28,25,23,21,19,15,11,9,7,5,3] [350,142,68,64,66,50,48,38,34,16] [82,185,189,62,242,48,54,24]) (.o8 [302,478,342] [14,48,62,66,68] [38,48,64,75,77,123,241,285,333,345] [28,62,64,187,219,303,345] [188,305,349,299,87,141,62,54,46,52,44,36,28] [79,184,189,243,42,46] [75,185,62,68,64,54,44,42,34,16] [55,39,51,33,7]) (.o8 [34,40,42,48] [28,40,62,66,68] [50,56,129,133,187,233,339] [32,50,68,243,249,351,355,381,391,463] [132,298] [107,349,75,139,87,179,142,140,305,355,85,77,353,241,129,135,273,243,189,36,66,64,46,28] [87,349,85,78,242,52,68,24] [131,489,279,355,141,184,192,75,243,62,68,64,48,36,54,38,14]) (.o8 [14,32,50,60] [7,15,21,25,29,35,41,53,57,61,67,69] [52,54,64,129,179,191,195,419,459] [28,36,42,46,85,107,489,493] [133,143,302,56,50] [129,45,66,39,62,47,53,42,50,35,32,31,28,27,25,19,17,15,13,11,9,7,5,3] [141,83,66,64,34,52,58,46,42,24] [49,65,37,17,27,23,29,59,55,47]) (.o8 [32,52,54,60] [28,36,42,46,66,68] [52,58,135,143,347,351,357,393,403,521] [24,197,199,215] [44,43,52,50,38,36,28,27,23,17,9] [185,400,299,78,138,135,68,302,108,52,50,32,28] [40,66,63,34,47,39,50,42,33,27,24,19] [187,193,184,83,75,189,66,36,62,42,46,298])
set_option maxRecDepth 4000 in
def db_4_4 : OTree Clause :=
  .n (.n (.p [42,3,5,7,9,11,13,15,17,21,23,25,27,31,33,51,57,59] [46,7]) (.v [38,42,50,52,62]) (.v [9,17,23,27,29,37,43,49,59,61,67]) (.v [50,64,66,129,133,179,181,187,339,345]) (.v [240,75,302,523,87,138,439,123,83,56,64,298,48,44,42]) (.v [59,73,188,62,46,41,42,50,34,33,31,28,27,23,21,19,17,15,13,11,9,3]) (.v [62,54,49,46,43,50,32,27,23,17,9]) (.v [242,351,197,355,246,85,188,60,135,46,24])) (.n (.p [82,480,118] [7]) (.v [3,11,19,21,23,31,39,41,51,55,65,67]) (.v [9,17,23,27,37,43,49,59,61,67,69]) (.v [36,50,54,131,245,279,289]) (.v [79,68,188,143,299,73,141,135,50,83,46,44,42]) (.v [54,38,67,59,47,62,43,50,34,27,23,17,9]) (.v [41,52,43,46,35,25,15,7]) (.v [189,60,64,40,66,46,50,24])) (.o8 [142,522,178] [32,38,58,64,68] [185,197,251] [50,64,243,249,351,355,391,459] [188,196,184,192,46] [295,493,191,227,299,85,129,82,66,54,42,44,32,28] [66,55,48,39,42,53,47,35,16,33,27,25,15,19] [48,52,40,55,46,39,51,43,24,19]) (.o8 [240,302,250] [5,13,19,25,27,33,39,45,57,59,63,65] [46,64,66,77,79,123,125,295,337,345] [36,42,73,191,225] [302,62,54,83,43,53,50,41,44,39,36,35,33,31,28,25,23,21,19,15,11,9,7,5,3] [302,252,251,135,141,129,68,36,64,52,42,32,28] [142,134,349,48] [134,353,357,48,46,24]) (.o8 [346,416,396] [24,34,48,66,68] [42,48,52,73,111,191,231] [16,68,141,143,183,463] [64,62,28,54,46,52,44,36] [302,242,129,60,62,52,42,28] [87,52,64,62,46,42,34,16] [126,181,68,66,179,64,129,72,52]) (.o8 [36,38,42,44] [28,44,48,60,66] [42,54,191,193,399,429] [34,38,62,129,133,165,177,187,223,333] [43,49,39,41,5,3,7,9,33,31,35,37] [139,134,54,52,28] [138,295,129,193,133,135,122,64,68,296,402,54,52,24] [63,67,55,21,23,19,31,41,43,51]) (.o8 [14,36,50,54] [7,15,21,25,35,41,45,49,53,57,67,69] [28,135,143,163,351,357] [46,66,73,79,125,189,191,193,229,347,349,421,441] [53,50,45,39,36,35,33,31,28,27,25,23,21,19,15,13,11,9,7,5,3] [188,184,193,246,82,68,40,28] [185,75,168,73,123,129,64,50,42] [69,59,49,17,27,23,29,43,55,37]) (.o8 [34,36,54,58] [28,36,46,48,64,66] [32,46,79,347,381] [42,295,299,303,335,349,353,357,513] [44,51,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [62,53,67,47,43,50,35,32,31,28,27,25,23,21,19,17,15,11,9,7,3] [49,67,62,41,35,47,55,53,50,15,7] [168,437,495,121,140,48,62,42,142])
set_option maxRecDepth 4000 in
def db_4_5 : OTree Clause :=
  .n (.n (.p [70,140,84] [181,165,192,403,421,72,357,581,211,333,294,187,129,188,60,66,38,14]) (.v [38,42,54,64,66]) (.v [9,17,23,27,29,37,47,49,55,59,67]) (.v [28,64,197,199,219,523]) (.v [67,63,48,44,42,41,39,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [62,46,3,41,42,50,34,33,31,28,27,23,21,19,17,15,13,11,9]) (.v [129,184,189,54,46,50,32]) (.v [67,48,55,35,62,50,33,15,7])) (.o8 [86,520,116] [3,11,19,21,23,31,39,43,51,53,55,67] [9,17,23,27,37,47,49,59,61,67,69] [60,135,143,351,357] [76,84,56] [84,48,54,46,62,50,28] [75,62,266,188,133,135,85,242,86,44,46,16] [47,35,50,33,15,7]) (.o8 [184,264,210] [32,46,50,56,64] [191,193,195,197,399,401] [64,243,251,353,355] [53,48,46,43,45,41,50,38,37,35,33,31,28,25,23,21,19,17,15,13,11,7,3] [53,66,63,54,42,44,51,32,31,28,23,21,19,17,15,13,11,9,7,5,3] [55,53,47,39,49,44,40,43,16,31,23,27,21,19] [83,331,349,85,469,353,131,185,36,64,66,58,52,40,46,252]) (.o8 [242,352,250] [5,13,19,25,27,33,39,47,51,59,63,69] [32,42,46,62,75,121,247,283,437] [50,58,135,139,351,353,391,479] [302,52,50,44] [302,134,248,244,400,129,68,36,64,52,28] [185,350,461,64,298,68,66,301,54,38,296,402,16] [35,33,15,7]) (.o8 [354,496,392] [24,40,48,52,68] [38,50,131,165,245] [38,48,64,83,87,123,439,475,511,523] [53,51,39,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [188,186,58,133,62,52,46,28] [59,62,55,51,42,34,16,33,27,25,15,19] [64,46,42,52,55,38,7]) (.o8 [36,42,46,48] [28,44,52,66,68] [40,44,62,77,121] [28,34,50,58,131,163,249,273,277,643] [49,43,41,45,5,3,7,9,33,31,35,37] [248,185,241,281,460,73,77,40,186,66,46] [87,288,129,141,349,459,179,79,242,75,64,34,54,52,42,304] [61,59,47,17,27,23,37,29,43,55]) (.o8 [14,36,54,58] [7,15,21,25,35,41,45,53,57,61,63,69] [46,48,85,87,495,515] [28,36,48,349,351,455] [131,198,304,334,189,297,357,355,351,111,141,68,46,42,62,52,50,36] [143,44,302,50,32] [87,188,68,48,64,34,54,50,42,24] [63,43,55,21,23,19,41,31,39,53]) (.o8 [34,50,56,60] [28,42,46,48,54,64] [16,133,135,143,295,319,357] [24,36,66,295,299,331,349,357,377,441,509,623] [87,129,82,56,46,54,64,42,62,34,28] [54,59,53,67,47,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [58,67,62,41,47,39,55,53,50,27,24,19] [283,245,78,75,189,64,129,42,46,50])
set_option maxRecDepth 4000 in
def db_4_6 : OTree Clause :=
  .n (.n (.p [72,184,74] [188,68,60,64,66,38,42,7]) (.v [40,42,50,62,66]) (.v [9,17,23,27,29,37,47,55,59,61,65]) (.v [14,249,253,265]) (.v [87,138,83,54,58,50,48,44,42,28]) (.v [415,241,78,347,77,56,351,242,355,135,141,46,42,34,28]) (.v [72,129,188,184,46,50]) (.v [128,73,40,50])) (.o8 [128,188,134] [3,11,19,21,23,31,39,43,53,63,65,67] [9,17,23,27,43,47,49,55,59,67,69] [50,54,64,195,459] [55,57,53,48,46,42,37,35,33,31,28,17,15,13,11] [78,296,36,34,28] [83,188,129,56,62,52,48,42,46,16] [187,293,199,239,185,138,248,143,66,68]) (.o8 [186,296,190] [32,50,56,62,64] [30,73,191] [52,56,64,66,133,179,181,345] [517,109,62,199,195,513,87,73,83,42,50] [141,83,58,302,52,42,44,32,28] [142,66,38,64,68,52,46,34,16] [82,75,48,242,52,54,24]) (.o8 [244,402,252] [5,13,19,25,27,33,45,47,51,57,59,65] [14,66,129,135,139,181,189,211,353,371] [24,46,66,295,301,337,351,357,377,453,461,515] [120,163,499,62,141,56,54,28] [347,36] [142,243,83,267,184,50,44,42,16] [82,502,292,214,189,242,357,36,66,250,46,54,245,296,24]) (.o8 [402,522,418] [24,40,52,66,68] [42,50,60,129,135,169,189,195,237,351,391,449] [34,38,44,83,399,467,471] [82,73,188,87,84,62,42,52,51,45,39,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [58,66,28,62,52,42,46,32] [350,87,135,48,58,401,34,252] [242,75,58,48,36,64,62,66,38,14]) (.o8 [1,3,5,7,9,31,33,35,37,39,41,43,45] [28,48,56,62,66] [48,68,75,79,127,243,285] [36,38,64,66,193,225,439,441,469] [49,47,41,45,5,3,7,9,33,39,31,37] [167,40,129,133,52] [34,54,52,59,46,39,51,42,33,27,24,19] [69,61,59,17,27,23,29,43,47,55]) (.o8 [16,34,50,58] [7,15,21,29,35,41,45,49,53,57,63,67] [38,42,46,66,68,125,127] [50,64,135,141,179,351,355,391,459] [42,64,68,63,61,57,45,36,35,33,31,28,27,25,23,21,15,13,11,7,5,3] [56,45,41,66,63,47,39,53,42,50,35,32,31,28,23,21,19,11,9,7,5,3] [79,83,68,46,34,54,50,42,24] [83,78,188,38,46,50]) (.o8 [36,50,54,58] [28,42,46,54,58,68] [16,42,50,64,66,213] [46,62,75,87,121,245,247,253,403,417,437,515] [53,51,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [344,396,249,381,351,139,355,522,64,48,36,62,302,50,32,28] [179,169,283,501,297,133,141,245,291,241,129,60,64,189,131,50,42,304] [63,46,33,7])
set_option maxRecDepth 4000 in
def db_4_7 : OTree Clause :=
  .n (.n (.p [72,214,102] [72,83,129,68,60,64,66,38,42,7]) (.v [40,52,54,62,64]) (.v [9,17,23,27,29,37,49,55,59,65,67]) (.v [28,52,64,141,143,163,179,459,497,523]) (.v [240,192,84,298,138,60,54,83,46,42]) (.v [131,347,107,402,300,299,52,189,141,42,50,28]) (.v [73,129,60,64,40,66,46,50,32,28]) (.v [67,39,47,55,31,62,50,43,27,24,19])) (.o8 [128,238,182] [3,11,19,21,23,31,41,43,51,55,63,67] [9,23,27,29,37,43,47,49,55,61,67] [32,42,64,129,169,179,191,221,419] [63,53,48,45,42,41,39,33,31,28,27,25,23,21,19,13,11,5,3] [44,47,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [72,50,129,52] [41,47,55,50,33,15,7]) (.o8 [186,342,234] [38,46,50,56,62] [38,73,75,185] [28,42,44,64,87,107,123,439,513,523] [303,62,196,199,195,301] [74,86,82,62] [38,46,43,25,15,7] [75,85,68,64,242,36,52,40,54,46,24]) (.o8 [248,460,292] [5,13,19,25,27,39,45,47,51,57,65,69] [42,46,64,85,123,439,493] [16,34,46,50,131,173,245,267,277] [188,302,73,85,83,185,62,56,54,42,44,36,28] [130,184,250,129,32] [82,184,188,134,68,50,44] [74,83,292,353,242,357,66,401,245,252]) (.o8 [32,36,38,46] [24,48,62,66,68] [52,54,64,68,129,179,183,239] [28,40,48,66] [57,42,52,51,45,36,35,33,31,28,27,25,23,21,17,15,13,11,9,7,5,3] [129,188,56,64,66,52,42,46,32,28] [75,241,298,44,304] [79,349,189,242,62,42,38]) (.o8 [1,3,5,7,9,31,33,35,37,39,43,47,49] [34,44,56,62,66] [32,56,133,297,329] [38,68,301,303,305,333,445,463,483,511] [49,47,45,43,5,3,7,9,31,35,37,41] [64,41,67,62,53,50,35,32,28,25,21,15,7] [59,51,42,33,15,7] [63,67,41,21,23,19,31,53,51,55]) (.o8 [16,52,54,58] [7,15,21,29,41,45,49,53,57,61,63,67] [24,50,60,64,129,159,179,195,215,237,459] [34,52,58,66,133,143,181,343,521] [142,73,66,58,48,64,62,50,38,36,28] [189,58,40,66,42,50,32,28] [68,48,62,54,50,42,24] [188,60,66,68,42,38,46,50,14]) (.o8 [50,52,54,56] [28,42,48,54,58,64] [30,50,131,245,275] [36,42,44,79,87,349,357,389,509,513] [139,83,52,34] [142,522,181,225,469,129,353,139,189,64,48,36,66,28] [48,188,58,62,50,42,24] [138,189,64,66,48,38,36,50,14])
def db4 : OTree Clause := .n db_4_0 db_4_1 db_4_2 db_4_3 db_4_4 db_4_5 db_4_6 db_4_7

set_option maxRecDepth 4000 in
def db_5_0 : OTree Clause :=
  .n (.n (.p [20,3,5,11,13,25] [188,251,198,186,68]) (.v [1,11,13,15,17,31,33,35,37,51,55,57,61]) (.v [36,42,46,58,64,68]) (.v [58,243,249,351,355]) (.v [34,38,46,66,85,125,441,487,503]) (.v [54,61,69,67,62,49,42,50,34,27,23,17,9]) (.v [61,55,62,59,53,66,47,43,50,32,31,28,27,23,21,19,17,11,9,3]) (.v [131,83,129,189,68,48,64,60,30,50,42,24])) (.n (.p [74,252,86] [197,138,184,135,62,68,36,42,7]) (.v [42,50,62,64,66]) (.v [9,17,23,27,29,43,47,55,59,61,65]) (.v [50,62,73,77,109,121,187,191,297,339,417]) (.v [79,349,75,143,135,60,50,62,83,46,42]) (.v [129,133,68,52,188,131,50]) (.v [185,52,64,48,66,46,50,32,28]) (.v [199,68,353,190,346,64,66,24])) (.o8 [130,292,180] [3,11,19,21,23,39,41,43,51,53,55,63] [9,23,27,29,37,47,49,55,59,65,69] [66,68,185,187,239,241,293] [58,63,55,48,46,42,41,39,31,28,23,21,19,11,3] [79,82,64,58,66,48,38,50,34,28] [128,196,50] [41,55,58,47,35,39,51,43,33,24,7]) (.o8 [188,382,222] [38,46,56,62,64] [56,131,133,241] [28,66,303] [302,138,243,349,250,253,68,86,83,42,28] [295,224,243,355,188,135,506,305,241,131,84,301,83,218,36,62,32,28] [305,253,62] [63,31,59,52,48,41,39,51,43,33,27,24,19]) (.o8 [264,582,282] [5,13,19,25,27,39,45,51,57,63,65,69] [34,143,403] [34,46,54,135,173,347,351,383,453] [129,302,73,84,82,64,62,56,54,42,44,36,28] [53,43,45,47,51,35,31,28,23,21,19,17,15,13,11,9,7,5,3] [184,300,58,66,62,44,42,296,16] [36,45,63,52,39,51,33,7]) (.o8 [32,38,42,44] [28,34,44,62,68] [54,66,133,135,181,295,341] [28,42,44,73,85,107,193,197,219,227,493] [128,72] [79,129,56,64,66,52,42,46,32,28] [62,54,31,47,51,42,33,15,7] [66,57,48,37,64,46,53,54,51,33,14]) (.o8 [1,3,5,7,9,31,33,35,41,43,45,47,49] [40,44,48,62,66] [36,54,129,191,225] [32,46,243,249,351,355,381,453] [61,59,57,13,11,17,31,33,15,35,53,55] [126,141,163,143,68,28] [79,75,66,34,62,54,58,46,42,24] [49,37,39,35,7,33,31,41,45]) (.o8 [30,50,54,60] [7,21,25,29,35,41,45,53,57,61,63,69] [14,75,77,85,93,241,245,265,297,305,401] [36,54,64,135,143,179,351,357,459,509,519,523] [142,84,87,48,68,54,62,50,38,36,28] [129,60,62,66,46,42,50,32,28] [64,46,35,54,53,50,42,15,7] [79,75,188,62,48,46,77])
set_option maxRecDepth 4000 in
def db_5_1 : OTree Clause :=
  .n (.n (.p [30,3,5,11,13,21,23,25,27,33] [84,188,60,62,42,46,7]) (.v [1,11,13,15,17,31,35,37,51,55,57,59,61]) (.v [42,46,48,58,64,66]) (.v [14,50,60,141,401,501]) (.v [14,60,68,241,253,265,291]) (.v [67,55,44,41,42,50,34,31,28,27,23,21,19,17,11,9,3]) (.v [36,49,59,53,47,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [242,135,248,143,60,252])) (.n (.p [76,300,80] [63,68,55,51,7]) (.v [3,11,19,21,23,31,39,41,43,51,55,63]) (.v [9,17,23,27,29,43,49,55,61,65,69]) (.v [28,32,50,135,141,163,351,355,381,391,639,643]) (.v [58,56,63,53,46,44,41,39,31,23,21,19,11,3]) (.v [244,414,241,402,68,28]) (.v [8]) (.v [189,48,58,64,40,66,50,24])) (.o8 [134,352,138] [3,11,19,21,23,39,41,43,53,55,63,67] [12,14] [28,52,66,301,461] [141,302,143,50,44] [44,46,63,43,50,34,31,28,27,23,21,19,17,11,9,3] [40,51,44,43,52,47,35,16,33,27,25,7] [53,58,41,55,46,39,51,43,24,19]) (.o8 [192,430,232] [44,46,50,56,58] [40,83,87] [36,60,133,297,331] [135,352,188,60,140,62,86,83,50,44] [135,190,129,36,54] [46,43,25,15,7] [186,349,299,188,62,48,304]) (.o8 [294,390,338] [5,13,19,27,33,39,45,47,57,59,63,65] [44,46,64,66,75,123,125,293] [44,46,62,64,75,121,123] [56,55,52,51,41,44,39,31,28,23,21,19,11,3] [85,251,188,129,56,302,62,54,42,46,32,28] [66,64,55,47,42,34,16,33,27,25,19] [36,62,42,46,52,39,51,33,7]) (.o8 [32,42,44,46] [28,34,52,56,68] [52,64,129,131,141,179,185,191,197,245,287,401,419,497] [44,62,75,83,85,121,251,471] [162,106] [48,54,52,28] [62,110,48,41,52,55,31,47,39,51,42,27,24,19] [188,295,14,68,36,66,62,46,54,38]) (.o8 [1,3,5,7,9,31,35,37,39,41,43,47,49] [40,44,56,66,68] [28,79,87,107,349,357] [14,50,62,129,139,177,211] [59,61,57,13,11,31,33,15,37,51,53,55] [192,79,83,142,68,188,129,66,62,42,50,32,28] [64,54,51,42,33,15,7] [69,59,45,47,27,19,57,51,25,39]) (.o8 [32,36,50,60] [16,42,46,48,66,68] [34,42,48,79,347,383] [24,64,66,503,523] [67,65,62,43,45,41,53,50,38,36,35,31,28,25,23,21,19,15,11,7,3] [79,188,68,64,48,52,42,50,32,28] [49,67,69,34,47,55,50,27,29,23,17] [211,109,344,129,353,371,75,139,64,62,36,48,46,50,14])
set_option maxRecDepth 4000 in
def db_5_2 : OTree Clause :=
  .n (.n (.p [42,40,3,5,7,9,11,13,15,17,51,55] [84,129,60,66,62,64,42,46,7]) (.v [1,11,13,17,31,33,35,37,51,53,55,57,61]) (.v [46,48,54,58,64,66]) (.v [28,48,135,163,175,347,351,415,455]) (.v [14,50,517]) (.v [56,67,59,55,62,37,49,46,50,34,27,23,17,9]) (.v [188,196,184,68,356,66,28]) (.v [58,48,24,189,66,50,42])) (.n (.p [78,352,82] [295,186,72,58,62,42,48,7]) (.v [3,11,19,21,23,31,39,41,43,53,55,67]) (.v [9,17,23,27,37,43,47,49,55,61,69]) (.v [66,189,199,353,357]) (.v [57,62,139,53,46,44,42,37,35,33,31,28,17,15,13,11,9,7,5,3]) (.v [56,77,66,75,139,188,85,46,42,50,34,28]) (.v [72,129,186,52,50]) (.v [187,83,129,131,189,60,190,398,64,48,66,46,50,24])) (.o8 [136,436,176] [24,46,50,64,68] [18,24] [28,32,42,46,107,415,639] [302,82,50,44] [62,54,3,42,44,47,51,32,31,28,27,23,21,19,17,15,13,11,9,7,5] [66,48,39,40,44,47,33,27,25,19] [84,295,58,48,304]) (.o8 [196,486,222] [44,46,56,58,62] [16,79,95,347,349] [14,36,48,93] [188,253,184,68,62,303,28] [49,64,67,41,53,54,42,45,47,39,35,32,31,28,25,21,15,9,7,5,3] [51,48,45,55,38,47,43,34,16,33,27,25,19] [442,179,192,129,68,64,52,54]) (.o8 [300,444,332] [5,13,19,27,33,39,45,57,59,63,65,69] [46,64,73,75,123,185,229] [24,44,247] [63,57,55,47,42,51,41,39,36,33,31,28,27,25,23,21,19,13,11,5,3] [53,42,46,51,35,32,31,28,25,23,21,19,17,15,13,11,9,7,5,3] [72,185,276,457,243,248,84,513,79,188,62,68,64,44,42,34] [189,400,79,371,295,93,74,36,66,62,64,42,14]) (.o8 [34,38,42,44] [28,40,48,52,62] [46,58,75,117,245] [36,42,50,79,83,85,109,353,355,391,469,489,493] [78,350] [245,32] [54,62,47,51,42,33,15,7] [242,187,189,351,294,66,62,46,54,38,142]) (.o8 [14,32,36,50] [44,48,52,62,66] [24,48,68,77,103,127,299,443] [16,34,60] [130,142,138,62] [82,68,189,129,66,62,42,50,32,28] [188,79,64,34,52,58,46,42,24] [69,61,37,17,27,23,59,29,43,47]) (.o8 [32,50,54,58] [16,46,48,54,64,66] [40,66,73,79,83,125,189,353,387] [24,46,295,299,337,349,357,377,515] [135,187,300,250,129,246,77,131,58,48,66,50,36,28] [415,347,185,111,391,187,128,139,68,66,46,52,42,50,32,28] [59,49,66,63,188,129,34,47,39,42,33,15,7] [63,55,46,33,7])
set_option maxRecDepth 4000 in
def db_5_3 : OTree Clause :=
  .n (.n (.p [46,40,3,5,7,9,11,13,15,17,51,55,57,59] [49,46,7]) (.v [30,42,50,62,64]) (.v [9,17,23,27,29,37,43,47,55,67,69]) (.v [32,50,62,64,75,85,109,121,123]) (.v [62,53,46,48,44,43,41,39,31,28,23,21,19,11,3]) (.v [244,243,187,414,298,402,60,64,353,78,75,85,62,46,50,28]) (.v [47,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [199,357,187,189,66])) (.n (.p [78,396,120] [83,188,38,68,66,54,7]) (.v [3,11,19,21,23,31,39,41,51,53,55,65]) (.v [9,17,23,27,37,43,47,59,61,65,69]) (.v [36,58,131,245,279]) (.v [138,54,58,62,83,52,46,44,42,28]) (.v [82,59,63,45,42,50,34,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [134,129,54,50,46]) (.v [141,131,188,46,50])) (.o8 [140,490,166] [32,38,46,62,64] [75,85,247] [28,32,42,44,85,107,493,639] [53,83,44,41,38,37,35,33,31,28,27,25,23,21,17,15,13,11,9,7,5,3] [301,83,52,54,42,28] [55,51,48,39,42,53,47,16,33,27,25,19] [84,52,58,48,46,24]) (.o8 [210,584,228] [46,50,62,64,68] [44,77,85,299,305] [42,46,62,66,189,229,397] [219,76,79,279,243,163,187,123,64,252,199,195,301,133,75,54,129,36,28] [69,65,54,45,47,39,51,32,27,25,19,13,5] [142,68,64,66,50,48,38,34,16] [134,353,58,48,46,24]) (.o8 [304,488,330] [14,56,62,66,68] [38,50,75,109,245] [28,42,60,62,64,187,219,237,335,345] [73,87,84,64,62,54,46,52,44,36,28] [294,87,78,189,302,52,42] [185,62,68,64,54,44,42,34,16] [43,39,51,33,7]) (.o8 [34,40,44,46] [28,44,48,52,56] [16,50,64,129,139,179,213] [68,243,253,355,357] [134,348] [129,36,66,64,62,52,46,32,28] [75,48,52,68,64,58,42,24] [75,188,62,68,64,48,36,54,38,14]) (.o8 [14,32,52,54] [7,15,21,25,29,35,41,53,61,63,67,69] [52,73,77,111,187,191,297] [52,56,62,133,177] [188,86,302,56,62,46,42,50,36,28] [186,143,194,128] [83,66,64,34,52,58,46,42,24] [49,69,59,17,27,23,29,37,47,55]) (.o8 [32,54,56,58] [28,36,42,54,64,66] [52,58,66,143,181,403,421,461,521] [30,42,347,349,351,379,449] [49,67,45,43,41,61,59,57,55,50,38,35,33,31,27,25,23,21,17,15,9,7,5,3] [73,189,68,302,108,52,42,50,32,28] [83,34,47,53,42,33,15,7] [83,75,66,68,36,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_5_4 : OTree Clause :=
  .n (.n (.p [42,38,3,5,7,9,11,13,15,17,21,23,25,27,31,33,57,59] [43,49,55,7]) (.v [38,42,50,52,64]) (.v [9,17,23,27,29,37,43,55,59,61,69]) (.v [50,58,64,131,179]) (.v [75,302,523,87,138,439,123,83,56,64,298,48,44,42]) (.v [73,188,62,46,41,42,50,34,33,31,28,27,23,21,19,17,15,13,11,9,3]) (.v [41,63,53,61,57,39,49,46,43,50,35,32,31,25,23,21,19,15,11,7,3]) (.v [53,42,33,15,7])) (.n (.p [82,482,126] [14]) (.v [3,11,19,21,23,31,39,41,51,63,65,67]) (.v [9,17,23,27,37,43,49,59,65,67,69]) (.v [28,68,241,253,273]) (.v [54,84,59,50,57,63,83,52,46,44,42,39,33,27,25,19,13,5]) (.v [69,55,38,67,59,47,43,34,27,23,17,9]) (.v [134,300,44,46]) (.v [131,188,60,40,46,50,304])) (.o8 [158,624,168] [32,38,62,64,68] [187,199,303] [28,64,349,351,353,355,439,459] [54,189,195,248,75,138,129,46] [129,82,56,64,66,54,42,44,32,28] [60,50,44,42,16] [62,67,58,52,40,55,46,39,51,43,27,24,19]) (.o8 [240,318,266] [5,13,19,25,27,33,39,45,57,59,63,69] [42,46,64,79,123] [14,42,83,85,87,93,493,513,583] [87,48,64,304,303,54,83,50,44,28] [251,135,141,129,68,36,64,62,52,42,32,28] [126,143,68,141,16] [189,242,62,48,54,46,24]) (.o8 [348,426,392] [24,34,52,60,62] [38,50,73,109,191] [16,189,195,213,351,353] [62,54,46,43,52,51,41,44,39,36,31,28,23,21,19,11,3] [79,135,198,304,189,242,129,60,62,52,42] [68,75,64,59,62,55,51,46,42,34,16,33,31,15] [36,66,64,46,43,52,55,38,14]) (.o8 [36,38,42,46] [28,44,48,62,66] [40,42,52,54,191] [16,62,64,66,129,139,177,179,181,213,595] [45,47,39,41,5,3,7,9,33,31,35,37] [67,63,52,43,46,39,51,32,31,28,23,21,19,11,3] [129,188,193,133,135,122,242,64,68,296,402,54,52,24] [63,43,51,21,23,19,39,31,41,53]) (.o8 [14,36,50,56] [7,15,21,25,35,41,45,49,53,61,63,67] [28,133,135,163,295,301,351] [28,64,439,459,523] [84,87,62,52,50] [59,129,40,67,63,47,39,53,42,50,35,32,28,27,25,23,21,19,17,15,13,9,7,5] [240,159,215,195,302,247,187,298,133,129,34,50,24] [61,59,65,17,27,23,29,43,37,49]) (.o8 [34,50,52,54] [28,36,46,48,66,68] [32,40,46,83,85,465,473,491] [66,133,135,139,143,181,295,303,353,357] [82,402,84,46,54,64,42,62,28] [59,49,63,53,67,47,43,50,32,31,27,23,21,19,17,11,9,3] [290,60,64,184,250,62,50,42] [191,169,355,196,291,173,249,121,402,82,78,75,73,187,243,294,60,64,351,48,129,62,42,46,516,50,77])
set_option maxRecDepth 4000 in
def db_5_5 : OTree Clause :=
  .n (.n (.p [70,142,86] [185,83,188,68,60,64,66,38,42,7]) (.v [38,50,52,62,66]) (.v [9,17,23,27,29,37,47,49,55,59,69]) (.v [28,34,52,68,301,463]) (.v [63,48,44,42,41,39,37,35,33,31,28,27,25,23,21,19,17,15,13,11,5,3]) (.v [54,59,63,46,45,42,50,34,33,28,27,25,19,13,5]) (.v [54,49,66,46,43,50,35,32,31,28,27,25,23,21,19,17,15,11,9,7,3]) (.v [47,41,69,61,55,35,50,33,15,7])) (.o8 [86,522,122] [3,11,19,21,23,31,39,43,51,53,63,65] [9,17,23,27,37,47,55,59,61,65,67] [32,50,75,83,109,247,251,425,465] [84,54,56,83,52,42,28] [188,131,83,46,62,50,28] [62,212,266,188,133,135,85,242,86,129,40,44,46,16] [41,64,35,50,33,15,7]) (.o8 [184,266,212] [32,46,50,58,62] [0] [50,62,68,75,77,87,109,121,127,241,253,339,517] [83,193,50,38] [54,42,44,47,51,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [40,43,34,16,33,27,25,19] [78,351,453,337,102,479,301,515,139,185,295,64,66,186,133,58,52,46,24]) (.o8 [242,356,252] [5,13,19,25,27,33,39,47,57,59,63,65] [42,46,64,75,123,283] [38,64,189,193,349,353,385,439] [84,68,42,52,50,44,28] [251,304,243,355,134,248,129,64,52] [192,350,64,68,66,44,54,38,34,16] [40,46,55,33,15,7]) (.o8 [356,506,380] [24,40,48,60,68] [38,73,85,193,197] [38,48,68,83,87,127,443,475,483,511] [129,139,188,133,84,62,46,42,52,51,33,31,28,27,25,23,21,17,15,13,11,9,7,5,3] [130,243,58,46] [58,55,51,46,41,42,34,16,31,23,21,19] [52,55,51,33,7]) (.o8 [38,40,44,46] [28,44,56,62,66] [16,64,139,141,179,459] [38,50,245,249,401,445] [47,43,35,45,5,3,7,9,33,39,31,41] [79,82,58,40,189,64,129,66,52,46,32,28] [79,75,64,68,34,54,52,46,42,24] [69,61,47,17,27,23,37,29,43,55]) (.o8 [14,36,56,58] [7,15,21,25,35,41,45,53,57,61,67,69] [28,52,135,139,163,351,353,393] [28,36,64,349,353,355,439,469,489] [84,68,46,42,62,52,50,36,28] [188,273,57,44,41,302,63,39,53,42,50,35,32,31,28,25,23,21,19,15,11,7,3] [129,355,143,133,82,188,68,48,64,34,54,50,42,252] [67,53,43,21,23,19,55,41,31,39]) (.o8 [34,50,58,60] [28,42,46,48,54,68] [66,79,83,87,125,349,353,357,441] [54,66,295,301,341,351,357,461,519] [86,188,79,85,56,46,62,28] [59,53,67,47,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [65,59,48,67,41,47,39,55,53,42,27,29,23,21,17,19] [191,84,75,60,64,48,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_5_6 : OTree Clause :=
  .n (.n (.p [72,186,76] [185,131,84,370,294,189,64,38,7]) (.v [40,42,50,64,66]) (.v [9,17,23,27,29,37,47,55,59,61,67]) (.v [14,48,347,349,351,353,371,399,455,475]) (.v [84,300,83,58,62,298,48,44,42]) (.v [168,64,66,56,351,185,188,84,42,50,28]) (.v [139,199,129,188,184,60,40,46,50,32]) (.v [55,35,62,50,33,15,7])) (.o8 [128,192,136] [3,11,19,21,23,31,41,43,51,53,55,63] [9,17,23,27,43,47,49,55,61,67,69] [36,243,247,249,279,349,351,355,489] [57,50,53,48,46,45,42,39,37,35,33,31,28,27,25,19,17,15,13,11,5] [403,34] [188,129,16,56,62,52,48,42,46] [41,35,50,33,15,7]) (.o8 [186,298,192] [32,50,58,62,64] [30,129,191] [32,52,56,139,399,465,477] [357,302,355,349,83,42,28] [42,44,47,51,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [87,143,248,84,138,459,141,66,64,68,52,46,34,16] [75,85,48,242,52,40,54,24]) (.o8 [244,414,272] [5,13,19,25,27,33,45,47,51,57,59,69] [60,62,64,66,131,177,179,181,291,293] [52,66,295,301,351,357,393,461] [135,188,198,73,62,84,83,56,54,42,44,36,28] [129,68,36,64,62,52,42,32,28] [301,143,34] [189,242,36,64,66,62,46,54,34,24]) (.o8 [30,36,40,46] [24,40,60,66,68] [42,54,73,113,191] [34,38,44,129,133,165,171,187,223,227,333] [73,188,87,84,62,42,52,51,45,39,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [62,55,52,42,46,39,51,35,32,31,28,27,25,23,21,19,17,15,13,11,5,3] [242,79,298,87,75,48,24] [75,58,48,36,64,62,66,38,14]) (.o8 [1,3,5,7,9,31,33,35,37,39,41,43,47] [28,48,60,62,66] [32,42,50,62,68,75,109,121,127,283] [38,50,64,66,193,425,439,441] [49,47,45,43,5,3,7,9,33,31,41,37] [141,79,58,40,189,64,129,66,52,46,32,28] [64,68,35,54,52,51,42,33,15,7] [63,53,41,21,23,19,31,55,51,39]) (.o8 [16,34,52,54] [7,15,21,29,35,41,45,49,53,57,67,69] [42,129,135,169,189,191,347] [34,36,42,50,169,449] [39,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [59,41,47,53,42,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [84,141,83,68,46,34,54,50,42,24] [75,188,135,64,38,46,50]) (.o8 [36,50,54,60] [28,42,46,54,60,64] [42,44,50,64,66,227,471] [28,42,46,62,83,107,121,437,473] [56,67,52,45,39,51,34,33,31,28,27,25,23,21,19,13,11,5,3] [139,188,64,48,36,62,66,50,32,28] [84,353,242,83,291,241,302,129,346,60,64,189,48,131,50,42,24] [75,62,188,48,54,46,50,14])
set_option maxRecDepth 4000 in
def db_5_7 : OTree Clause :=
  .n (.n (.p [72,218,106] [83,129,68,60,64,66,38,42,7]) (.v [42,50,52,54,62]) (.v [9,17,23,27,29,37,49,55,59,65,69]) (.v [50,52,141,143,497,517]) (.v [79,73,184,75,46,42]) (.v [132,347,107,402,300,299,52,189,138,42,28]) (.v [129,60,64,40,66,46,50,32,28]) (.v [39,47,55,62,50,33,15,7])) (.o8 [130,240,132] [3,11,19,21,23,31,41,43,53,55,63,65] [9,23,27,29,37,43,47,49,55,61,69] [32,52,56,129,191,221,233] [50,53,83,48,45,42,41,39,37,35,33,31,28,27,25,23,21,19,17,15,13,11,5,3] [165,82,38,50] [350,64,73,50,129,42,46,16] [47,55,50,33,15,7]) (.o8 [188,346,190] [38,46,50,56,64] [40,73,77,187] [32,54,56,139,141,465,477,499] [188,302,64,196,184,60,192,75,138,83,42,44] [129,331,356,295,191,75,133,85,77,139,36,64,66,62,54,44,32] [82,298,87,139,140,94,48,64,62,66,50,46,16] [74,250,40,252]) (.o8 [250,466,276] [5,13,19,25,27,39,45,47,51,59,63,69] [32,46,131,135,173,243,381] [46,50,62,66,131,141,173,177,181,293,503] [189,73,129,54,42] [243,129,58,48,64,62,52,42,32,28] [212,68,16,50,44,42,34] [242,36,64,66,62,46,54,34,24]) (.o8 [32,36,38,48] [28,34,44,48,62] [16,46,141,173,401,453] [34,42,44,68,77,127,299,335,443] [129,189,84,87,62,56,46,42,52,51,41,39,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [243,244,248,400,187,163,351,84,135,82,73,188,56,302,64,52,42,46,28] [44,24] [192,246,62,298]) (.o8 [1,3,5,7,9,31,33,35,37,41,43,45,47] [34,44,62,66,68] [28,56,135,141,163,351,355,395] [32,38,73,191,221] [49,47,45,43,5,3,7,9,39,31,41,35] [82,302,79,135,48,54,188,129] [68,53,51,42,33,15,7] [65,53,51,21,23,19,39,41,31,55]) (.o8 [30,34,52,58] [7,15,21,29,41,45,49,53,57,63,67,69] [50,54,64,129,179] [34,42,52,66,133,169,181,335] [278,250,184,66,64,50,38,36] [188,68,28,58,40,302,42,50,32] [62,47,54,53,42,33,15,7] [237,449,195,391,187,83,189,351,60,66,135,42,50,142]) (.o8 [50,52,54,58] [28,42,48,54,64,68] [24,48,68,77,87,103,127] [42,44,83,87,399,403,471,513] [188,198,242,62,28] [187,241,355,193,140,139,184,189,64,48,36,62,66,28] [62,47,53,42,33,15,7] [79,349,85,73,189,64,48,38,36,516,50,142])
def db5 : OTree Clause := .n db_5_0 db_5_1 db_5_2 db_5_3 db_5_4 db_5_5 db_5_6 db_5_7

set_option maxRecDepth 4000 in
def db_6_0 : OTree Clause :=
  .n (.n (.p [22,3,5,11,13,25,27] [84,127,337,186,72,302,68,46,77]) (.v [1,11,13,15,17,31,33,35,37,51,57,59,61]) (.v [36,42,48,58,64,66]) (.v [24,44,299]) (.v [64,66,68,295,345]) (.v [62,44,41,42,50,34,31,28,27,23,21,19,17,11,9,3]) (.v [62,59,53,66,47,43,50,35,32,31,28,27,23,21,19,17,11,9,7,5,3]) (.v [83,129,189,68,48,64,60,30,50,42,24])) (.n (.p [74,264,92] [72,184,189,62,68,36,42,7]) (.v [42,52,54,62,64]) (.v [9,17,23,27,29,43,47,55,59,61,67]) (.v [28,44,46,85,107]) (.v [78,86,135,60]) (.v [168,187,242,185,128,353,135,351,241,298,68,64,52,193,140,139,131,42,28]) (.v [295,287,305,197,111,392,163,329,142,135,85,131,241,77,75,273,351,199,243,52,64,133,356,50,32,28]) (.v [130,242,403,185,353,190,346,66,50,24])) (.o8 [132,294,134] [3,11,19,21,23,39,41,43,51,53,55,65] [9,23,27,29,37,47,49,55,61,67,69] [46,50,66,73,85,87,109,125,197,199,229,503,515,517] [50,82,48,45,42,41,39,37,35,33,31,28,27,25,23,21,19,17,15,13,11,5,3] [495,401,511,87,439,123,85,64,48,38,402] [55,65,53,48,39,42,46,16,33,27,25,19] [31,52,40,55,47,35,39,51,43,33,24,7]) (.o8 [188,388,226] [38,46,56,64,68] [58,131,135,243] [38,42,46,73,229] [196,304,303,243,188,253,68] [135,87,141,36,64,66,62,54,44,32,28] [304,133,86,140,62,66,64,54,46,296,16] [75,189,242,64,62,52,48,54,46,24]) (.o8 [294,346,296] [5,13,19,25,27,39,47,51,57,59,63,69] [16,66,139,143,181,461] [34,46,50,54,173,453] [295,135,163,193,355,251,188,252,301,133,346,64,28] [54,64,52,43,45,47,39,51,35,32,31,27,25,19,13,9,7,5,3] [243,350,83,185,131,58,64,42] [45,64,66,63,42,52,39,46,51,33,7]) (.o8 [32,38,42,46] [28,34,44,66,68] [48,60,77,119,297] [34,50,54,139,143,467,517,519] [130,74] [84,352,129,56,64,66,52,42,46,32,28] [54,31,47,51,42,33,15,7] [295,60,48,14]) (.o8 [1,3,5,7,9,31,33,37,39,41,43,45,47] [40,44,48,66,68] [24,62,187,215,303] [14,36,77,79,87,93,295,331,357,371,509] [61,59,57,13,11,17,31,33,15,37,53,55] [41,188,129,67,39,62,47,53,42,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [298,192,185,246,62] [37,43,31,45,7,33,39,35,41]) (.o8 [30,50,58,60] [7,21,25,29,35,41,45,53,57,61,67,69] [42,50,58,131,169,245,283] [52,54,135,143,351,357,393,519] [135,241,300,77,196,349,187,129,184,48,68,54,36,28] [62,66,46,42,50,32,28,27,23,17,9] [41,67,54,53,42,33,15,7] [141,188,83,62,46,50,142])
set_option maxRecDepth 4000 in
def db_6_1 : OTree Clause :=
  .n (.n (.p [40,3,5,11,13,21,23,25,27,31,33,45] [83,129,193,241,188,60,62,42,46,14]) (.v [1,11,13,15,17,31,35,37,53,55,57,59,61]) (.v [42,46,48,60,64,68]) (.v [46,64,189,191,195,229,347,351,353,399,419,453,459,473]) (.v [32,60,64,68,351,355,381,459,463,501]) (.v [84,58,302,44,42,50]) (.v [41,57,37,55,49,63,53,47,43,35,31,23,21,19,17,15,13,11,9,7,5,3]) (.v [184,243,135,138,251,188,68,64,60,50,252])) (.n (.p [76,302,82] [68,55,51,7]) (.v [3,11,19,21,23,31,39,41,43,51,55,65]) (.v [9,17,23,27,29,43,49,55,61,67,69]) (.v [28,68,135,141,163,183,351,355,463]) (.v [130,142,87,44]) (.v [243,185,302,68,64,52,82,188,85,46,42,50,34,28]) (.v [18,7]) (.v [131,188,48,58,64,40,50,304])) (.o8 [134,354,140] [3,11,19,21,23,39,41,53,55,63,65,67] [14,16] [52,399,403,427] [240,300,302,50] [54,48,39,45,46,63,43,50,34,33,31,28,27,25,23,21,19,13,11,5,3] [41,43,35,25,15,7] [62,61,52,58,37,48,46,43,27,24]) (.o8 [192,432,234] [44,46,50,56,62] [44,85,87] [14,36,60] [62,55,85,57,83,42,53,50,44,36,35,33,31,28,17,15,13,11] [62,54,43,44,47,51,35,32,31,28,27,23,21,19,17,15,13,11,9,7,5,3] [52,47,43,34,16,33,27,25,19] [75,243,62,36,52,48,54,46,24]) (.o8 [296,398,302] [5,13,19,27,33,39,45,47,57,59,63,69] [40,77,83,299,303] [36,46,64,79,87,123,349,357,439,509,515,523] [302,129,188,82,141,58,52,44,28] [84,188,243,56,62,54,42,46,28] [67,62,51,55,49,39,44,47,41,61,34,37,29,31,23,27,21,19] [46,55,52,39,51,33,7]) (.o8 [32,42,44,48] [28,34,52,62,66] [54,64,129,139,141,179,197,499] [36,42,44,77,297,299,331,335] [176,120] [64,49,54,62,52,43,46,39,35,32,31,9,7,5,3] [31,47,51,42,33,15,7] [83,242,75,195,189,46,54,38]) (.o8 [1,3,5,7,9,31,35,37,39,41,45,47,49] [40,44,60,62,66] [28,42,193,199,219,513] [14,50,62,139,177,457] [59,55,53,13,11,31,33,17,35,37,57,51] [193,83,142,68,188,129,66,62,50,32,28] [54,51,42,33,15,7] [69,59,57,45,27,19,33,25,39,65]) (.o8 [32,36,52,54] [16,42,46,54,64,68] [34,48,79,347,383] [34,42,48,54,113] [46,55,62,53,38,17,15,13,11,9,7,5,3] [191,111,241,128,400,188,68,48,52,42,244,28] [67,69,62,34,47,55,50,42,27,24] [120,139,62,50,14])
set_option maxRecDepth 4000 in
def db_6_2 : OTree Clause :=
  .n (.n (.p [42,38,3,5,7,9,11,13,15,17,53,55] [85,370,294,189,62,42,46,7]) (.v [1,11,13,17,31,33,35,37,51,53,57,59,61]) (.v [46,48,54,58,66,68]) (.v [32,52,64,75,77,85,111,123,241,287,305,329,345,497]) (.v [36,42,46,68,127,423,443]) (.v [390,241,277,187,294,133,78,129,75,62,50,34]) (.v [140,273,189,196,68,54,48,32,28]) (.v [48,189,66,63,41,35,47,39,42,33,15,7])) (.n (.p [78,354,84] [186,72,58,62,42,48,7]) (.v [3,11,19,21,23,31,39,41,43,53,63,65]) (.v [9,17,23,27,37,43,47,49,59,61,65]) (.v [36,38,58,73,117,191,225,235]) (.v [62,139,3,53,46,44,42,37,35,33,31,28,17,15,13,11,9,7,5]) (.v [59,57,66,63,39,46,45,42,33,28,27,25,19,13,5]) (.v [129,52,64,66,48,46,50,28,32]) (.v [83,129,131,189,60,190,398,64,48,66,46,50,24])) (.o8 [136,438,178] [24,46,58,62,64] [20,24] [46,50,60,66,135,173,181,351,391,453,461] [50,39,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [129,185,82,68,64,52,54,42,44,32,28] [194,300,77,40] [83,129,193,116,85,172,185,131,64,58,46]) (.o8 [196,488,224] [44,46,56,58,64] [46,79,85,349,355] [36,64,68,131,135,141,179,183,243,279,355,489] [78,54,82] [85,56,298,32] [445,401,249,50,38] [186,75,68,64,190,398,52,48,54,46,24]) (.o8 [300,448,334] [14,48,52,60,66] [30,83,399] [62,129,131,143,177,185,195,199,249,253,457] [188,242,192,83,86,62,42,28] [64,61,57,54,52,41,49,45,42,46,35,28,25,21,15,7] [142,62,68,64,54,44,42,34,16] [242,83,264,240,85,36,66,62,64,42,46,14]) (.o8 [34,38,42,46] [28,40,52,56,66] [24,85,87,103] [28,36,42,44,85,107,489,493] [456,120] [79,189,346,66,64,62,52,46,32,28] [62,47,51,42,33,15,7] [294,66,62,46,54,38,14]) (.o8 [14,32,36,52] [44,48,52,66,68] [46,135,141,173,347,351,355,401,453] [16,46,243,245,247,267,347,349] [56,84,87,62,46,42,53,50,41,39,36,31,23,21,19,11,3] [346,273,400,68,244,28] [79,64,34,52,58,46,42,24] [63,59,45,57,27,19,39,51,25,47]) (.o8 [32,50,54,60] [16,46,54,58,64,66] [40,66,73,79,125,189,387] [48,295,299,349,357] [62,43,45,53,38,36,35,33,31,28,25,23,21,19,17,15,13,11,9,7,5,3] [414,111,187,241,218,77,400,73,68,52,244,28] [49,188,129,34,47,53,42,33,15,7] [83,75,188,62,46,50,142])
set_option maxRecDepth 4000 in
def db_6_3 : OTree Clause :=
  .n (.n (.p [46,38,3,5,7,9,11,13,15,17,53,55,57,59] [55,51,46,7]) (.v [30,42,50,64,66]) (.v [9,17,23,27,29,37,43,47,59,61,65]) (.v [42,50,64,129,169,179,191,419]) (.v [53,46,3,48,44,43,41,39,31,28,23,21,19,11]) (.v [178,249,129,335,355,196,300,184,349,243,187,60,64,353,78,73,62,42,50,28]) (.v [54,49,67,46,43,50,32,27,23,17,9]) (.v [357,187,129,189,60,66,135,50,42,252])) (.n (.p [80,456,120] [188,38,68,66,54,7]) (.v [3,11,19,21,23,31,39,41,51,53,55,67]) (.v [9,17,23,27,37,43,49,55,59,61,65]) (.v [36,58,141,401,489]) (.v [62,83,52,46,44,42,37,35,33,31,28,27,25,23,21,17,15,13,11,9,7,5,3]) (.v [87,52,83,50,34]) (.v [62,39,50,44,43,46,16,31,23,21,19]) (.v [129,495,131,188,60,398,48,66,46,50,24])) (.o8 [140,492,168] [32,38,46,64,68] [77,87,299] [42,66,73,83,87,125,199,513] [83,44,41,38,37,35,33,31,28,27,25,23,21,17,15,13,11,9,7,5,3] [141,300,44,32] [66,54,51,48,39,42,47,16,33,27,25,19] [248,294,85,347,188,64,52,58,398,46,24]) (.o8 [214,622,224] [46,56,62,64,68] [38,129,131,165,185,191,245] [46,68,247,253,443,515] [67,248,133,192,142,75,302,62,54,129,43,53,50,41,44,39,36,35,31,28,25,23,21,19,15,11,7,3] [62,41,53,54,42,45,47,39,51,35,32,31,28,27,25,23,21,19,15,13,11,9,7,5,3] [141,189,134,64,50,38,16] [189,135,66,62,242,48,54,24]) (.o8 [304,492,334] [24,34,40,52,66] [38,75,83,247,251] [50,60,62,64,187,237,339,345] [87,84,64,62,54,46,52,44,36,28] [302,243,129,60,64,52,42,46,28] [130,75,249,267,243,168,64,138,42,16] [36,39,51,33,7]) (.o8 [34,40,44,48] [28,44,48,52,62] [56,131,143,249,253] [32,50,62,68,243,355,381,391,397] [436,176] [64,55,62,43,46,51,35,32,31,28,23,21,19,17,15,13,11,9,7,5,3] [188,186,83,348,79,48] [188,62,68,64,48,36,54,38,14]) (.o8 [14,32,52,58] [7,15,21,25,29,41,45,49,53,57,61,63] [48,62,64,73,77,121,123,187,231,345] [42,46,64,193,229,439,473] [62,42,53,50,45,39,36,35,33,31,28,27,25,23,21,19,15,13,11,7,5,3] [68,253,184,241,246,193,66,62,42,28] [34,69,41,55,52,58,46,39,51,42,27,24,19] [49,61,55,17,27,23,29,69,37,47]) (.o8 [32,54,56,60] [28,36,42,54,64,68] [64,189,195,197,351,353,355,459] [24,60,243,249,291,351,355,377,501] [295,77,301,163,135,48,28] [42,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [62,34,47,39,55,53,50,42,33,27,24,19] [75,66,68,36,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_6_4 : OTree Clause :=
  .n (.n (.p [44,38,3,5,7,9,11,13,15,17,21,23,25,27,31,33,53,57,59] [52,37,49,55,7]) (.v [38,42,50,52,66]) (.v [9,17,23,27,29,37,43,55,59,65,69]) (.v [40,187,193,199,299]) (.v [74,141]) (.v [188,62,46,41,42,50,34,33,31,28,27,23,21,19,17,15,13,11,9,3]) (.v [72,185,50]) (.v [131,83,52,50,24])) (.n (.p [84,496,110] []) (.v [3,11,19,21,23,31,39,41,53,55,63,65]) (.v [9,17,23,27,37,47,49,55,59,61,65]) (.v [36,38,48,64,75,123,247,279,285,439]) (.v [84,59,50,57,63,83,52,46,44,42,39,37,35,33,31,27,25,19,17,15,13,11,5]) (.v [67,59,41,47,62,43,50,34,33,31,28,27,23,21,19,17,11,9,7,5,3]) (.v [54,40,52,44,46,16]) (.v [64,40,66,46,55,35,50,33,24,15])) (.o8 [184,240,186] [32,44,46,50,64] [241,253,305] [28,46,64,349,353,355,439,473] [57,55,53,46,43,45,41,50,38,37,35,33,31,25,23,21,19,17,15,13,11,7,3] [141,82,56,302,54,42,44,32] [55,48,39,42,53,47,35,16,33,27,25,15,19] [67,58,52,40,55,46,39,51,43,27,24,19]) (.o8 [240,330,278] [5,13,19,25,27,33,39,45,57,59,65,69] [14,87,93,403] [56,62,64,131,135,177,179,243,395,397] [141,300,50,44] [249,141,32] [384,223,294,177,187,134,62,129,38,34] [79,295,242,48,24]) (.o8 [348,430,394] [24,34,52,62,66] [46,48,75,77,241,285,337] [16,64,195,197,213,459] [54,46,43,52,51,41,44,39,36,33,31,28,27,25,23,21,19,13,11,5,3] [135,198,304,189,242,129,60,64,62,52,42] [131,249,87,56,75,34] [66,64,46,43,52,55,38,33,7]) (.o8 [36,38,44,46] [28,44,48,66,68] [40,52,77,111,297] [34,38,62,131,133,165,177,241,277,333] [49,45,39,41,5,3,7,9,33,31,35,37] [129,188,64,63,52,43,46,39,51,35,32,31,28,23,21,19,11,9,7,5,3] [113,73,188,79,54,42] [61,59,37,53,33,17,35,57,51,31]) (.o8 [14,36,50,58] [7,15,21,25,35,41,45,49,53,61,63,69] [28,52,54,133,163,301,341] [32,50,62,75,77,109,121,241,329,339] [188,184,186,68] [58,49,45,67,63,53,50,35,32,25,21,15,7] [142,103,215,243,195,302,247,390,75,355,77,187,168,351,87,83,68,48,64,34,54,50,42,24] [49,61,59,17,27,23,29,43,55,47]) (.o8 [34,50,52,56] [28,36,46,54,64,66] [52,58,64,131,133,179,241,287,343,345] [24,50,64,185,191,197,215,245,401,411,419] [185,302,349,187,188,83,298,46,42,62,28] [49,63,53,67,47,43,50,35,32,31,27,25,23,21,19,17,15,11,9,7,3] [84,489,297,291,191,377,36,214,355,60,64,243,184,48,50,42,24] [75,188,60,64,48,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_6_5 : OTree Clause :=
  .n (.n (.p [70,158,102] [83,188,68,60,64,66,38,42,7]) (.v [38,50,54,62,64]) (.v [9,17,23,27,29,37,47,49,55,61,69]) (.v [28,34,42,46,107,415]) (.v [79,77,302,83,298,48,42]) (.v [240,401,295,179,218,187,296,64,66,142,351,251,247,138,46,42,50,34,28]) (.v [62,55,49,46,43,50,32,31,27,23,21,19,17,11,9,3]) (.v [48,55,35,62,50,33,15,7])) (.o8 [92,586,122] [3,11,19,21,23,31,39,43,51,53,63,67] [9,17,23,27,37,49,55,59,61,65,67] [32,44,87,403,507] [83,44,41,39,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [48,54,28,46,62,50] [40,53,51,44,43,46,35,16,33,31,23,21,15,19] [64,35,50,33,15,7]) (.o8 [184,272,218] [32,46,50,62,64] [14,143] [50,54,62,68,241,289,339,341] [129,304,85,139,193,52,133,38] [62,52,37,49,42,44,47,28,27,23,17,9] [44,68,51,55,52,46,41,43,34,31,23,21,19] [178,79,123,515,142,349,509,36,64,357,46]) (.o8 [242,370,264] [5,13,19,25,27,33,39,47,57,59,63,69] [32,46,60,77,119,297,329,337] [28,58,249,253,273,521] [72,86,52] [141,129,68,36,64,62,52,42,32,28] [350,64,68,66,44,54,38,34,16] [41,52,55,34,39,51,43,24,19]) (.o8 [356,510,384] [24,40,48,62,66] [38,62,75,77,121,241,333] [34,38,48,68,87,127,443,511] [79,356,64,489,56,355,351,135,128,139,73,87,141,62,46,42,52,36,28] [134,189,42] [51,25,15,7] [46,64,62,53,55,38,51,33,14]) (.o8 [38,40,44,48] [28,44,60,62,66] [54,64,139,141,179,459,499] [38,399,401,445] [49,43,35,45,5,3,7,9,33,39,31,41] [82,58,40,189,64,129,66,52,46,32,28] [84,355,111,215,103,112,143,73,83,135,75,64,401,245,54,52,46,42,24] [69,67,37,17,27,23,47,29,43,55]) (.o8 [14,50,54,56] [7,15,21,25,35,41,49,53,57,61,63,67] [28,42,189,193,219,349,353] [28,48,349,357] [188,250,253,184,192,138,86,68,42,62,28] [44,59,41,66,63,39,53,42,50,35,32,31,28,25,23,21,19,17,15,13,11,7,3] [188,68,48,64,34,54,50,42,24] [37,49,39,41,7,31,45,35,43]) (.o8 [34,52,54,58] [28,42,46,48,58,60] [46,64,79,83,123,349,353,439,473] [24,62,66,295,357,377,397] [299,87,34] [53,67,47,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [142,103,279,475,87,243,83,36,64,135,48,131,42,24] [84,75,60,64,48,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_6_6 : OTree Clause :=
  .n (.n (.p [72,188,78] [242,250,197,131,141,370,294,189,64,7]) (.v [40,42,52,54,62]) (.v [9,17,23,27,29,37,47,55,59,65,67]) (.v [36,48,87,403,509]) (.v [78,74,58]) (.v [178,191,223,401,169,347,64,188,84,46,42,50,34]) (.v [129,188,184,60,77,40,46,50,32,28]) (.v [41,47,54,39,35,50,43,33,45,7])) (.o8 [128,196,140] [3,11,19,21,23,31,41,43,51,53,55,65] [9,17,23,27,43,49,55,59,61,67,69] [28,66,83,87,107,125,441] [184,355,188,192,46] [296,36,34,28] [129,56,64,62,52,48,42,46,16] [48,66,40,65,46,54,39,63,50,33,27,24,19]) (.o8 [186,300,194] [32,50,62,64,68] [32,75,245] [32,52,56,64,141,179,459,497] [62,356,252,199,513,131,87,54,84,57,83,49,42,53,50,41,36,35,28,25,21,15,7] [53,67,43,51,31,23,21,19,17,15,13,11,9,7,5,3] [49,52,46,41,43,34,16,33,31,23,27,21,7] [58,52,40,54,46,35,39,43,33,24,7]) (.o8 [244,420,292] [5,13,19,25,27,33,45,47,57,59,63,69] [14,66,135,139,181,351,353,371,461] [24,34,52,66,295,357,377,383,393] [188,198,73,62,84,83,56,54,42,44,36,28] [251,512,131,107,183,135,489,355,244,141,87,82,68,36,64,62,42,28] [143,83,184,75,50,44,34] [135,303,139,214,188,353,357,295,64,66,62,54,24]) (.o8 [30,36,40,48] [24,40,62,66,68] [52,62,129,131,177,185,287] [44,241,247,299,305] [188,87,84,62,42,52,51,45,39,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [79,282,243,125,295,56,133,66,42,46] [79,351,298,87,135,75,48,58,24] [43,55,51,33,7]) (.o8 [1,3,5,7,9,31,33,35,37,39,41,43,49] [28,52,56,62,66] [42,48,62,85,87,121,437,493,495,513] [36,38,50,64,66,225,469] [49,47,45,43,5,3,7,9,33,39,31,41] [124,248,79,58,40,189,64,129,66,52,46,32,28] [68,54,59,51,42,33,15,7] [43,53,55,21,23,19,39,51,41,31]) (.o8 [16,34,52,56] [7,15,21,29,35,41,45,53,57,61,63,67] [42,46,75,83,247,251,283,473] [50,245,247,251,399,401,425] [54,44,53,38,36,33,31,27,25,23,21,17,15,13,11,9,7,5,3] [41,47,53,42,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [141,83,68,46,34,54,50,42,24] [74,38,50]) (.o8 [36,50,56,58] [28,42,46,54,60,66] [42,48,64,75,77,123,241,283,285,335,345] [42,52,62,64,189,353,393,397] [139,84,62,58,46,42,52,28] [185,187,138,133,62,302,50] [246,353,242,189,131,50,42] [46,33,7])
set_option maxRecDepth 4000 in
def db_6_7 : OTree Clause :=
  .n (.n (.p [72,234,116] [129,68,60,64,66,38,42,7]) (.v [42,50,52,54,64]) (.v [9,17,23,27,29,37,49,55,61,67,69]) (.v [38,64,68,75,77,123,127,241,333,345]) (.v [192,87,298,138,60,54,62,83,46,44,42]) (.v [52,59,78,189,192,141,63,39,45,42,50,34,33,28,27,25,19,13,5]) (.v [53,63,55,49,66,46,43,50,35,32,31,28,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [67,41,38,47,55,34,62,50,43,27,24,19])) (.o8 [130,242,134] [3,11,19,21,23,31,41,43,53,55,63,67] [9,23,27,29,37,43,47,49,59,61,67] [42,46,64,135,169,173,179,347,419] [53,83,41,39,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [82,64,68,54,48,38,50,28] [134,50,42,46] [55,50,33,15,7]) (.o8 [188,348,192] [38,46,50,56,68] [42,73,79,189] [28,44,64,247,251,273,439,471] [62,196,199,195,301,184,60,55,138,73,84,83,42,53,41,44,39,31,28,23,21,19,11,3] [82,36,64,66,62,54,44,32,28] [87,139,140,48,64,62,66,50,46,34,16] [139,84,353,376,191,188,52,40,54,24]) (.o8 [250,468,278] [5,13,19,25,27,39,45,47,51,59,65,69] [32,46,135,173,347,381] [16,50,64,131,141,179,267] [198,135,303,73,300,240,75,299,86,83,185,64,54,42,36,28] [304,242,186,58,193,48,62,42,32,28] [63,50,55,47,42,34,16,33,27,25,19] [85,623,377,349,292,192,185,509,75,357,295,36,66,62,46,401,24]) (.o8 [32,36,40,42] [28,34,44,52,56] [42,48,73,77,187,231,335] [16,34,54,68,135,143,183,357,383,519] [84,87,62,56,42,52,51,45,39,36,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [295,459,179,380,79,242,187,163,351,77,139,135,73,56,64,66,52,42,32,28] [54,31,34,47,51,42,33,15,7] [75,60,242,58,62,42,38,14]) (.o8 [1,3,5,7,9,31,33,35,37,41,43,45,49] [34,48,52,62,66] [28,54,56,62,141,163,177,457,499] [38,42,66,191,193,399,421,441] [43,47,41,45,5,3,7,9,33,35,37,39] [73,76,83,302,187,79,163,135,142,272,133,54,188,129,62,42,50,244,28] [64,69,53,58,46,51,42,15,7] [65,43,51,21,23,19,53,41,55,31]) (.o8 [30,34,54,58] [7,21,25,29,35,41,45,49,53,57,61,63] [54,64,135,141,179,351,355,459,499] [36,52,58,135,143,351,357,393,509,521] [135,244,131,58,36] [47,53,42,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [64,47,54,53,42,33,15,7] [83,60,66,68,42,38,46,50,14]) (.o8 [50,52,56,58] [28,42,48,54,66,68] [50,60,64,131,133,179,241,291,339,345] [36,42,44,87,403,509,513] [251,197,198,62] [139,64,48,36,62,66,50,32,28] [242,512,351,274,129,189,60,30,42,252] [33,7])
def db6 : OTree Clause := .n db_6_0 db_6_1 db_6_2 db_6_3 db_6_4 db_6_5 db_6_6 db_6_7

set_option maxRecDepth 4000 in
def db_7_0 : OTree Clause :=
  .n (.n (.p [18,3,5,7,11,13,15,25] [68,64,55,51,42,46,7]) (.v [1,11,13,15,17,31,33,35,37,53,55,57,59]) (.v [36,46,48,54,64,66]) (.v [24,64,66,303,345,523]) (.v [34,52,66,68,301,461,463]) (.v [79,517,109,340,347,223,195,243,247,199,248,513,87,123,187,298,75,73,64,54,44,42,50,34]) (.v [54,49,59,66,47,43,50,35,32,31,27,23,17,9,7,5,3]) (.v [82,189,68,60,50,42,24])) (.n (.p [74,266,94] [83,73,184,238,135,62,64,68,36,42,7]) (.v [42,52,62,64,66]) (.v [9,17,23,27,29,43,47,55,59,61,69]) (.v [50,62,129,133,177,187,339]) (.v [138,60,54,50,62,83,46,44,42,28]) (.v [178,355,169,295,77,302,197,128,353,68,142,64,52,193,75,85,46,42,34,28]) (.v [188,52,64,48,66,46,50,32,28]) (.v [41,47,55,35,50,33,15,7])) (.o8 [132,298,136] [3,11,19,21,23,39,41,43,51,53,55,67] [9,23,27,29,37,47,55,59,61,67,69] [32,42,46,50,109] [53,51,48,46,42,37,35,33,31,28,17,15,13,11,9,7,5,3] [82,64,58,66,48,38,50,34,28] [69,46,35,25,15,7] [55,47,35,33,15,7]) (.o8 [188,394,232] [38,46,58,62,64] [60,133,135,295] [42,66,79,87,125,349,357,441,513] [303,243,188,253,68,62,28] [87,141,36,64,66,62,54,44,32,28] [140,44,62,66,64,54,46,296,16] [189,242,64,62,52,48,54,46,24]) (.o8 [294,348,298] [5,13,19,27,33,39,45,47,51,57,59,63] [16,58,141] [44,241,247,253,299] [302,73,84,82,64,62,56,54,42,44,36,28] [41,55,52,43,45,47,39,51,35,31,28,23,21,19,11,9,7,5,3] [134,350,83,42] [44,14]) (.o8 [32,38,42,48] [28,34,48,52,62] [28,48,87,107] [36,54,64,75,79,113,123,243,279,289] [132,76] [352,129,56,64,66,52,42,46,32,28] [130,250,52,252] [188,294,62,75,46,54,38,298]) (.o8 [1,3,5,7,9,31,33,37,39,41,43,45,49] [40,44,52,56,66] [36,64,68,243,249,279,351,355,459,463,489] [36,46,66,77,79,87,125,295,331,337,357,509,515] [61,57,59,13,11,17,31,15,35,37,51,55] [40,67,62,47,42,50,32,27,23,17,9] [75,66,34,62,54,58,46,42,24] [47,37,31,43,7,33,35,41,45]) (.o8 [30,52,54,58] [16,42,46,48,54,64] [50,58,62,66,131,177,181,293] [24,46,68,75,85,103,127] [84,87,48,68,54,62,50,38,36,28] [64,63,41,49,45,46,53,50,35,32,25,21,15,7] [67,83,54,53,42,33,15,7] [188,83,92,62,46,50,14])
set_option maxRecDepth 4000 in
def db_7_1 : OTree Clause :=
  .n (.n (.p [42,3,5,11,13,21,23,25,27,31,33,45,47] [402,129,188,60,66,62,64,42,46,7]) (.v [1,11,13,15,31,33,35,37,51,53,55,57,61]) (.v [42,46,54,58,64,66]) (.v [32,50,129,191,221]) (.v [32,42,60,64,68,351,381,449,459,463]) (.v [44,42,50,34,33,31,28,27,25,23,21,19,17,13,11,9,5,3]) (.v [49,59,53,47,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [83,129,68,48,64,60,30,50,42,24])) (.n (.p [76,304,84] [63,55,51,7]) (.v [3,11,19,21,23,31,39,41,43,51,55,67]) (.v [9,17,23,27,29,43,49,59,65,67,69]) (.v [32,38,48,79,347,349,381,385]) (.v [298,294,355,243,240,46]) (.v [185,302,68,64,52,82,188,85,46,42,50,34,28]) (.v [26,21,15,7]) (.v [188,48,304,58,64,40,50])) (.o8 [134,356,142] [3,11,19,21,23,39,43,53,55,63,65,67] [14,18] [28,52,427,497] [300,302,299,86,83,50,44] [39,45,46,63,43,50,34,33,31,28,27,25,23,21,19,13,11,9,7,5,3] [43,52,35,25,15,7] [131,241,301,249,24]) (.o8 [192,434,236] [44,46,50,56,64] [58,64,129,131,179,185,235] [38,185,193,197,247] [57,83,42,53,50,41,44,39,36,35,33,31,28,27,25,23,21,19,17,15,13,11,7,5,3] [67,63,54,43,44,47,39,51,32,31,28,27,25,23,21,19,17,13,11,9,5,3] [74,58,94,16] [36,59,52,48,41,54,46,39,51,43,33,27,24,19]) (.o8 [296,400,304] [5,13,19,27,33,39,45,47,57,59,65,69] [16,54,129,195,213] [36,46,54,64,79,113,123] [132,87] [135,243,129,56,302,62,54,42,46,32,28] [55,47,42,34,16,33,27,25,19] [47,39,33,7]) (.o8 [32,42,46,48] [28,34,56,62,66] [44,75,87,247,253] [36,42,44,85,401,489,493] [178,122] [54,62,52,43,46,39,35,32,31,28,27,23,17,9,7,5,3] [59,47,39,51,33,27,24,19] [75,79,186,189,62,46,54,38,14]) (.o8 [1,3,5,7,9,31,35,37,39,43,45,47,49] [40,44,60,62,68] [52,195,199] [36,38,46,54,113] [61,55,53,13,11,31,33,17,35,37,57,51] [142,68,59,188,129,66,39,62,47,42,50,32,28,27,25,19,13,5] [34,68,41,55,52,39,51,24,19] [65,63,53,21,23,19,55,41,43,31]) (.o8 [32,36,52,56] [16,42,46,58,64,66] [42,48,64,68,79,123,127] [34,50,54,68,183,423,463] [135,241,131,187,141,58,48,66,50,28] [188,68,64,48,52,42,50,32,28] [62,188,129,34,47,39,55,50,42,33,27,24,19] [109,344,129,353,371,75,139,64,62,36,48,46,50,14])
set_option maxRecDepth 4000 in
def db_7_2 : OTree Clause :=
  .n (.n (.p [44,42,3,5,7,9,11,13,15,17,51,53,57] [64,55,51,49,46,7]) (.v [1,11,13,17,31,33,35,51,53,55,57,59,61]) (.v [46,48,54,60,64,66]) (.v [28,32,52,131,133,163,241,249,273,287,301,329,639]) (.v [36,42,191,193,195,225,449]) (.v [64,57,131,84,62,46,42,50,34,33,31,28,17,15,13,11]) (.v [294,196,184,68,54,48,66,50,32,28]) (.v [49,66,63,41,35,47,39,42,33,15,7])) (.n (.p [78,356,86] [72,58,66,62,42,48,7]) (.v [3,11,19,21,23,31,39,41,43,53,63,67]) (.v [9,17,23,27,37,43,47,49,59,61,67]) (.v [48,58,75,77,117,241,245,285,297,343]) (.v [53,46,44,41,39,37,35,33,31,28,23,21,19,17,15,13,11,9,7,5,3]) (.v [82,188,63,45,42,50,34,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [32,25,15,7]) (.v [187,140,75,82,184,189,60,398,48,66,46,24])) (.o8 [136,440,180] [24,46,58,64,68] [22,24] [28,32,42,46,85,107,493,639] [39,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [185,82,68,64,52,54,42,44,32,28] [189,195,300,77,138,48,54] [82,141,116,351,75,85,354,353,52,242,58,48,24]) (.o8 [196,494,230] [44,46,58,62,64] [48,79,87,349,357] [42,50,62,73,83,87,109,121,199,513,517] [184,79,240,68,62,86,303,42,28] [106,129,304,301,240,251,135,77,48,218,64,54,42,28] [122,129,139,131,64,184,50,16] [75,68,64,190,398,52,48,54,46,24]) (.o8 [300,452,336] [14,48,52,62,66] [52,64,66,129,131,179,181,185,287,293] [16,36] [62,58,28,42,52,44] [302,129,68,62,54,52,42,46,32,28] [141,185,300,143,188,168,62,68,64,138,44,42,296,16] [189,243,357,240,66,62,64,46,298]) (.o8 [34,38,42,48] [28,40,52,60,62] [38,48,79,85,347,349,355,385,401,495] [32,36,131,135,243,279,381] [458,122] [84,399,295,241,78,273,184,243,52,32,28] [54,68,64,63,58,30,35,51,42,15,7] [36,66,62,46,53,54,38,7]) (.o8 [14,32,36,54] [44,48,56,62,66] [48,54,135,141,175,347,351,355,401,455,495,499] [16,52,64,139,179,399,419,459] [64,57,62,49,46,42,53,50,41,45,35,25,21,15,7] [37,59,57,45,55,41,39,47,53,35,31,28,17,15,13,11,9,7,5,3] [179,133,141,83,188,66,64,34,52,58,46,42,24] [59,65,49,17,27,23,29,37,55,61]) (.o8 [32,50,56,58] [28,36,42,46,54,58] [28,77,79,107,295,299,349] [36,46,66,79,83,125,349,353,441,469,473] [67,63,43,45,41,53,50,36,35,31,25,23,21,19,15,11,7,3] [346,111,241,77,73,188,68,52,244] [131,58,48,188,83,50,42,24] [75,188,66,68,36,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_7_3 : OTree Clause :=
  .n (.n (.p [48,38,3,5,7,9,11,13,15,17,53,55,57,59,61] [84,83,188,62,46,7]) (.v [30,42,52,62,64]) (.v [9,17,23,27,29,37,43,47,59,61,67]) (.v [32,42,64,131,135,169,179,243,283,381]) (.v [192,52,298]) (.v [129,335,355,196,300,243,187,298,60,64,353,78,75,139,73,85,62,46,42,50,28]) (.v [62,53,55,67,46,43,50,32,31,23,21,19,17,15,13,11,9,7,5,3]) (.v [83,189,60,64,66,34,46,50,42,24])) (.n (.p [80,458,122] [253,38,68,66,54,7]) (.v [3,11,19,21,23,31,39,41,51,53,63,65]) (.v [9,17,23,27,37,43,49,55,59,61,67]) (.v [36,38,48,73,79,189,193,225,231,349,385]) (.v [188,87,242,186,75,58,135,50,129,44,28]) (.v [67,59,63,45,42,50,34,33,31,28,27,25,23,21,19,13,11,5,3]) (.v [50,43,46,35,25,15,7]) (.v [131,347,188,60,398,48,66,46,50,24])) (.o8 [140,494,174] [32,38,50,56,64] [81] [42,66,83,87,125,441,513] [44,41,38,37,35,33,31,28,27,25,23,21,17,15,13,11,9,7,5,3] [68,64,28,52,54,42,44,32] [140,350,48,44] [294,85,347,188,131,64,52,58,398,46,24]) (.o8 [218,638,220] [5,13,19,25,27,33,39,45,51,57,59,63] [54,64,129,131,179,185,289] [42,46,62,66,73,121,125,229] [84,302,62,54,83,43,53,50,41,44,39,36,35,33,31,28,25,23,21,19,15,11,9,7,5,3] [41,53,3,54,42,45,47,39,51,35,32,31,28,27,25,23,21,19,15,13,11,9,7,5] [189,134,64,50,38,16] [82,198,295,188,135,353,48,54]) (.o8 [304,498,340] [24,34,40,66,68] [38,46,64,75,123] [42,50,60,62,64,237,481] [356,188,349,86,129,75,62,54,46,52,36,28] [188,198,304,243,129,60,52,46,28] [75,249,243,184,77,212,168,62,64,138,44,42,296,16] [63,64,39,51,33,7]) (.o8 [34,40,46,48] [28,44,48,52,66] [16,50,64,131,179,249,267,459] [36,42,50,131,135,169,243,279,283,391] [438,178] [62,43,46,51,35,32,31,28,27,23,21,19,17,15,13,11,9,7,5,3] [77,348,87,79,48] [43,51,33,7]) (.o8 [14,32,52,60] [7,15,21,25,29,41,45,49,53,57,61,69] [32,46,62,64,75,85,121,123] [46,64,247,251,439,473] [56,63,46,42,53,50,41,45,39,36,35,31,28,25,23,21,19,15,11,7,3] [39,62,47,53,42,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [51,42,33,15,7] [69,65,37,17,27,23,29,49,47,55]) (.o8 [34,36,50,54] [28,36,42,54,66,68] [46,64,66,189,195,229,351,353,453,459,461,473] [50,60,62,243,249,291,351,355,391,397,457,501] [48,52,50,38,36,28] [56,49,67,47,50,32,27,23,17,9] [49,188,34,47,53,42,33,15,7] [49,55,46,33,7])
set_option maxRecDepth 4000 in
def db_7_4 : OTree Clause :=
  .n (.n (.p [70,128,72] [61,64,38,49,55,7]) (.v [38,42,50,54,62]) (.v [9,17,23,27,29,37,43,55,59,67,69]) (.v [34,42,50,73,77,87,109,187,199,223,335,339,513,517]) (.v [184,198,87,192,44]) (.v [192,246,131,50]) (.v [129,356,185,347,188,68,40,302,46,50,32]) (.v [83,52,50,24])) (.o8 [84,498,112] [3,11,19,21,23,31,39,41,53,55,63,67] [9,17,23,27,37,47,49,55,59,61,67] [36,64,66,129,135,139,179,181,189,225,353,469] [78,163,86,135,28] [59,41,47,62,43,50,34,33,31,28,27,23,21,19,17,11,9,7,5,3] [67,55,40,52,51,44,43,46,37,29,31,23,27,21,19] [61,37,49,65,46,55,50,43,27,24]) (.o8 [184,242,188] [32,44,46,62,64] [75,77,85,87,241,253,305] [28,46,66,349,353,355,441,473,503] [55,53,3,46,43,45,41,50,38,37,35,33,31,25,23,21,19,17,15,13,11,7] [82,56,64,66,54,42,44,32,28] [66,54,50,48,39,44,42,16,33,27,25,19] [294,189,64,66,186,242,133,52,24]) (.o8 [240,334,282] [5,13,19,25,27,33,39,45,59,63,65,69] [62,83,85,87,121,437] [42,46,62,64,66,229] [62,54,83,43,53,50,41,44,39,36,35,33,31,28,25,23,21,19,15,11,9,7,5,3] [186,353,294,241,243,355,248,64,52] [45,38,47,43,34,16,33,27,25,7] [242,62,48,54,46,24]) (.o8 [350,444,384] [24,34,52,62,68] [46,68,75,77,127,241,337] [34,56,75,77,115,241,277] [46,43,3,52,51,41,44,39,36,33,31,28,27,25,23,21,19,13,11,5] [198,304,42,189,242,129,60,64,62,52] [130,56,459,179,64,62,16] [64,46,43,52,55,51,33,7]) (.o8 [36,38,44,48] [28,44,52,56,62] [46,58,79,117,347] [16,64,66,189,193,213,349,353,439,441] [49,47,39,41,5,3,7,9,33,31,35,37] [128,66,63,52,43,39,51,31,28,23,21,19,11,3] [188,193,133,135,79,242,75,64,68,296,402,54,52,46,42,24] [59,57,45,65,27,19,33,25,39,63]) (.o8 [14,36,50,60] [7,15,21,25,35,41,45,49,53,61,67,69] [58,135,141,351,355] [32,36,135,141,351,355,381,489] [129,87,68,46,42,62,52,50] [142,128,40] [243,84,87,83,188,68,48,64,34,54,50,42,24] [49,47,35,41,7,33,31,43,45]) (.o8 [34,50,52,58] [28,36,48,54,64,66] [32,52,58,64,131,179,249,287,459] [42,50,64,185,191,245,283,419] [184,188,192,73,84,46,42] [44,64,63,53,67,43,50,32,31,23,21,19,11,3] [138,75,291,36,214,355,60,64,302,83,188,48,131,50,42,24] [188,60,64,48,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_7_5 : OTree Clause :=
  .n (.n (.p [70,162,106] [124,381,355,196,74,185,241,351,194,129,459,68,60,64,66,7]) (.v [38,50,54,62,66]) (.v [9,17,23,27,29,37,47,49,55,65,67]) (.v [28,46,85,87,107,515]) (.v [78,84,58]) (.v [345,241,295,179,187,133,64,66,56,185,188,129,135,50]) (.v [41,53,63,55,46,43,50,31,23,21,19,17,15,13,11,9,7,5,3]) (.v [47,67,49,55,35,50,33,15,7])) (.o8 [94,594,120] [3,11,19,21,23,31,39,43,51,55,63,67] [9,17,23,27,37,49,55,59,61,65,69] [32,44,48,64,87,123,439,507,523] [54,58,82,52,46,44,42,28] [54,39,41,45,46,62,43,50,34,33,31,28,9,7,5,3] [43,46,35,25,15,7] [129,189,46,54,50]) (.o8 [184,276,222] [32,46,50,62,68] [14,301] [62,251,253] [41,37,35,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [82,58,66,52,42,44,32,28] [344,399,298,85,38,64,52,46,296,16] [189,36,64,66,58,52,40,46,24]) (.o8 [242,378,274] [5,13,19,25,27,33,39,47,57,63,65,69] [42,62,64,73,77,121,123,187,335,345] [46,58,131,173,245] [85,52,50,44] [247,85,32] [192,184,64,68,66,44,54,38,34,16] [55,33,15,7]) (.o8 [356,516,390] [24,40,48,62,68] [50,62,131,133,177,241,339] [28,34,50,54,129,163,195,219,223,643] [251,353,356,64,355,62] [243,135,58,46] [75,138,350,188,50,79,46] [78,188,75,58,38]) (.o8 [38,42,44,46] [28,48,52,56,62] [16,54,139] [36,50,64,131,179,245,279,419] [49,47,41,45,5,3,7,9,33,39,31,35] [243,58,46] [133,86,300,78,357,75,64,68,245,296,54,52,46,42,24] [69,61,59,17,27,23,29,43,55,37]) (.o8 [14,50,54,60] [7,15,21,25,35,41,49,53,57,61,63,69] [42,189,193,349,353] [36,50,68,131,135,141,183,243,279,355,391,489] [42,62,52,50,45,36,33,31,28,27,25,23,21,17,13,11,9,5,3] [108,639,381,355,78,106,135,141,50,32,28] [189,54,42] [62,55,49,46,43,50,32,31,27,23,21,19,17]) (.o8 [36,50,52,54] [28,42,46,48,58,64] [54,64,195,197,459,499] [34,299,301] [82,56,46,54,64,42,62,34,28] [67,47,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [84,243,83,291,214,302,196,184,60,36,64,189,48,250,50,42,24] [75,60,64,48,62,42,46,50,14])
set_option maxRecDepth 4000 in
def db_7_6 : OTree Clause :=
  .n (.n (.p [72,194,80] [353,197,84,83,349,189,64,42]) (.v [40,42,52,54,64]) (.v [9,17,23,27,29,37,47,55,61,67,69]) (.v [28,46,50,131,135,163,173,243,249,273,351,391,453,643]) (.v [129,135,74,58,50,42]) (.v [295,64,66,56,188,84,46,42,50,34,28]) (.v [188,184,28,60,77,40,46,50,32]) (.v [47,35,62,50,33,15,7])) (.o8 [128,198,142] [3,11,19,21,23,31,41,43,51,53,55,67] [9,17,23,27,43,55,59,61,65,67,69] [28,44,46,87,107,515] [84,54,62,56,50,83,48,46,42,28] [297,34] [189,73,42,16] [131,68,188,40,46,50,24]) (.o8 [186,304,196] [38,44,46,50,56] [32,131,245] [32,42,193,197,199,221,465,493,507,513] [63,61,54,59,57,49,47,42,53,50,41,39,35,33,27,25,21,19,15,13,7,5] [67,62,54,43,44,47,51,32,31,28,27,23,21,19,17,15,13,11,9,7,5,3] [52,46,43,34,16,33,27,25,7] [85,278,248,134,68,64,357,36,52,40,54,46,24]) (.o8 [246,426,286] [5,13,19,25,27,33,45,51,57,59,63,65] [60,66,135,139,181,351,353,461,481] [36,42,48,52,111] [73,303,62,84,83,56,54,42,44,36,28] [241,188,243,185,68,62] [139,350,50,42,16] [82,188,242,357,36,64,66,62,46,54,245,296,24]) (.o8 [30,36,42,48] [24,48,52,60,62] [42,52,54,129,169,191] [64,66,68,241,293,345] [82,129,189,133,84,62,55,42,52,51,41,39,33,31,27,25,23,21,19,17,15,13,11,9,7,5,3] [192,243,129,188,56,302,52,46,32,28] [87,135,75,48,58,62,54,34,42,24] [59,64,42,53,55,38,51,33,14]) (.o8 [1,3,5,7,9,31,33,35,37,39,41,45,47] [28,52,56,62,68] [50,54,62,68,129,177,183,239] [38,48,64,85,87,123,439,495,511,523] [43,47,41,45,5,3,7,9,31,35,37,39] [352,241,185,242,186,302,28] [54,59,51,42,33,15,7] [63,43,55,21,23,19,51,41,31,53]) (.o8 [16,34,52,58] [7,15,21,29,35,41,45,53,57,61,67,69] [28,46,75,87,107,247,253,273,515] [24,42,52,64,73,83,103,111,123,215,625] [44,53,38,36,33,31,27,25,23,21,17,15,13,11,9,7,5,3] [56,55,37,65,49,47,50,32,27,23,17,9] [83,68,46,34,54,50,42,24] [83,189,135,349,179,64,48,38,516,50,87]) (.o8 [36,50,56,60] [28,42,46,54,64,66] [24,48,64,83,87,103,123,439,475,523] [30,42,79,347,379] [84,64,62,58,46,42,52,28] [194,184,83,32] [83,291,214,302,196,129,60,36,64,189,48,250,50,42,24] [391,489,355,279,135,349,247,131,141,243,68,64,36,50])
set_option maxRecDepth 4000 in
def db_7_7 : OTree Clause :=
  .n (.n (.p [72,236,118] [63,38,49,55,51,7]) (.v [42,50,52,62,64]) (.v [9,17,23,27,29,37,49,59,61,65,67]) (.v [50,52,66,191,199,399,403,421,517]) (.v [87,298,138,60,54,50,62,83,46,44,42]) (.v [131,349,294,56,133,355,192,46,50]) (.v [49,35,31,27,25,23,21,19,17,15,13,11,9,7,5,3]) (.v [47,55,62,50,33,15,7])) (.o8 [130,246,136] [3,11,19,21,23,31,41,43,53,55,65,67] [9,23,27,29,37,43,47,49,59,61,69] [32,52,56,64,179,419,459] [50,198,72,186,129] [109,84,38,50] [52,46,35,25,15,7] [47,50,33,15,7]) (.o8 [188,350,194] [38,46,50,58,62] [44,75,77,241] [44,56,77,115,297] [63,60,55,59,57,47,42,53,41,39,36,33,31,28,27,25,23,21,19,13,11,5,3] [135,381,251,139,248,141,129,36,54,32] [143,350,48,34] [63,242,36,59,52,40,54,46,39,51,33,27,24,19]) (.o8 [250,474,284] [5,13,19,25,27,39,45,47,57,59,63,65] [62,64,66,185,293] [16,34,50,66,181,421,461] [199,303,304,62] [129,58,48,64,62,52,42,32,28] [64,62,50,55,49,44,47,42,61,37,29,23,27] [75,36,64,66,62,46,54,34,24]) (.o8 [32,36,40,46] [28,34,44,52,62] [42,66,73,77,125,187,335] [42,44,62,64,185,227,283] [129,188,85,87,64,62,56,46,42,52,36,28] [79,188,56,64,66,52,42,46,32,28] [62,41,52,55,31,34,47,39,33,15,7] [55,51,33,7]) (.o8 [1,3,5,7,9,31,33,35,37,41,43,47,49] [34,48,56,62,66] [28,42,187,193,219,299,303,335] [38,42,64,193,439] [49,47,41,45,5,3,7,9,33,35,37,39] [72,513,106,142,199,62,42,50,32,28] [139,129,135,188,353,54] [65,63,55,21,23,19,53,41,51,31]) (.o8 [30,36,50,54] [7,21,25,29,35,41,45,49,53,57,61,69] [24,141,143,159] [58,64,73,75,85,117,123,185,191,197,235,245,401,419] [139,73,66,58,64,50,38,36] [67,46,39,53,42,50,35,32,31,25,23,21,19,15,11,7,3] [135,75,129,48,58,188,50,24] [68,65,42,38,55,46,50,14]) (.o8 [50,52,56,60] [28,42,48,58,64,66] [42,50,60,64,131,141,169,179,283,291,493,501] [36,54,56,133,297,301,331,341] [87,242,83,85,62,42,52,34,28] [193,195,83,191,64,356,346,62,50,32] [290,250,184,64,60,30,50,42] [68,64,55,51,43,46,7])
def db7 : OTree Clause := .n db_7_0 db_7_1 db_7_2 db_7_3 db_7_4 db_7_5 db_7_6 db_7_7

def db : OTree Clause := .n db0 db1 db2 db3 db4 db5 db6 db7

theorem last_empty : oget [] db 4198 = [] := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk0 : List AxTag := [.sym 1 2 [2,2],.sym 1 6 [2,2,0,0,2,2],.sym 1 13 [2,2,0,0,2,2,0,0,2,0,0,2,2],.sym 2 1 [2],.sym 2 5 [2,0,0,2,2],.sym 2 10 [2,0,0,2,2,0,0,2,2,2],.sym 2 11 [2,0,0,2,2,0,0,2,2,2,0],.sym 4 9 [2,0,0,0,2,0,0,0,2],.sym 6 3 [2,0,0],.sym 6 4 [2,0,0,0],.sym 1 16 [2,2,0,0,2,2,0,0,2,0,0,2,2,0,0,2],.sym 1 19 [2,2,0,0,2,2,0,0,2,0,0,2,2,0,0,2,0,0,2],.sym 1 23 [2,2,0,0,2,2,0,0,2,0,0,2,2,0,0,2,0,0,2,0,0,2,2],.sym 2 15 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2],.sym 2 20 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,0,0,2,2,2],.sym 2 21 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,0,0,2,2,2,0],.sym 2 21 [2,0,0,2,2,0,0,2,2,2,0,0,0,0,2,0,0,2,2,2,1],.sym 6 19 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2],.sym 6 20 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,0],.sym 6 20 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,1],.sym 6 21 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,0,0],.sym 6 21 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,0,1],.sym 6 21 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,1,0],.sym 6 22 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,0,0,1],.sym 6 22 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,1,0,0],.sym 6 22 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,1,0,1],.sym 6 23 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,0,0,0,0],.sym 6 23 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,0,0,1,0],.sym 6 23 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,0,0,1,1],.sym 6 23 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,0,1,0,0],.sym 6 23 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,1,0,0,0],.sym 6 24 [2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,1,0,0,0,0],.sym 7 19 [2,0,0,0,0,0,0,0,0,0,0,2,2,0,0,2,0,0,2],.sym 7 21 [2,0,0,0,0,0,0,0,0,0,0,2,2,0,0,2,0,0,2,0,1],.sym 8 20 [2,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,2,2,0],.sym 8 20 [2,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,2,2,1],.sym 8 21 [2,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,2,2,0,0],.sym 8 21 [2,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,2,2,1,0],.sym 8 22 [2,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,2,2,1,0,0],.tri 0 1 2,.tri 0 1 3,.tri 0 1 4,.tri 0 1 5,.tri 0 1 9,.tri 0 1 10,.tri 0 1 11,.tri 0 1 24,.tri 0 1 26,.tri 0 1 43,.tri 0 1 44,.tri 0 1 45,.tri 0 1 46,.tri 0 2 3,.tri 0 2 4,.tri 0 2 5,.tri 0 2 8,.tri 0 2 10,.tri 0 2 11,.tri 0 2 19,.tri 0 2 20,.tri 0 2 24,.tri 0 2 26,.tri 0 2 41,.tri 0 2 42,.tri 0 2 46,.tri 0 3 4,.tri 0 3 5,.tri 0 3 8,.tri 0 3 9,.tri 0 3 11,.tri 0 3 19,.tri 0 3 20,.tri 0 3 26,.tri 0 3 38,.tri 0 3 39,.tri 0 3 45,.tri 0 4 5,.tri 0 4 8,.tri 0 4 9,.tri 0 4 10,.tri 0 4 20,.tri 0 4 37,.tri 0 4 39,.tri 0 4 44,.tri 0 5 8,.tri 0 5 9,.tri 0 5 10,.tri 0 5 11,.tri 0 5 19,.tri 0 5 24,.tri 0 5 37,.tri 0 5 38,.tri 0 5 40,.tri 0 5 43,.tri 0 8 43,.tri 0 8 44,.tri 0 8 45,.tri 0 8 46,.tri 0 9 40,.tri 0 9 41,.tri 0 9 42,.tri 0 9 46,.tri 0 10 38,.tri 0 10 39,.tri 0 10 42,.tri 0 10 45,.tri 0 11 37,.tri 0 11 39,.tri 0 11 41,.tri 0 11 44,.tri 0 19 44,.tri 0 20 43,.tri 0 24 39,.tri 0 26 37,.tri 1 2 3,.tri 1 2 4,.tri 1 2 5,.tri 1 2 7,.tri 1 2 10,.tri 1 2 11,.tri 1 2 24,.tri 1 2 26,.tri 1 2 35,.tri 1 2 36,.tri 1 2 46,.tri 1 3 4,.tri 1 3 5,.tri 1 3 7,.tri 1 3 9,.tri 1 3 11,.tri 1 3 26,.tri 1 3 33,.tri 1 3 36,.tri 1 3 45,.tri 1 4 5,.tri 1 4 7,.tri 1 4 9,.tri 1 4 10,.tri 1 4 33,.tri 1 4 35,.tri 1 5 7,.tri 1 5 9,.tri 1 5 10,.tri 1 5 11,.tri 1 5 24,.tri 1 5 31,.tri 1 5 32,.tri 1 5 34,.tri 1 5 43,.tri 1 7 43,.tri 1 7 44,.tri 1 7 45,.tri 1 7 46,.tri 1 9 34,.tri 1 9 35,.tri 1 9 36,.tri 1 9 46,.tri 1 10 32,.tri 1 10 33,.tri 1 10 36,.tri 1 10 45,.tri 1 11 31,.tri 1 11 33,.tri 1 11 35,.tri 1 11 44,.tri 1 24 33,.tri 2 3 4,.tri 2 3 5,.tri 2 3 6,.tri 2 3 7,.tri 2 3 8,.tri 2 3 11,.tri 2 3 19,.tri 2 3 20,.tri 2 3 26,.tri 2 3 29,.tri 2 3 30,.tri 2 3 36,.tri 2 3 42,.tri 2 4 5,.tri 2 4 6,.tri 2 4 7,.tri 2 4 8,.tri 2 4 10,.tri 2 4 20,.tri 2 4 28,.tri 2 4 30,.tri 2 4 35,.tri 2 4 41,.tri 2 5 6,.tri 2 5 7,.tri 2 5 8,.tri 2 5 10,.tri 2 5 11,.tri 2 5 19,.tri 2 5 24,.tri 2 5 28,.tri 2 5 29,.tri 2 5 34,.tri 2 5 40]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk0 : checkAxList db 0 axChunk0 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk1 : List AxTag := [.tri 2 6 10,.tri 2 6 11,.tri 2 6 24,.tri 2 6 26,.tri 2 6 46,.tri 2 7 40,.tri 2 7 41,.tri 2 7 42,.tri 2 7 46,.tri 2 8 34,.tri 2 8 35,.tri 2 8 36,.tri 2 8 46,.tri 2 10 29,.tri 2 10 30,.tri 2 10 36,.tri 2 10 42,.tri 2 11 28,.tri 2 11 30,.tri 2 11 35,.tri 2 11 41,.tri 2 19 35,.tri 2 24 30,.tri 2 26 28,.tri 3 4 5,.tri 3 4 6,.tri 3 4 7,.tri 3 4 8,.tri 3 4 9,.tri 3 4 20,.tri 3 4 30,.tri 3 4 33,.tri 3 4 39,.tri 3 5 6,.tri 3 5 7,.tri 3 5 8,.tri 3 5 9,.tri 3 5 11,.tri 3 5 19,.tri 3 5 27,.tri 3 5 29,.tri 3 5 32,.tri 3 5 38,.tri 3 6 9,.tri 3 6 11,.tri 3 6 26,.tri 3 6 45,.tri 3 7 38,.tri 3 7 39,.tri 3 7 45,.tri 3 8 33,.tri 3 8 36,.tri 3 8 45,.tri 3 9 29,.tri 3 9 30,.tri 3 9 36,.tri 3 9 42,.tri 3 11 27,.tri 3 11 30,.tri 3 11 33,.tri 3 11 39,.tri 3 19 33,.tri 4 5 6,.tri 4 5 7,.tri 4 5 8,.tri 4 5 9,.tri 4 5 10,.tri 4 5 28,.tri 4 5 31,.tri 4 5 37,.tri 4 6 9,.tri 4 6 10,.tri 4 6 44,.tri 4 7 37,.tri 4 7 39,.tri 4 7 41,.tri 4 7 44,.tri 4 8 31,.tri 4 8 33,.tri 4 8 35,.tri 4 8 44,.tri 4 9 28,.tri 4 9 30,.tri 4 9 35,.tri 4 9 41,.tri 4 10 30,.tri 4 10 33,.tri 4 10 39,.tri 5 6 9,.tri 5 6 10,.tri 5 6 11,.tri 5 6 24,.tri 5 6 43,.tri 5 7 38,.tri 5 7 40,.tri 5 8 31,.tri 5 8 34,.tri 5 8 43,.tri 5 9 29,.tri 5 9 34,.tri 5 10 38,.tri 5 11 28,.tri 5 11 31,.tri 5 11 37,.tri 5 19 31,.tri 5 24 27,.tri 6 9 46,.tri 6 10 45,.tri 6 11 44,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degLE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk1 : checkAxList db 200 axChunk1 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk2 : List AxTag := [.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degGE 0,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degLE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degGE 1,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degLE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk2 : checkAxList db 400 axChunk2 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk3 : List AxTag := [.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degGE 2,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degLE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degGE 3,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk3 : checkAxList db 600 axChunk3 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk4 : List AxTag := [.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degLE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degGE 4,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk4 : checkAxList db 800 axChunk4 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk5 : List AxTag := [.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degLE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degGE 5,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degLE 6,.degGE 6,.hall [0,1,6],.hall [0,2,7,9],.hall [0,3,7,10],.hall [0,4,7,11],.hall [0,6,7,8],.hall [1,2,8,9],.hall [1,3,8,10],.hall [1,4,8,11],.hall [1,6,7,8],.hall [2,3,9,10],.hall [2,4,9,11],.hall [3,4,10,11],.hall [0,3,4,10,11],.hall [2,4,8,9,11],.hall [2,6,7,8,9],.hall [3,6,7,8,10],.hall [4,6,7,8,11],.hall [2,6,7,8,9,10],.hall [0,6,7,12],.hall [1,8,11,19],.hall [4,8,11,19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk5 : checkAxList db 1000 axChunk5 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk6 : List AxTag := [.hall [1,5,8,20],.hall [3,10,11,24],.hall [4,10,11,24],.hall [4,5,11,26],.hall [0,2,6,27],.hall [1,2,6,27],.hall [0,3,6,28],.hall [1,3,6,28],.hall [0,4,6,29],.hall [1,4,6,29],.hall [0,5,6,30],.hall [1,5,6,30],.hall [0,2,3,31],.hall [0,2,4,32],.hall [0,2,5,33],.hall [0,3,4,34],.hall [0,3,5,35],.hall [0,4,5,36],.hall [1,2,3,37],.hall [1,2,4,38],.hall [1,2,5,39],.hall [1,3,4,40],.hall [1,3,5,41],.hall [1,4,5,42],.hall [2,3,4,43],.hall [2,3,5,44],.hall [2,4,5,45],.hall [3,4,5,46],.hall [0,7,9,10,31],.hall [0,7,9,11,32],.hall [0,7,10,11,34],.hall [1,2,3,41,44],.hall [1,2,4,42,45],.hall [1,3,8,20,41],.hall [2,3,4,44,45],.hall [2,3,7,9,31],.hall [2,4,7,9,32],.hall [0,5,6,7,20],.hall [0,5,7,10,35],.hall [0,5,7,11,36],.hall [0,5,35,36,44,45],.hall [0,6,7,10,20,35],.hall [0,6,7,11,29],.hall [0,6,7,20,29,36],.hall [0,35,36,43,44,45],.hall [0,4,7,10,34],.hall [1,2,3,6,31],.hall [1,2,3,39,44],.hall [0,5,7,9,33],.hall [0,6,7,10,28],.hall [1,2,3,28,33,44],.hall [0,4,5,9,11,45],.hall [0,4,5,35,44,45],.hall [0,5,33,35,44],.hall [0,6,7,11,19],.hall [0,7,9,10,11,43],.hall [1,2,6,30,33],.hall [1,3,5,30,33,44],.hall [1,3,5,30,35],.hall [1,5,30,33,35,44],.hall [0,3,7,28,33,35,43],.hall [0,3,33,35,44],.hall [0,4,6,28,35,42],.hall [0,2,4,33,43,44],.hall [0,2,6,28,33,35],.hall [0,2,7,10,33,35],.hall [0,2,33,35,44],.hall [1,2,4,9,19],.hall [1,2,5,9,19,45],.hall [1,3,42,43,44,45],.hall [1,5,8,9,19,45],.hall [1,5,8,9,42,45],.hall [1,5,8,19,42],.hall [0,2,4,6,9,19],.hall [0,2,9,10,33,44],.hall [0,7,9,10,33,44],.hall [0,7,10,33,35,44],.hall [1,3,5,28,35],.hall [1,5,6,28,35],.hall [2,3,43,44,45],.hall [2,9,10,43,44,45],.hall [3,5,7,10,33,44],.hall [3,5,7,10,35],.hall [0,2,3,33,44],.hall [0,3,5,33,44],.hall [1,6,8,11,29],.hall [1,8,9,11,20,45],.hall [1,8,10,20,41],.hall [0,2,3,32,35,45],.hall [0,2,5,6,39],.hall [0,2,7,11,32],.hall [0,3,6,34,40],.hall [0,3,32,35,44,45],.hall [0,3,34,35,44,45],.hall [0,4,7,9,32],.hall [1,2,8,20,39],.hall [1,3,6,34,40],.hall [0,2,32,35,44,45],.hall [0,3,28,35,37,44],.hall [1,2,5,42,45],.hall [0,2,3,4,28,38],.hall [0,2,3,35,44],.hall [0,6,7,9,27],.hall [1,2,3,38,44,45],.hall [1,2,38,44,45,46],.hall [1,5,8,10,11,46],.hall [1,6,8,9,27],.hall [1,6,8,10,28],.hall [0,3,4,31,36,44],.hall [0,3,6,31,37],.hall [0,3,7,9,31],.hall [0,3,31,35,44],.hall [0,5,7,26,36],.hall [0,2,3,6,37],.hall [0,2,3,33,35],.hall [0,2,6,33,35,37],.hall [0,2,6,33,36,38],.hall [0,2,6,31,37],.hall [0,3,4,35,36],.hall [0,3,4,35,46],.hall [0,3,4,36,46],.hall [0,3,35,36,46],.hall [1,3,5,6,35],.hall [1,3,5,37,44],.hall [1,3,6,31,37],.hall [0,2,7,10,31],.hall [0,3,4,31,43],.hall [1,3,4,37,43],.hall [1,3,6,8,35,37,42],.hall [1,4,6,36,42],.hall [0,2,4,33,34,44],.hall [0,7,9,33,35,44],.hall [1,2,5,8,33,37,42],.hall [0,2,6,33,39],.hall [1,2,3,38,43],.hall [1,2,6,33,38,39],.hall [1,2,6,33,39],.hall [1,2,8,10,39,41],.hall [0,2,6,32,38],.hall [1,2,6,32,38],.hall [1,2,38,39,44,46],.hall [1,6,8,10,20,35],.hall [0,2,4,33,36],.hall [0,2,4,33,45],.hall [0,2,4,36,45],.hall [0,4,33,36,45],.hall [1,2,4,6,34,37],.hall [1,2,4,39,45],.hall [1,2,37,39,41],.hall [1,4,5,39,45],.hall [0,4,6,36,42],.hall [0,7,11,26,36],.hall [1,5,8,9,39],.hall [1,5,8,10,37,39],.hall [1,8,9,10,37],.hall [0,3,34,35,46],.hall [0,4,5,35,46],.hall [1,2,3,6,10,38,44],.hall [1,2,9,10,39,44],.hall [0,3,7,11,34],.hall [0,5,6,33,39],.hall [0,6,7,11,33,34,36],.hall [1,4,8,10,40],.hall [1,5,6,33,39],.hall [0,3,6,33,35,37],.hall [0,3,6,35,41],.hall [0,7,10,11,24],.hall [0,5,6,7,10,31,36],.hall [1,2,6,31,37],.hall [0,2,4,34,43],.hall [1,8,9,11,26,39],.hall [0,5,33,36,45],.hall [1,2,4,37,40],.hall [1,2,9,20,37,44],.hall [1,3,8,11,40],.hall [1,3,8,20,37,44],.hall [0,5,7,9,10,44],.hall [0,5,6,7,32,33,35],.hall [1,8,9,10,24,38],.hall [1,8,9,10,39,41],.hall [2,6,7,9,33,39],.hall [2,6,32,33,38,39],.hall [0,4,6,32,38],.hall [0,5,6,35,41],.hall [1,4,8,9,38],.hall [1,4,8,10,38,39,46],.hall [0,5,35,36,46],.hall [1,2,37,38,43],.hall [0,4,32,34,43],.hall [1,8,9,10,20,44],.hall [1,8,9,10,39,44],.hall [1,8,9,20,39],.hall [1,8,10,20,39,44],.hall [1,8,11,20,42],.hall [0,7,9,11,33,36],.hall [2,6,8,9,33,39],.hall [0,3,5,36,46],.hall [0,3,28,33,37,43,46],.hall [0,7,10,11,33,36,43],.hall [1,2,37,39,43,46]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk6 : checkAxList db 1200 axChunk6 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk7 : List AxTag := [.hall [1,3,5,37,39],.hall [1,2,4,40,43],.hall [1,3,5,39,44],.hall [1,2,6,8,28,39,43],.hall [1,4,6,28,40],.hall [1,5,8,10,26,40],.hall [1,8,10,26,39,40,43],.hall [2,4,7,9,26,33],.hall [0,3,5,34,46],.hall [0,3,6,29,34],.hall [0,7,11,29,33,34,46],.hall [1,3,5,10,20],.hall [1,2,6,8,30,39],.hall [1,2,6,30,39],.hall [2,4,9,24,43],.hall [3,5,8,10,30,44,46],.hall [3,5,10,24,46],.hall [0,5,6,7,29,33,35],.hall [1,4,5,39,44,46],.hall [1,6,8,19,29],.hall [2,7,9,10,33,44],.hall [0,5,7,11,26],.hall [2,7,9,11,26,33],.hall [2,8,9,11,38],.hall [2,8,9,26,38,39],.hall [2,9,10,11,43],.hall [0,2,3,4,9,24],.hall [0,3,4,7,24],.hall [0,3,7,24,35,46],.hall [0,4,7,24,36,46],.hall [1,5,6,8,10,35],.hall [1,5,6,8,10,36,39],.hall [1,4,5,6,36],.hall [1,5,6,35,41],.hall [0,4,7,24,35,36],.hall [0,7,9,10,33,35],.hall [1,2,6,8,38,39,44],.hall [0,2,4,6,38],.hall [0,2,4,36,43,44],.hall [0,3,10,28,35,43,44],.hall [0,3,35,36,43,44],.hall [0,7,9,10,35,44],.hall [0,2,4,6,36,39],.hall [1,2,38,39,43,44],.hall [1,5,8,11,26],.hall [1,4,5,8,26],.hall [1,4,8,26,38,39],.hall [1,5,8,10,41],.hall [2,3,9,11,43],.hall [1,3,4,8,24],.hall [1,3,4,37,38],.hall [1,8,9,24,37,38],.hall [0,7,10,11,35,36],.hall [1,5,8,9,26,38],.hall [2,5,7,9,26,33],.hall [2,5,7,9,33],.hall [0,3,31,33,35],.hall [0,4,5,33,45],.hall [0,5,33,35,45,46],.hall [0,7,9,31,33,35],.hall [0,31,33,35,45,46],.hall [1,2,5,6,33],.hall [0,3,7,9,33,35],.hall [0,3,7,11,26,35],.hall [0,7,9,11,26,33],.hall [1,2,5,41,44],.hall [1,2,6,29,38],.hall [1,2,8,10,41,44],.hall [1,2,8,24,37,42,44],.hall [1,2,37,39,44],.hall [1,5,8,10,39,44],.hall [1,8,10,11,24],.hall [1,2,5,37,44],.hall [1,3,4,38,44,46],.hall [2,5,33,35,44],.hall [2,8,9,10,37],.hall [2,8,9,19,38],.hall [0,3,4,6,10,19],.hall [1,3,6,33,37,41],.hall [1,3,37,41,43,45],.hall [0,3,4,29,37,43],.hall [0,3,10,26,35,43,44],.hall [0,3,10,35,37,43,44],.hall [0,6,7,9,20,33],.hall [1,2,4,11,29,33,46],.hall [0,5,6,29,33,36],.hall [0,5,6,29,36],.hall [0,5,33,36,44,46],.hall [1,5,6,8,29,37,39],.hall [1,5,6,29,36],.hall [1,5,8,11,29,36],.hall [0,4,7,9,33,45],.hall [0,4,7,29,33,35,45],.hall [0,2,5,9,32,45],.hall [0,2,5,32,45],.hall [0,4,5,7,26],.hall [0,4,6,7,28,32,35],.hall [0,4,7,26,32,45],.hall [1,2,5,38,45],.hall [1,4,6,32,38],.hall [1,5,6,8,11,38,41],.hall [1,6,8,11,38,41,45],.hall [2,5,8,9,10,44],.hall [2,5,8,9,35,44,45],.hall [2,5,8,9,38,45],.hall [2,5,9,10,44],.hall [2,5,9,32,38,44,45],.hall [0,3,4,32,35,45],.hall [0,5,6,28,35],.hall [0,7,9,10,28,32,35],.hall [1,3,4,38,41,44],.hall [1,3,8,28,38,41,44],.hall [1,5,6,28,41],.hall [2,5,9,26,45],.hall [2,9,26,32,38,44,45],.hall [0,4,5,7,29,34,45],.hall [1,4,5,11,20],.hall [0,5,7,9,11,45],.hall [0,5,7,9,35,44],.hall [2,8,9,10,39,44],.hall [1,3,5,40,44,45],.hall [1,3,37,40,44,45],.hall [1,8,10,11,40],.hall [1,8,10,20,37,40,45],.hall [2,9,20,33,37,44,45],.hall [2,9,33,34,37,44,45],.hall [0,3,4,33,36,44],.hall [0,7,9,11,24,36,44],.hall [1,2,5,27,33],.hall [1,3,4,6,33,37,42],.hall [1,3,4,42,46],.hall [1,3,5,42,46],.hall [1,3,6,27,37],.hall [0,4,11,24,36,46],.hall [1,3,4,37,42,44],.hall [1,3,10,33,37,42,44],.hall [2,8,9,24,27,37,44],.hall [2,9,11,24,27,36,44],.hall [2,3,10,24,43],.hall [3,9,10,24,43],.hall [4,5,6,7,24,36,46],.hall [3,5,8,10,41],.hall [4,7,11,24,34],.hall [4,9,11,24,44,45],.hall [5,6,7,8,11,36],.hall [5,7,8,9,10,11,24],.hall [5,7,8,9,10,11,44],.hall [1,3,4,37,42,45],.hall [1,5,6,36,42],.hall [1,6,8,10,19,37,42],.hall [2,5,6,8,9,35,44],.hall [1,2,6,28,37],.hall [0,2,3,28,37],.hall [0,6,7,28,33,36,38],.hall [0,7,10,11,36,46],.hall [1,4,6,28,37,38],.hall [1,5,6,8,9,33],.hall [1,5,6,8,26,36],.hall [0,3,4,10,28,38,44],.hall [1,3,4,8,26,28,38],.hall [2,3,4,44,46],.hall [2,3,37,38,44,46],.hall [3,4,8,10,26,28,44],.hall [3,4,10,26,46],.hall [0,3,4,10,28,43,44],.hall [0,3,10,28,37,43,44],.hall [1,2,6,33,37,44],.hall [1,3,5,28,33,44],.hall [1,3,28,33,37,44],.hall [1,4,8,26,42],.hall [1,5,8,26,42],.hall [0,4,6,30,36],.hall [1,2,4,37,44,45],.hall [1,3,37,41,44],.hall [2,4,7,11,32],.hall [0,2,4,11,29,33,37],.hall [0,2,4,29,38],.hall [1,4,26,29,33,38,46],.hall [1,6,8,9,37,38,44],.hall [2,7,9,10,11,26,44],.hall [2,9,10,11,26,44],.hall [4,8,11,26,29,38,46],.hall [0,6,7,26,29,33,35],.hall [0,7,10,11,26,35],.hall [0,7,10,11,35,46],.hall [1,8,9,11,38],.hall [1,5,6,33,35,37],.hall [1,8,9,19,38],.hall [3,8,10,11,19],.hall [5,6,7,8,9,19,36],.hall [0,6,7,11,30,36],.hall [1,3,5,8,26,35,37],.hall [1,6,8,9,30,37,38],.hall [1,8,9,26,30,37,38],.hall [0,3,4,7,9,43],.hall [0,5,7,30,35,36,44],.hall [1,8,10,11,26,38,44],.hall [1,8,10,11,37,38],.hall [0,3,4,31,44,46],.hall [2,6,9,11,37,38,45]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk7 : checkAxList db 1400 axChunk7 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk8 : List AxTag := [.hall [3,4,5,10,26],.hall [1,4,6,11,26,36],.hall [1,8,11,26,38,39],.hall [2,5,8,9,39],.hall [2,5,9,38,39,43,44],.hall [0,2,4,6,37,43],.hall [0,7,10,26,34,35],.hall [1,2,4,37,43],.hall [2,6,8,9,31,37],.hall [1,2,4,8,26,39],.hall [1,2,6,8,26,37,39],.hall [1,3,5,28,36,46],.hall [1,4,8,10,26,28,37],.hall [1,5,8,10,26,28,37],.hall [1,5,8,10,26,46],.hall [0,5,6,7,28,31,36],.hall [1,2,37,39,45,46],.hall [2,5,6,36,39,45],.hall [0,2,5,31,44],.hall [0,3,5,31,44],.hall [1,8,11,26,42],.hall [2,5,9,11,45],.hall [0,2,6,30,31,41],.hall [0,3,4,6,36,41],.hall [0,3,10,11,31,43],.hall [0,6,7,30,31,36,41],.hall [0,3,5,7,30,31,36],.hall [0,3,6,7,30,31,36],.hall [0,7,9,11,31,43],.hall [1,3,6,30,41],.hall [1,6,8,10,30,41],.hall [0,2,5,7,30,31,36],.hall [0,2,5,30,39],.hall [0,6,7,30,31,36,39],.hall [1,6,8,9,30,37,39],.hall [1,6,8,9,30,39],.hall [1,3,6,30,37,39],.hall [3,4,11,26,46],.hall [0,3,7,30,31,36,44],.hall [1,2,5,9,30,44,45],.hall [1,2,37,40,44,45],.hall [1,3,5,8,26,30,44],.hall [1,5,8,9,26,30,44],.hall [1,2,6,8,11,37,42],.hall [1,5,8,11,42],.hall [0,3,7,9,28,37],.hall [0,6,7,11,28,34],.hall [0,7,11,28,34,36,44],.hall [0,3,5,7,30,36,44],.hall [0,3,5,30,37,44],.hall [0,3,7,30,34,36,44],.hall [1,2,6,8,37,39,43],.hall [2,8,9,37,39,44],.hall [3,5,7,8,10,30],.hall [0,7,9,11,26,45],.hall [0,7,11,26,34,35],.hall [0,3,4,10,26,35],.hall [0,3,4,26,35,40,45],.hall [0,4,7,10,26,35],.hall [0,7,9,26,33,45],.hall [1,2,6,28,33,44],.hall [1,2,6,28,38,40],.hall [1,5,6,33,35,44],.hall [1,6,8,28,38,40,44],.hall [0,6,7,11,28,33,35],.hall [1,6,8,9,26,37,38],.hall [1,6,8,9,28,37],.hall [1,8,9,26,37,38,46],.hall [1,8,9,26,38,45],.hall [2,3,4,45,46],.hall [0,2,10,11,35,37,45],.hall [0,6,28,33,35,37],.hall [2,7,9,11,33,45],.hall [1,4,5,38,45],.hall [1,6,8,28,37,38,46],.hall [2,9,10,11,37,38],.hall [2,9,11,26,45],.hall [4,8,11,26,38,45],.hall [6,7,8,9,11,38],.hall [7,8,9,10,11,26,38],.hall [8,9,10,11,26,38,45],.hall [0,2,6,7,28,33,34],.hall [1,4,6,11,34,40],.hall [1,6,28,34,40],.hall [0,3,7,26,28,33,35],.hall [0,6,7,26,28,33,35],.hall [1,5,8,35,37,42,45],.hall [0,7,10,26,28,33,35],.hall [1,3,5,37,42,45],.hall [3,7,8,10,28],.hall [0,4,6,28,34],.hall [0,5,6,7,28,33,34],.hall [0,5,7,10,26,34],.hall [0,7,10,26,28,33,34],.hall [0,2,9,11,33,45],.hall [0,7,9,11,33,45],.hall [2,8,9,11,39,45],.hall [0,7,9,11,36,45],.hall [0,2,7,10,35,44],.hall [2,7,9,10,35,44],.hall [3,5,8,10,37,44],.hall [5,7,8,9,10,26,44],.hall [5,7,9,10,26,35,44],.hall [5,7,9,10,26,35,45],.hall [0,3,7,9,33,44],.hall [0,3,28,33,37,44],.hall [2,5,9,33,37,44,45],.hall [3,5,7,10,26,28,44],.hall [3,5,9,10,44],.hall [0,3,4,11,37,43,46],.hall [3,4,37,39,43,46],.hall [3,9,10,11,43],.hall [0,5,6,7,28,33,36],.hall [1,8,10,11,26,46],.hall [0,2,6,7,11,28,33],.hall [1,4,5,40,44,45],.hall [1,4,38,40,44,45],.hall [1,6,8,9,28,38,40],.hall [1,8,10,28,38,40,44],.hall [2,7,9,10,11,28,33],.hall [3,4,11,26,44,45],.hall [3,4,26,35,40,44,45],.hall [3,7,10,11,28,40],.hall [0,2,4,6,11,33,34],.hall [0,7,11,26,33,34,44],.hall [1,8,9,10,28,39,40],.hall [3,7,9,10,26,34,44],.hall [0,4,6,34,40],.hall [0,6,28,34,40],.hall [0,7,9,10,28,33,34],.hall [3,8,10,28,34,40],.hall [0,5,7,10,33,44],.hall [1,5,8,11,39,45],.hall [4,9,11,26,45],.hall [0,2,31,33,35],.hall [0,5,7,11,33,45],.hall [0,7,10,31,33,35],.hall [1,3,5,8,9,44],.hall [1,3,8,19,40],.hall [2,4,11,19,42,45],.hall [1,3,4,10,19],.hall [1,4,6,30,42],.hall [1,6,8,19,30,42],.hall [2,3,7,10,31],.hall [1,6,8,10,19,30,37],.hall [1,5,8,19,30,37,46],.hall [1,8,10,19,37,43],.hall [0,2,5,7,30,36,44],.hall [0,2,7,11,31,36,44],.hall [0,6,7,19,30,36],.hall [1,3,5,10,30,44,46],.hall [0,2,9,11,33,37,43],.hall [0,6,7,9,30,33],.hall [0,6,30,33,35,37],.hall [1,5,8,10,19,46],.hall [1,6,8,19,30,37,46],.hall [2,5,8,9,30,33],.hall [2,5,33,35,43,45],.hall [3,7,10,11,35,46],.hall [0,2,33,35,43,45],.hall [0,6,7,10,30,35],.hall [1,3,5,8,30,37,46],.hall [1,5,8,9,33,37,46],.hall [3,5,7,11,35,36],.hall [0,2,6,30,33],.hall [0,7,9,10,11,19,33],.hall [1,3,5,40,43,44],.hall [2,33,35,43,44,45],.hall [0,2,31,33,44],.hall [0,31,33,35,44],.hall [0,6,7,10,31,36,44],.hall [1,5,8,9,11,45],.hall [1,5,8,9,37,41],.hall [2,5,7,9,31,44],.hall [3,8,10,11,26,41],.hall [1,3,6,35,41],.hall [1,5,8,9,24,38,41],.hall [1,8,9,10,41,44],.hall [1,8,9,24,38,41,44],.hall [4,5,8,11,24,29,35],.hall [4,5,8,11,24,35,45],.hall [4,5,8,11,38,45],.hall [4,5,11,24,29,38,45],.hall [0,6,30,33,36,38],.hall [1,3,6,33,41,44],.hall [1,4,5,8,24,41],.hall [1,4,8,24,30,38,41],.hall [0,3,6,30,35],.hall [1,3,6,20,29,35,37],.hall [1,3,10,35,37,43,45],.hall [1,3,10,20,37,44],.hall [1,6,8,20,29,37,45],.hall [1,8,10,20,37,44],.hall [2,4,43,44,45],.hall [2,5,8,9,37,44],.hall [2,5,43,44,45],.hall [0,6,7,10,34,35,44],.hall [1,5,6,8,29,35,39],.hall [1,6,8,29,35,37,39],.hall [3,4,7,11,34]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk8 : checkAxList db 1600 axChunk8 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk9 : List AxTag := [.hall [1,4,5,9,20,45],.hall [0,3,6,7,34,35,44],.hall [0,5,7,9,11,20,44],.hall [0,5,7,11,20,29],.hall [1,4,8,26,30,38,44],.hall [0,3,34,35,43,44],.hall [0,5,7,11,30,35,44],.hall [0,5,30,35,39,44],.hall [1,8,9,26,38,39],.hall [4,7,8,10,11,26,30],.hall [1,2,4,8,24,37],.hall [2,9,11,24,44,45],.hall [3,5,7,10,30,34,44],.hall [3,7,10,24,34],.hall [1,2,3,8,11,43],.hall [1,6,8,20,30],.hall [0,3,6,7,30,33,34],.hall [0,4,7,9,26,33],.hall [0,5,7,26,30,33,34],.hall [1,6,8,10,30,37,42],.hall [2,4,9,26,43,44],.hall [2,4,26,33,42,43,44],.hall [2,4,37,42,43,44],.hall [2,9,33,37,42,43,44],.hall [0,3,4,7,29,31,35],.hall [0,3,4,29,31,38],.hall [0,3,6,7,29,31,35],.hall [1,8,10,11,20,38,44],.hall [1,8,10,11,20,46],.hall [2,5,8,9,20],.hall [2,8,9,10,20,44],.hall [0,3,4,29,40],.hall [1,4,29,35,37,40,45],.hall [1,5,6,8,26,29],.hall [1,6,8,10,29,40],.hall [0,7,9,11,29,31,46],.hall [0,7,9,11,31,36,44],.hall [0,7,9,11,31,36,46],.hall [0,7,11,29,31,36,46],.hall [1,2,8,26,29,37,39],.hall [0,3,5,6,31,39],.hall [0,5,6,7,9,31,36],.hall [1,3,4,10,20,46],.hall [2,31,36,39,43,44,46],.hall [0,6,7,9,29,31,34],.hall [1,2,4,29,31,34],.hall [3,4,7,10,34],.hall [3,4,44,45,46],.hall [3,5,44,45,46],.hall [3,31,34,44,45,46],.hall [1,8,10,11,26,41],.hall [4,7,11,26,36],.hall [4,11,26,32,36,45],.hall [0,4,7,29,33,34,46],.hall [1,5,11,20,29,39,46],.hall [2,3,33,34,43,44],.hall [0,4,5,33,34,43],.hall [1,8,11,20,29,39,46],.hall [3,5,43,44,46],.hall [3,8,9,10,20,44],.hall [3,9,10,43,44,46],.hall [0,2,7,10,26,33,34],.hall [1,8,9,11,29,37,39],.hall [0,3,5,30,39,44],.hall [0,3,10,28,30,34,44],.hall [0,4,6,7,30,34,45],.hall [0,7,10,28,30,34,44],.hall [2,9,11,43,44,45],.hall [3,5,10,26,43,44],.hall [0,3,9,10,34,43],.hall [0,4,6,7,30,33,34],.hall [0,6,7,10,30,33,34],.hall [2,6,9,11,33,39,43],.hall [2,8,9,11,26,39],.hall [2,9,26,33,39,43,44],.hall [3,9,10,34,40,43,44],.hall [4,6,7,11,34,40],.hall [0,5,9,10,30,33,37],.hall [0,7,10,26,30,33,34],.hall [1,3,5,28,30],.hall [2,4,43,45,46],.hall [2,7,9,26,33,45],.hall [0,3,5,28,30],.hall [3,4,43,45,46],.hall [3,5,8,10,28,37,46],.hall [3,5,10,11,46],.hall [3,5,10,28,37,43,46],.hall [1,3,5,30,33,37],.hall [2,8,9,11,37,43],.hall [3,5,10,26,46],.hall [3,8,9,10,37],.hall [0,7,9,26,32,33],.hall [1,2,4,29,31,43],.hall [1,2,9,20,43,44,45],.hall [1,3,4,29,31,43],.hall [2,5,7,9,20,44,45],.hall [3,4,11,29,31,36,43],.hall [0,2,6,7,31,36,44],.hall [1,2,4,29,36,45],.hall [1,3,6,8,29,37,41],.hall [1,3,8,26,29,37,41],.hall [3,6,8,10,31,37],.hall [6,7,8,9,10,31],.hall [1,3,6,30,37,44],.hall [1,5,8,9,19,30,44],.hall [1,6,8,19,30,37,44],.hall [2,5,7,9,30,44,45],.hall [2,7,9,30,31,37,45],.hall [2,7,9,30,31,44,45],.hall [2,7,9,31,37,44,45],.hall [2,9,30,31,37,44,45],.hall [0,7,10,11,31,36,44],.hall [1,6,8,20,29,37,46],.hall [1,8,20,29,37,45,46],.hall [2,7,9,11,31,44,45],.hall [3,4,8,10,31,37,46],.hall [4,8,9,10,11,31,46],.hall [0,2,6,28,31],.hall [2,6,7,9,31,33,45],.hall [2,7,9,31,33,44],.hall [0,2,31,33,45,46],.hall [0,5,6,7,11,42],.hall [1,2,4,6,19,31,45],.hall [1,5,8,28,33,42,44],.hall [3,5,8,10,11,42],.hall [3,5,8,10,28,35],.hall [0,4,5,11,19,30],.hall [0,4,5,11,30,35,45],.hall [0,4,5,19,30,35,45],.hall [2,3,7,9,33,44],.hall [3,5,33,35,44],.hall [3,7,10,35,40,43,44],.hall [1,2,8,30,38,44,46],.hall [1,2,9,19,37,43],.hall [1,8,9,19,37,43],.hall [0,6,30,31,35,39],.hall [1,3,5,8,30,39,46],.hall [0,7,10,31,35,44],.hall [0,7,11,29,31,35,45],.hall [1,3,5,9,20,44],.hall [1,5,6,29,42],.hall [1,6,8,20,29,42],.hall [3,5,6,7,20,35],.hall [1,6,8,9,20,38,44],.hall [2,5,44,45,46],.hall [0,6,7,20,29,33,35],.hall [0,4,6,11,26,33,38],.hall [0,6,7,11,26,30],.hall [0,7,10,26,30,33,35],.hall [1,4,38,40,43],.hall [2,7,9,33,35,44],.hall [3,7,9,10,35,44],.hall [4,5,8,10,26,40],.hall [2,3,38,41,44,45],.hall [3,8,9,10,41,44],.hall [3,8,10,28,35,41],.hall [0,2,5,6,7,35,45],.hall [7,8,9,10,11,26,44],.hall [0,3,4,28,37,43],.hall [1,5,8,10,28,30],.hall [2,9,26,43,44,45],.hall [5,7,8,9,10,11,26],.hall [5,7,8,9,10,26,30],.hall [5,7,8,10,28,30],.hall [5,7,8,26,30,36],.hall [5,7,9,10,26,30,44],.hall [5,7,11,26,36],.hall [1,3,5,10,30,37,46],.hall [3,5,7,10,30,44,46],.hall [6,7,8,10,11,24],.hall [0,4,11,24,29,30,45],.hall [1,2,6,8,29,33,37],.hall [1,5,8,10,37,44],.hall [1,6,8,29,30,33,37],.hall [3,6,7,9,10,37],.hall [0,2,9,24,33,38,44],.hall [0,4,7,24,29,33,35],.hall [0,6,7,9,10,24,35],.hall [0,6,7,24,29,33,35],.hall [1,4,5,29,33,45],.hall [1,4,11,29,38,41,45],.hall [1,4,29,33,38,45],.hall [1,5,8,11,30,38,41],.hall [0,2,3,6,10,41,44],.hall [0,6,7,24,30,33,36],.hall [1,4,5,11,30,38,46],.hall [1,4,5,38,39],.hall [1,4,6,30,38,39],.hall [1,5,8,11,30,38,44],.hall [1,5,8,11,30,39,44],.hall [1,5,8,11,38,39],.hall [0,3,10,24,35,46],.hall [4,9,11,24,38,44,46],.hall [5,7,8,9,10,11,33],.hall [3,5,10,24,35,36],.hall [0,7,9,11,24,33,44],.hall [8,10,11,24,40],.hall [9,10,11,24,44,45],.hall [0,6,29,33,36,39],.hall [1,6,8,29,37,39,46]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk9 : checkAxList db 1800 axChunk9 = true := by decide +kernel

set_option maxRecDepth 4000 in
def axChunk10 : List AxTag := [.hall [3,5,7,10,36,46],.hall [5,6,7,8,9,33],.hall [5,6,8,9,33,39],.hall [1,3,4,24,29,41,45],.hall [1,24,29,39,41,43,45],.hall [4,5,7,11,24,35],.hall [4,5,7,11,36],.hall [0,5,7,9,30,35,45],.hall [1,4,11,30,38,41,45],.hall [2,8,9,10,24,38],.hall [2,9,24,32,38,44,45],.hall [2,4,11,24,43],.hall [2,9,10,11,24],.hall [5,6,7,8,27,33],.hall [3,5,8,10,24,42],.hall [3,5,8,10,37,42,43],.hall [3,5,10,24,30,42,44],.hall [2,3,43,44,46],.hall [3,4,43,44,46],.hall [3,10,24,43,44,46],.hall [4,5,7,9,11,33],.hall [1,4,5,9,11,45],.hall [2,3,6,10,24,37,44],.hall [2,3,6,33,37,44],.hall [3,9,10,24,44,46],.hall [4,5,11,24,46],.hall [4,5,8,9,11,45],.hall [2,4,8,9,39,45],.hall [4,5,7,11,24,30,45],.hall [4,5,8,11,39,45],.hall [4,5,11,24,43,45],.hall [4,7,8,11,29],.hall [1,5,8,19,39,45],.hall [2,7,8,9,10,19,45],.hall [2,8,9,11,19],.hall [2,8,9,19,39,45],.hall [0,3,6,7,11,35,43],.hall [0,7,9,26,33,35,43],.hall [2,5,9,33,38,43,44],.hall [0,5,6,27,33],.hall [2,9,27,33,37,42,44],.hall [0,7,9,11,33,34,44],.hall [4,8,9,11,29,33,43],.hall [4,8,11,20,29,33,46],.hall [0,5,7,11,30,33,34],.hall [0,6,7,9,11,33,34],.hall [0,6,7,11,30,33,34],.hall [1,4,6,8,30,39,40],.hall [1,4,8,26,30,39,40],.hall [3,5,7,10,26,34],.hall [3,7,10,26,34,43,44],.hall [3,10,26,34,40,43,44],.hall [4,6,8,11,34,40],.hall [0,7,10,29,31,35,45],.hall [4,5,44,45,46],.hall [4,8,11,29,38,45,46],.hall [7,8,9,10,11,20,45],.hall [0,3,7,28,31,44,46],.hall [0,6,7,9,11,31,33],.hall [0,7,9,11,31,33,46],.hall [1,5,8,10,28,42,44],.hall [3,4,11,19,42,46],.hall [5,8,10,28,42,44,46],.hall [5,8,28,33,42,44,46],.hall [5,31,33,44,45,46],.hall [7,8,10,11,19,28],.hall [1,8,10,19,40],.hall [1,2,5,6,8,44,45],.hall [5,33,36,44,45,46],.hall [8,9,10,11,19,37],.hall [0,6,7,30,33,35,46],.hall [2,6,7,8,30,33],.hall [4,5,10,11,46],.hall [4,9,10,11,43],.hall [4,9,11,19,38]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem axOk10 : checkAxList db 2000 axChunk10 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem all_ax_sound (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hT3 : ∀ t ∈ T, t.card = 3)
    (hdeg : ∀ a : Fin 7, (Pset.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5)
    (htri : G.CliqueFree 3)
    (hapart : ∀ i j, G.Adj i j → Disjoint (L i) (L j))
    (hhall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (hmin : ∀ g : Fin 12, codeT T ≤ codeT (mapT g T)) :
    ∀ j < 2075, ClauseSat (evalVar T G L hcover) (oget [] db j) := by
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
  by_cases h7 : j < 1600
  · exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk7 1400 axOk7 j (by omega) h7
  by_cases h8 : j < 1800
  · exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk8 1600 axOk8 j (by omega) h8
  by_cases h9 : j < 2000
  · exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk9 1800 axOk9 j (by omega) h9
  exact checkAxList_sound T G L hT3 hdeg htri hapart hhall hcover hmin db axChunk10 2000 axOk10 j (by omega) hj

set_option maxRecDepth 4000 in
def learnChunk0 : List (List Nat) := [[586,588,869],[2075,862,863,593],[2076,869,723,600],[2077,598,599,595,1027],[1187,135,117,181,1219],[1179,1585,1808,45,47,1351],[1197,1179,1183,372,374,373,1851,2078,862,863,602,2079,2080,43,1180,55,1423,1424,57,61,1351],[1179,1585,1354,45,44,1230],[1179,1183,1851,861,862,864,2079,747,2082,43,1180,55,1423,1475,57,56,1230],[1179,1230,44,1522,226,228,1359,1704,129,259,1361,2041,244,153,1296],[1179,1187,1230,44,1522,135,2084,1221,127,129,1359],[1183,1179,67,40,1185],[1179,1230,44,2086,169,171,1359],[1179,1187,150,49,181,117,1230,44,1522,164,2086,2085,1189,2087,1218,127,129,1359],[1215,1181,226],[1187,1183,1179,135,45,1186,1522,77,44,2089,67,69,40,1374],[1179,1187,2090,1230,44,1354,43,117,2088,1469],[1179,1183,371,2083,1851,617,608,615,1020,1021,750,2090,1230,44,1354,43,2091,1180,55,56,1475],[1197,371,2083,2092,870,866,868,747,751,520,580],[1217,263,265,1248],[1183,1179,44,84,86,42,1447],[1218,1222,167],[1179,1183,1187,1851,181,117,1230,2095,44,2086,135,190,1966,1248,193,141,1189,2094,77,1186,2096,127,129,1359],[1187,140,141,1248],[1187,1230,2095,2098,117,2097,1220],[1183,1230,2099,1180,55,56,1475],[1183,1179,77,44,2095,2086,2094,1217,1215,2073,224,264,227,266,1541],[1179,40,42,66,1222],[1179,2102,40,1218,52,1214,2096],[1187,1183,1179,1851,135,2100,45,1186,77,2101,2089,67,40,1890,2102,2098,1217,1222,263,236,1248],[1187,1179,1183,1851,135,2104,1354,44,1230,45,1186,77,2089,67,2102,1890,2094,1217,2073,263,264,266,1248,1541,236],[1187,1197,1179,1183,1178,2081,1851,371,135,2083,2093,865,867,23,521,520,2105,43,1354,44,1230,45,1186,77,2089,67,68,1890],[1216,2098,224,1223],[1187,1179,117,44,2086,135,226,2107,86,42,1220,1223,190,224,1282],[1216,1214,167],[1187,1179,1230,44,2086,135,181,2108,1215,1224,2087,1425,56,2109,42,76,1223],[1183,1230,2110,1180,55,56,1475],[1187,1183,1179,135,2111,45,1186,1620,77,47,1606,44,2086,1215,2107,84,87,42,1644],[1336,1220,1363,189],[1179,42,2098],[1179,1187,39,117,1180],[1183,1179,1182,77,41,1186,1569,162,47,1464],[1216,1248,236,1711,1890,237,235,1644],[1179,1183,45,84,87,1644],[1179,2115,2112,2114,2113,1220,2116,45,1620,47,1606,44,2086,2118,1216,2117,167,190,1218,1180,128,56,1188],[1179,2119,1354,44,1230,1606,45,47,1620],[1197,23,721,519,521,2120],[2121,725,718,28],[722,617,614,1011],[1197,2081,23,2123,519,521,1013,1014,617],[726,717,607],[1179,1187,1230,44,2086,127,129,1359],[226,1282,263],[1179,1183,2115,1230,44,1522,2086,162,1464,47,2126,1185,1221,1218,227,167,1362,1216,79,84,86,1445,2127,1182],[1187,1181,1216,127,167,1218],[1183,1179,45,67,69,40,1374],[1179,1183,2115,2114,136,2113,1220,2128,45,1186,77,2130,1215,227,228,1890],[1179,1183,1187,2081,2115,2122,2124,2125,28,719,617,614,1733,2131,1354,1184,44,55,1230,1180,2130,1181,127,169,1218],[1197,1179,23,721,1354,521,44,1230,1606,45,47,1620],[2133,725,718,28],[1179,2081,2132,43,2134,2124,2125,28,719,1354,617,44,1733,1230,78,45,2090,2130,1245,1215,137,228,1186,1890,227],[1197,573,721,522],[167,179,224,1224],[1179,1230,44,2095,2086,1216,2137,1203,237,1711,1359,236,234,1248],[1179,44,2095,2086,1216,2137,1203,193,1425,1423,192,191,1447],[1187,127,1222,2137,234,1203,87,193,1238,1425,192],[1179,2115,2114,2113,1220,2138,45,2139,1606,47,1602,107,2140,1181,40,2086,2102,1222,158,1360,1435,233,154,1775],[1197,1179,1183,2115,871,873,2136,36,517,2141,1585,1184,45,55,1230,2138,2095,1214],[1187,2096,179,127,1203,1359,237],[1183,55,56,1475],[1187,1179,2115,1219,2082,2114,2103,2095,1216,2144,1180,1214,2079,2096,179,2143,127,128,1203,45,1890,237,1186,1799,227],[1179,1187,1183,2082,2114,2115,509,722,2103,618,1733,136,1219,2145,1230,1181,45,127,1186,1218,77,166,1215],[1183,1179,2079,1182,77,79,41,1186,1219,2126,1218,166,169,1846],[1179,1183,1187,2086,1355,97,51,1180,190,2115,1216,2109,1248,1218,236,127,1890,1188,235,192,1305,237,1799,125,227,1186],[1179,1183,2115,2144,1180,2147,45,2079,44,2086,2082,2114,574,1220,754,1355,51,97,2148,84,86,87,1305],[1179,1197,1187,2082,2114,2115,44,2144,2086,1180,2079,2147,45,2149,522,2118,1216,2109,1218,127,128,1890,235,1644,237,1799,125,2107],[1179,1183,45,84,87,1444],[1197,1179,2115,2082,2114,2146,2150,1230,1606,45,47,1620,522,1220,1602,107,2151,2129,1360,40,189,1218,1333,52],[1010,1012,753],[1197,1178,2081,2106,377,2135,2142,2152,36,2153,610,611,1018],[717,719,720,511,508,1137],[1183,1179,44,77,79,41,1362],[1179,1183,2115,44,1522,45,2156,1182,2079,1180,55,1424,1184,61,2114,1464,2113,162],[1197,1179,1183,1178,2106,377,2135,2081,2115,2142,2154,872,2155,611,2157,1230,1606,45,47,1585,1602,2114,107,1220,2151,1360,189,1333,55,57,1423],[1179,43,1585,45,1230,44,2086,2095,1216,2126,1808,47,1655,163,1775,233,1360,1383,103,99,1379],[1179,1197,1178,2106,377,2135,2158,43,2082,2081,36,2159,517,873,1017,610],[1184,1219,170,183,1188],[1197,1179,1187,1178,2081,2106,377,2135,2158,43,1585,2082,45,2126,1230,44,2086,1185,2160,871,872,2156,613,611,1182,1215,1808,135,2079,226,227,1359,1362,1384,228,2161,119,121,1422,259,1930,224,237,1203],[578,1002,1005,742],[1197,519,520,1006],[2164,1002,1004,1005,2163,789],[190,169,167,1282],[1179,2115,44,2144,1354,1522,1180,2114,1220,190,1966,193,1425,192,2166,1218,128,129,1711],[1187,1183,2115,1851,135,1218,1221,166,226,1181,67,52,1890,1180,228,190,1189,1966,193],[1179,1187,40,127,1181],[1187,1179,2115,1851,135,884,732,616,2167,2169,1218,1221,2168,226,1220,1181,42,52,1214],[1002,1004,1005,743],[15,2171,614,615,1009],[2172,15,2165,2170],[1197,2162,376,1178,2081,15,2173,20,1002,1003,516]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk0 : checkLearnList db 2075 learnChunk0 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk1 : List (List Nat) := [[1183,55,2144,1475,2169,183,1218,166,171,1190],[1197,36,517,1006],[1197,1187,1183,1178,2162,376,1851,135,2081,15,2115,2174,2079,1219,1180,55,1423,57,1351,61,1424,2175,2176,879,880,611],[1183,67,68,1890],[1187,1183,1179,2079,2178,43,1354,44,2169,135,1184,1218,1219,55,182,2109,84,85,42,1445,2096,263,1455],[1187,1179,43,1585,45,1351,47,1851,135,1354,44,2169,2178,1181,226,1221,882,575,742,2179,118,119,1425],[1007,1008,618],[1187,1179,1197,43,1851,135,15,1354,44,2169,2178,1181,226,1221,2165,2080,2180,2181,522,740,741,1038],[1197,20,1002,1003,516],[1197,1179,1178,2081,2162,15,376,2177,43,2182,2183,2080,2176,879,880,611],[1187,1179,1183,1229,45,135,1186,77,1213,1180,181],[1179,1187,1183,1229,45,2115,135,1186,77,2185,2144,2169,2089,1218,52],[1197,16,380],[1197,721,852,521],[1183,1354,2086,136,1186,77,1215,227,228,1890],[227,228,1890],[1179,1183,2115,45,2189,44,2169,1218,77,2190,1215,69,52,1799,1180,169],[1179,45,2189,44,2191,1186,41,137,1245],[1183,1179,1229,45,2186,2192,1294,77,41,1186],[14,16,369],[1179,1187,1183,1230,45,135,2089,1186,77],[1179,2193,43,2082,718,2188],[1179,2178,43,1354,44,2195,1230,45,78,1245,1215,137,2190,1186],[1197,1179,2184,2194,14,1178,2193,43,2178,2082,1354,44,1230,45,2195,1851,2187,1606,47,1620,2196,2197,1733,628,724,722,1124],[1197,1178,2184,14,2198,18,34,850],[1179,44,2086,1522,2156,45,1182,1215,2087,181,228,1189],[1179,17,1228,2115,44,2144,1354,2086,1180,2114,1212,169,1310,128,2200,37,2095,2096,1214],[1179,17,367,2201,43,2178,2197,2082,1354,1733,22,25,44,514,513,699,2195,1132,1851],[1187,140,143,1966],[1220,2096],[1197,1187,1179,1228,17,2144,1180,44,2086,1212,169,1310,2200,1354,128,2115,2202,24,38,696,2095,1348,383,1851,181,2204,140,2203,1312,2189,47,1189,1850,220],[1197,2202,17,1228,2115,2144,1180,2205,2079,2147,1851,2192,383,1733,696,697,698,1125],[1179,1197,17,2202,2206,43,2178,2082,1354,44,2195,1851,383,695,696,38],[17,22,551,552,930,933,514],[17,15,368,2208,550,548,936,37,512],[17,15,368,2208,547,549,2209,510,702,511,1135],[703,704,705,637,940,515],[192,2166],[1179,1220,42,141,1216,1603,235],[1197,2211,519],[2214,700,701,637],[1179,1228,2115,44,2144,1354,2086,1180,1212,169,1310,128,1185,170,1475,2213,2212],[1179,42,2118],[1351,2217,1216,1312,234],[1187,1179,1851,135,2218,47,1620,1569,2203,1223,1570,264],[1187,1179,1197,1851,135,2215,2216,43,2178,1354,44,2169,1181,226,2219,1221,521,2211],[1228,1180,2144],[1183,1184,1219,55,183,1325],[1187,1197,1179,2199,17,1178,2207,2210,381,382,1851,135,2220,2079,2221,43,2178,1354,1585,2080,44,45,2203,2169,1181,226,2219,1221,522,703,704,1222,640,234,1733,1966,78,237,1191,2222,39,118,1325],[1197,1178,2199,2223,14,19,35,850],[1179,45,2126],[1183,77,227,1215],[1179,2144,44,2095,500,1214,2096,2225,2189,1733,615,616,730],[1183,1888,1751,94],[1183,1203,265,1248,1961,84],[1179,2115,44,1354,2114,1220,1185,1218,170,1475,192,1464,47,2144,1211,189,1764,176,167,501,579,944,1889,174,1873,260,1400,1636,303,245,2228,1610,113],[942,749,580],[1179,2144,1180,2115,44,1354,2114,1220,190,2113,2086,363,45,2225,162,1185,1218,2226,169,170,2087,1359,1475,192,2230,1203,2229,179,1192],[1185,1218,167,170,166,1475,1189,192,193,171,1885],[1179,44,1354,2114,2086,2115,363,362,501,1220,2231,579,944,2232,2189,2073,79,1215,2233,128,125,1890,1186,2226],[2114,136,1223,265,1708,1248,228,76,1215],[2073,1192,183],[190,167,192,2235],[1179,2114,1180,44,2086,878,616,2236,136,1223,265,2237,1214,86,76,1215,228,224,1708],[615,750,993],[1179,2144,1180,44,2086,1354,2115,45,2225,1185,1218,2226,170,2087,1475,2238],[1187,1179,2086,1215,1620,47,2189,1354,2114,1211,1180,2115,1185,1218,2226,166,1186,1189,135,2087,1817,2217,138,231,1214,189,167,1764,1284,176,49,1257],[1179,1197,2115,362,44,2144,1354,2086,2114,2227,2234,523,2239,878,616,2240,2189,2073,79,1215,2241,128,125,1890,1186,2226],[1179,1230,45,2169,2115,1354,2086,1185,2189,2114,2226,1220,1186,2233,41,1215],[1183,2115,2169,1218,1230,1181,2195,169,2192,1180,2073,55,57,1475,1189,183],[1179,45,136,228,1186,1227,1190,264,265,266,1961,1248,87],[183,192,1189,1885,193],[2073,2246,1425,193,1203,1885,266],[1179,1183,1187,2115,2169,1218,2244,52,1180,67,1890,1230,69,45,1220,190,167,2247,2192,228,2245,135,1227,1186,264,265,1352],[1183,1179,1187,2115,2169,1218,1230,363,362,500,501,2231,579,944,2244,67,69,52,1890,2248,42,140,1214,1248,167,2247,228,265,1227],[1183,52,2086,67,2115,2102,2103,1214,2114,142,167,1184,1541,191],[265,136,1223],[2073,137,1186,1223,264,179,1644,1189,193],[1179,1187,45,2252,2192,265,135,1223],[1183,1197,2115,2169,1218,1230,2244,67,2086,52,1180,169,2250,523,2217,1210,1214,190,189,167,1248,1764,176,2253,2114,142,1184,191,1653,214,1425,193,1203,2229,134,262,2073,1741,285],[363,2242,2249,2254,615,614,994,992,943],[729,877,616],[190,167,192,2049,1708,299,198,1525],[1179,2115,44,2144,2156,2086,1522,1180,1215,45,2225,1182,1218,1185,181,226,2200,2087,170,1189,1475,1676,174,2257,1214,1226,86,265,224,1708],[2258,1733,1230,2192,2090],[2255,499,2256,615,614,2259],[167,2247],[1183,1179,43,84,85,42,1352],[166,1189,57,171,1214,2261],[1187,1179,1183,43,1354,44,1230,45,2178,2195,1181,2169,2197,1733,363,362,500,501,2231,944,2073,137,1186,77,2226,1215,1890,2262,1210,2263,1218,39,117,118,1214,1425,1475,193,189,116,191,182,1203,1444,1352,224,47,121,288,1407,1380,1634,286,248,254,1861,198,1408,51,97,1936],[1179,1187,1183,44,1230,45,1620,47,2217,1210,2073,137,1186,77,166,1189,57,1214,167,2252,193,189,140,116,142,1203,1818,264,262,198,147,1741,1346,285,269,1878,1700,286,95,280,1330],[1183,1179,43,1354,44,1230,45,2169,2197,1733,2178,363,2264,615,616,2073,731,137,944,1186,2217,77,2226,1215,2265,1218,39,1214,2252,116],[2260,2197,1733,2266,499,2256,615],[228,1708,265,299,1217,1726,174,1609,82,232,1863],[1609,1873,82,260,1863],[1179,1183,1187,45,2225,1218,169,1359,170,1475,2087,2226,501,499,600,731,1469,944,49,150,1851,2203,1351,181,1211,1220,47,190,167,189,192,1413,176,214,1650,1812,251,1964,84,2268,1215,2269,174,1868,2050,297,292,149,1651],[1179,1197,2115,44,2144,1354,2086,2189,1180,136,2225,1185,1218,170,1475,2270,869,386,2213,2212],[1966,87,1217,265,266,1376],[1187,140,190,1220],[1183,1179,1187,2115,2169,1218,2244,52,1180,2273,1230,69,67,1890,228,1190,45,2192,135,1186,77,600,731,1469,944,49,150,2272]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk1 : checkLearnList db 2175 learnChunk1 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk2 : List (List Nat) := [[2166,2212,266,1425,1203,193],[1183,1197,1179,501,499,2115,2271,1230,2169,2244,2192,1218,67,69,52,1890,1180,228,181,1190,2273,2274,869,386,2275,1226,1220,266,42,1238],[1179,1851,2115,1230,44,2144,79,2086,1180,1215,181,2273,226,1189,1966,1359,2087,237,193,1225],[1354,2086,2226,1890,1185,128],[1187,1179,1183,501,499,2115,2276,1733,2073,600,731,1469,944,49,150,1851,135,2277,45,1186,77,2278,44,2169,2244,1218,67,52,1890,1180,181,2273,169,1189,1966,193,87,1220,1210,1217,142,262,264,1376,1571,236,288,141,285,1634,1653,254],[1197,2279,598,599,998,999,386],[596,595,597,731,723,730,869,878,1139],[1197,1179,2224,1178,2267,2281,499,501,2280,43,2178,2197,1354,1733,44,600,599,2195,731,1851,944],[1179,2082,43,2115,44,2144,2189,1180,45,2147],[1179,2082,43,2115,2283,1230,2169,2192,1218,2195,2079,52,1180],[1179,2284,2082,43,2115,44,2144,2086,2278,1180,2147,45,1186,41,1215,125,1218,2233,166,1214,1189,86,87,171,1885,1203,224],[1183,55,57,1423],[1179,2082,43,2115,1230,2169,1218,2286,1180,2079,169,1181,2086,69,1799,65,166,1245,1219,137],[1179,2082,43,2287,2144,1180,2079,1851,2284,1733,498,497,495,362,2285,1144],[1197,1179,2224,1178,2282,495,497,498,2082,43,2284,2287,1733,2144,1180,2079,1851,2288,603,602,1142,731],[1179,1187,2115,44,2086,2156,1215,228,1188,56,1180,2273,1522,45,1182,226,1359,2225,1185,2226,135,192,2229,237,143,1708,1211,2113,288,189,290,162,1752,1764,1464,2046,2045,282,214,47,258,299,2048,1812,232,150,1247],[1179,44,2086,2156,1215,2115,228,1188,56,2290,1214,1220,42],[1179,1183,48,94,1406],[1187,1179,1183,44,2156,1522,45,1182,135,2086,2225,1185,2226,1362,193,1203,266,2115,1180,2273,181,1211,2113,189,262,162,1333,1764,1727,1464,103,218,47,2292,1369,198,2044,84,92,1405],[1179,2115,1180,2273,2156,44,1522,45,1182,181,193,2293,42,1210,1421,189,47,1333,1336,1764,103,162,218,2292,2044,1369,198],[1179,2156,44,1522,45,1182,2115,1180,181,1189,2294,1214,1220,42],[1179,1183,44,1522,45,2115,877,609,1874,2051,174,2291,2295,55,61,1184,1464,2114,162,2113],[607,608,989],[1183,1179,2115,2273,1230,2130,2090,45,1224,228,1188,192,214,2229,1878,1871,290,47,1370,136,1186,77,1245,271,1682,1876,153,205,1869,1401,48],[1183,1179,77,41,1186],[1179,1230,2090,45,2299,1245,2130,1215,228,1188,183,2115,1180,2273,1522,192,2229,87,1210,189,1333,1336,1764,107,158,2298],[1179,1214,1220,42],[1179,1183,2115,2301,1211,189,1333,107,1764,45,2299,193,218,1203,264,1444,47,1817,231,1283,49,95,109,1989],[1189,1425,183],[1179,1230,45,1522,2090,2299,1245,137,1186,2130,1215,2115,1874,2051,174,1180,2273,2301,2300,2303,2302,42,2114,1210,189,1333,107,1370,47,1817,1818,231,198,1855],[1179,1183,2297,877,609,1874,2115,2296,1230,45,1522,2304,55,57,61,1184,1425,2114,1211,1220,2113,189,158,1413,1878,214],[1187,1179,44,2156,1522,45,1182,135,2086,2225,1185,2226,1362,1188,183,1215,198,299,1855,1875,231,98,1723,1291,225],[1179,1187,45,49,150,164,1724],[1187,1179,44,1522,2262,1210,1214,189,1336,162,43,1184,191,2156,45,1182,135,2086,2225,1185,2226,1362,1874,2051,174,1215,228,1188,183,226,1359,1352,288,265,1635,1203,1445,282,193,237,290,47,2046,258,2306,1818,190,1380,274,2047,225,1816,231,2307,1247,260,1872,292,1856,48,1401,1766,199],[1179,1187,2262,1214,1874,2051,174,44,2086,2156,1215,228,1188,192,1522,43,1184,191,2308,140,143,1961,1203,265],[189,1203,1445,237,191,1708,1193,288],[1179,1187,2262,1214,44,1522,45,2086,2156,1215,1182,226,1359,2225,1185,2226,135,1210,1874,2051,174,228,1188,192,2309,117,121,116,2310,265,2137,1708],[1187,1179,44,2156,1522,45,1182,135,2086,2225,1185,2226,1362,2262,1210,1214,189,1333,1764,103,2311,2303,119,193,218,1336,1203,162,179,263,2044,1421,198,47,1369,2292],[1183,1179,55,39,1184],[1179,1183,1187,20,23,2297,877,609,1874,2051,174,2305,43,2262,1210,2313,1214,2312,189,1230,1333,1764,45,2090,2130,107,1522,2299,1370,1245,1215,47,121,1184,1336,191,158,1878,214,285,1425,193,218,1203,266,262,1870,231,1283,1855,49,95,109,198,1989,1692,140],[1197,2314,2076,585,587,588,386,998],[504,505,36],[872,871,611],[1179,1187,43,1184,191,1585,2225,1185,170,45,2086,78,1215,1182,228,135,1188,1219,192,179,1447,1203,143],[1179,1187,41,135,1182],[1179,2095,44,2086,43,1585,2313,45,2225,1214,1185,2226,2319,1384,2318,119,116,1423,1425,191,192,1447],[2319,1182,1219,2299,179,1203,193,143,1423,1425,191,192,1447],[1585,265,136,1203,1219,1186,193,182,1423],[1179,2320,2115,2095,44,2086,1180,1214,2079,190,1248,2321,45,1585,2299,2114,1215,2322,2073,2303,193,1203,179,2137,1219,1222,125],[1179,44,2086,2320,2115,2323,2286,56,2313,2319,2114,1219,53,1215,1182,166,226,1188,1359,128,1222,224,237,1203],[610,611,747,994],[2137,190,167,1203,87,193,237,1248,1448,236],[1179,2324,1230,2169,45,2286,1585,2299,43,2114,1180,1222,2326,1214,66,87,1215,1203,224],[1197,1178,362,2316,2317,36,2325,2327],[1179,2086,43,2262,1585,1216,45,2225,2319,1185,2226,1384,78,1182,1215,226,224,1359,1203,237],[237,236,1448],[233,237,2330,1787,1448,1962,254],[1183,1179,1182,2299,2225,1185,2073,77,2329,2115,2319,1219,2086,179,1203,193,143,1423,1425,1211,170,191,192,189,1445,1413,47,186,214,1655,1809,163,2331,1258,258,1448,1190,228],[1179,1183,44,2329,2115,2319,1219,1180,2079,2273,1182,77,79,2299,2332,1220,42,143,1421,47,1446,82,1632,1807,186,49,95,83,1804],[1179,1183,44,2329,2115,2086,2319,1219,2333,55,56,2313,53,1423,1215,166,1188,128,1185,2213,179,193,1203],[87,193,1210,1216,1423,1425,189,167,191,192,1413,2331,214],[1179,1183,44,2329,2115,2334,2286,1180,2273,2086,45,2299,1215,1585,2335,1203,179,2137,1219,1216,136,125,134,84,86,1189,1211,2166,1282,189,262,1413,1437,218,102,91,1679,247,1334,48,1805,49,95,109,1988],[1179,1183,44,2086,2329,2115,2334,45,2286,1585,2299,1180,1215,2079,2273,2336,1220,42,141,1210,1216,233,224,126,1787,1203,1495,1185,237,47,235,1711,1602,254,107,1632,1807,49,95,109,1443,1596,148,1604,300,1505,1962,214],[87,193,1238,1425,192],[1179,45,1585,43,2115,2338,1203,179,266,1219,1238,134,2151],[1183,1179,2337,1230,1606,45,2286,47,1585,2299,1602,43,107,2115,1180,2079,2273,1245,2339,1220,42,141,1238,1807,142,49,95,109,1443,1596,148,300,1604],[874,594,2340],[504,505,2341,593,752,876],[2342,589,591,874],[1197,2224,1178,2289,2315,2328,2076,386,2343],[1179,2193,43,2178,1354,2313,44,1230,2195,45,2299,1213,1245,183,137,1475,1186,182],[1197,1178,2344,2345,18,34,850],[1197,1178,15,20,983,984,985,739],[1197,2346,14,2224,1178,2347,384,385,585,587,588,1027],[1179,1585,44,1184,1219,182,179,1203,193,143,1425,2139,183,36,1362],[1187,1183,1179,1211,1585,119,117,2319,2086,2109,1253,1216,49,95,233,2330,237,2331,1787,1711,234,254,1642,47,121,1422,162,1259,163,1463,130,1185,1221,227,228,1384],[1711,1708,237],[1189,228,1221,1224,114],[182,183,1362],[1179,2319,43,1585,119,1423,1425,2353,2352,2350,2351,85],[2127,2137],[1197,1179,2319,44,15,1178,43,1585,2349,119,116,1423,1425,1211,2139,191,192,189,36,1764,2156,887,214,1182,2353,2352,1711,129,1221,2355,739,1203,2354],[1197,1179,44,1178,2356,2115,1180,2079,1182,2321,2156,36],[1197,1183,1179,2319,1178,2357,55,39,1423,1219,193,179,1203],[1197,1179,1219,44,1178,43,2313,1184,1214,85,86,2095,36,886,2353,612,1505],[1214,1180,2095,2079,36,1182,2156],[237,236,1711],[166,171,1221,1711,128],[1179,1187,290,2079,2319,1949,886,48,149,612,1474,219,2362,1188,1225,128,233,237,236,1221,1455,1505,226,2036,292,2038,293,300,1679],[15,364,14,36,507,986,987,938],[1197,1179,1183,2156,1182,2079,44,2086,2319,2316,1178,886,612,1219,2359,2360,55,56,2313,1423,2114,2362,1211,1188,1225,2363,236,1203,1455,263],[1197,1179,2319,2316,14,1178,886,612,15,44,2156,2358,1522,1182,2079,2365,39,119,2115,1214,1423,1425,85,86,2353,1455,2352,263,2351,1203],[1187,1179,2319,1949,48,149,1255,43,2313,1585,2169,1221,1219,1184,179,182,191,1203,1384,193,143,228,1425,1211,1445,192,2353,189,47,2351,1764,1583,85,214,163,1253,1948,49,158,1259],[1187,1179,2319,1949,48,149,1255,43,1585,2169,1221,119,1423,1425,118,2086,2353,1181,1189,226,78,1182],[1197,1187,1179,2316,14,1178,886,612,15,2319,1949,48,149,2366,2169,1255,1221,43,2313,2368,1219,1184,2367,182,166,1214,1384,1225,66,78,1181,1182,226],[1179,2286,45,1585,43,1180,1181,169,2079,2115,2114,2299,190,2326,2338,1930,1216,1203,2151,179,47,1219,1224,136,231,1817],[1197,1179,2316,15,14,1178,886,612,2369,45,2130,2286,1585,1522,43,44,1180,2169,1181,169,2370,1214,1225,87,1203,224,1221,136,137,2073],[1197,2348,2346,14,2224,1178,15,2316,2364,506,2371,738,610,611,1019],[1179,39],[1179,40]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk2 : checkLearnList db 2275 learnChunk2 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk3 : List (List Nat) := [[1179,41],[1179,42],[1179,43],[1179,44],[1179,45],[1179,46],[1179,47],[1179,48],[1179,49],[1179,50],[1179,51],[1183,55],[1183,67],[1183,77],[1183,84],[1183,94],[1183,95],[1183,96],[1183,97],[1187,117],[1187,127],[1187,135],[1187,140],[1187,149],[1187,150],[1187,151],[1187,152],[1197,372],[1197,373],[1197,374],[1197,375],[1197,376],[1197,377],[1197,378],[1197,379],[1197,380],[1197,381],[1197,382],[1197,384],[1197,385],[1197,387],[1197,388],[1197,389],[1197,390],[1197,391],[1197,392],[1197,393],[1197,394],[1197,395],[1197,396],[1197,397],[1197,398],[1197,399],[1197,400],[1197,401],[1197,402],[1197,403],[1197,404],[1197,517],[1197,518],[1197,519],[1197,521],[1197,523],[1197,524],[1197,525],[1197,526],[1197,527],[1197,528],[1197,529],[1197,530],[1197,531],[1197,532],[1197,533],[1197,534],[1197,535],[1197,1178],[14,881,882,879,591,737,505],[2346,14,2224,2450,2348,2372,2414,2451,593,589,592,999],[128,129,1711],[2144,2378,1354,2377,1180,2115,2086,2319,499,732,2156,1522,616,1182,181,2453,1218,1221,2109,86,2166,1226,224,2127],[581,733,932],[500,985,742],[15,364,14,2455,2456,616,988,986,742],[1753,2319,2454,2169,1221,228,1890,2387,1181,226,1182,78,81,2115,1218,166,1607,2382,2398,1255],[2130,2379,1522,2378,1181,2169,2299,1218,2129,169,167,2376,54,2151,1211,1180,2381,189,2377,1764,1184,176,170,1258,1890,228,1221,2396,137,139,1658],[1522,2378,2169,1186,1221,2190],[2379,1522,2460,137,2396,2378,2169,2299,2459,2373,116,118,1211,1475,1425,189,191,193,1764,1203,1444,179,2137,2381,1658,139,1258,176,1224,1188,228],[15,14,2457,499,732,616,1733,2458,2379,1522,2378,2169,2460,2461,136,2313,1214,2376,87,2151,1203,265,1621,1513,121,1218,1184,170,171,1374],[364,503,499,933,934,614,1019],[14,15,364,2462,2463,928,930,931,993],[499,732,596],[2465,733,996,597,941,501],[2464,14,2465,2466,600,997,995,742],[14,2464,2413,2414,2467,598,599,996],[2319,2378,2144,1354,2377,2115,1180,1219,2079,1182,2299,79,2453,1185,1218,170,166,1423,1190,171],[166,179,167,1227],[2469,2169,2319,1387,1219,1218,2382,2398,166,1255,2377,2178,2313,1184,1181,2109,182,169,85,1384,78,1182,2470,1455,263,234,1227],[2115,2377,1354,1585,118,119,1425],[1180,1214,1216,2326],[262,189,179,1437]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk3 : checkLearnList db 2375 learnChunk3 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk4 : List (List Nat) := [[2472,1219,1186,182,1475,1423,183,2073,2190,1190,1563,171,130,1218],[2086,2472,2471,2286,2379,1585,2377,1180,2079,2114,1211,2299,1218,1185,171,170,1711,1885,1475,236,233,183,1787,1437,176,254,201,1756,1195,278],[2472,2471,2286,2379,1585,2377,1180,2079,2114,1211,2299,1753,106,1387,2398,2382,2378,2086,1597,102,2473,2389,86,87,2151,1203,2381,262,2474,2475,136,1817,2073,2303,2476,2395,128,125,1594],[2377,190,2326,2261,2245],[2472,498,497,495,15,576,575,364,1145,2471,2379,2286,1585,2377,2114,1180,2477,2169,1218,169,1181,2387,69,1890,2478,1214,66,87,2151,1203,1885,2475,266,136,2073],[182,179,191,1445],[1181,1216,1217,234,1966,1238,237,266,1190],[2472,1851,2396,1219,1387,2398,2382,1351,2469,2381,2169,1255,1218,2377,2178,166,1585,1184,2203,182,1211,1384,78,2481,2389,85,1445,262,1571,282,1593,113,1482,2383,2391,1642],[495,14,2479,2413,2414,1851,881,2079,603,2482,2379,2286,1585,1180,2377],[14,15,1019,364,936],[2224,2450,2346,14,2452,2468,495,496,497,498,2483,741,740,2484,2414,602,883],[17,499,500,38],[17,358,359,356,2486,24,502,503,699,1139],[15,357],[1851,2396,1620,1569,2203,1223,1570,264],[1851,2489,2381,1351,2379,2217,2299,1312,1217,263],[1211,2169,1228,1573,1222,2178,164,233,1212,1867,1629,171,176,1711,1910,254],[2203,1211,2491,2378,2086,1354,1212,2377,2453,2221,1222,169,233,1310,1629,254,176,1910],[176,254,1910],[1211,1222,233],[1354,2378,2169,1228,1573,2178,2383,1181,1212,169,1325,118,1184,170,1890,2493,1629,168,1368,2494,2376,145,1210,1619,233],[1960,1733,1851,2396,1351,61,2492,2299,1186,2495,2377,1228,2221,2378,2095,181,1210,1217,1793,262,263,264,265,276,280,1571,1966,1701,282,290,289,1910,1590,1630,218,214,1425],[1851,2396,2496,2379,1186,2299,2378,2144,2095,2086,1354,1217,1212,2377,263,264,2221,1964,181,169,1793,1310,276,280,128,2493,1957,1185,109,251,1638],[2497,1228,2377,2313,2495],[19,17,716,558,706,714,2417,2490,2437,941,2498],[2377,2385,2401,156,1837],[2144,2378,2086,1212,1354,2377,2221,169,1310,128,1185,170,1475,2115,2273,1966,1851,181,1351,2381,2396,2203,1211,1220,189,167,192,193,1368,1317,1413,1889,1189,161,113,176,214,174,228,1610,1227,245,1627,255,2500,1967,303,269,1888,1327,2390,2398,1628],[1966,1211,1220,189,167,192,193,1413,1227,1189,214,262,265,264,1571,1962,282],[1851,2396,2378,2144,2086,1354,1212,2377,2115,2221,181,2273,169,1310,128,1185,170,1475,2501,2299,1186,227,2502,2376,141,1210,1217,264,1603,1964,189,167,251,1368,1413,145,176,1626],[1184,1851,1220,167,2470,191,1227,1352,263,265,1966,1189,193],[189,193,1413,1189,214,282,265,1962],[214,218,1189,282,265,1962],[1851,2396,2503,2169,1228,2377,2178,2262,2313,1354,1181,1212,1210,226,169,1325,118,1184,2504,2397,2203,142,1966,2299,1186,290,1217,182,1590,262,264,1571,1964,211,2505,2506,1413,1631,168,145,1324],[1851,2396,2379,1186,2299,2378,2144,2086,1354,1212,2377,2115,2221,2273,169,1966,1310,87,128,1217,1312,1185,264,2381,227,1964,251,1320,2385,2393,1713],[639,499,501,941,929,1851,2396,2507,2379,2299,1186,2508,2169,1228,2377,2178,2262,2313,1354,1181,1212,1210,1217,226,169,262,263,264,1325,1571,1966,1312,1964,118,2381,1184,2504,1370,182,211,142,107,2505,1633,1632,274,248,176,1442,1636,168],[17,703,700,30],[1185,1354,2377,2115,1851,1222,2096,235,1226,1447,263,266,1966,1190,237],[2397,1629,1626,168,145,1368],[266,285,1962],[1851,2396,1733,2378,2144,2095,2086,1354,1210,1212,2377,2115,2221,181,169,1310,128,228,1185,2511,2397,2203,141,1966,2299,1186,290,1217,262,264,1571,1964,282,251,2513,1190,237,2512,1312,176,258,2381,1590,1850,108,1625,275,206,1623,1622,168],[2514,1228,2377,2313,2178,1212,1354,1181,169,1325,118,1184,170,1890,1851,226,1733,78,2169,2396,1211,1222,2096,2494,234,236,1324,1629,1966,176,254,237,1190,183,1226,262,1571,2513,264,1186,161,1624,2382,1607,273,1907,2400,249,1479],[2514,1228,2377,2313,2178,1212,1354,1181,169,1325,118,1184,170,1851,226,1733,78,2396,2515,2376,2397,2203,142,1210,1217,1966,1186,262,265,264,1571,1541,282,2513,237,1191],[1851,226,1211,1222,2096,2494,234,236,1226,1629,1966,262,264,254,237,1571,1190,2513],[19,17,2499,2509,1733,559,2510,2417,1851,2490,884,2396,2437,2514,2169,1228,2377,2178,78,2313,1354,1181,1212,226,169,1325,118,1184,170,1890,2516,2379,1186,182,2517,2376,2397,142,1210,1217,1966,262,265,264,1571,1541,282,2513,237,1190],[638,499,501,939],[499,501,928,940,1000],[2417,708,701,931],[2378,2144,2086,1354,1212,2377,2221,169,1310,128,228,1221],[2485,17,2224,2450,19,2487,2488,2518,2519,1733,2520,637,2521,1851,1001,2490,2396,940,2522,2169,1228,1221,2178,226,1181],[498,497,495,358,359,2284,1138,1733],[2417,936,1142,707],[1851,2396,1217,1445,2389],[1851,2396,2079,2221,2377,2178,2313,1354,1585,1212,2378,2379,2203,1325,1351,1211,118,2381,1219,1184,182,170,1384,1890,78,2526,262,1571,282,1592,1593,243,113,1309],[2378,2144,2086,1354,1212,2377,136,2115,2221,1219,169,166,1310,128,1185,170,1475,1423,183,171,1190],[2450,2224,2485,17,2523,495,496,497,498,35,37,2524,2527,2525,1733,557,937,2528,1228,2377,2178,78,2313,1354,1585,1212,1181,2379,169,2319,1182,1325,226,118,2222,1190,1563,171,174,1676],[18,17,608,588,833,23],[17,18,2530,834,836,23,586],[17,2529,2450,2531,830,831,832,34,593,611,36,494],[2378,2086,2377,2262,2313,1214,1253,1216,2383,2391,2137,1390,1203,103,290,1360],[1224,228,226,1711,1188,192,1282,2229,237],[2378,2086,2109,2166,86],[2115,1180,2301,181,2273,2535,1224,2534,2073,1189,193,1203,2355,266],[1874,2378,2156,1522,2379,1242,1182,2533,2115,2536,2313,61,2114,1464,2113,162],[1188,1247,200,74,1333],[2262,1253,2383,2377,2313,1214,2169,78,228,1182,1711,226,1181,2387,1194,2538,167,171,1425,192,200,1238,1333,2397,74,1402],[2377,2313,2262,1214,2537,2169,2319,1209,1221,225,2539,2073,2303,193,1203,224,266,1216,2355,65,1182],[2130,1181,1216,234,2137,2338,1203],[2031,1182,2388],[2537,2169,2377,2262,2313,1214,2541,2319,2540,1221,2542,226,1181,2086,68,118,1711,1425,1188,171],[2169,2319,2542,1209,1221,226,181,225,1181,2387,1194,271,2073,228,2534,1711,2212,171,1425],[2543,2115,2537,2169,1180,2301,2273,2544,2379,2130,2473,2326,2338,2299,1522,1181,2389,2376,2151,1930,1203,1208,169,2113,2381,262,179,158,1224,1435,225,226,231,1322,1817,154,265,1352],[14,608,588,609,606,15,1004,1874,1013,1016,947,2537,2169,2543,2115,2545,2313,61,2114,1220,2113,54,2541,2319,1464,1221,162,1186,227,1374,259,1930,2137,237,1203],[2450,2529,17,2532,2546,14,15,20,1011,1015,36,607,847],[2532,14,17,2529,2450,2546,2547,585,586,849,841,847,737,2419,484],[14,844,845,611,738,494],[2095,2378,2086,1216,2313,1585,1214,2139,2137,143,1203],[2378,2095,2086,1253,1216,2383,2550,2377,2114,2115,2139,1465,1214,62,1365,1383,233],[2379,2319,179,1203,290,143,1433,2480,163,2381,1583],[2377,2313,2169,1214,2376,85,1222,1455,234,2102,1181],[1585,2379,2319,1184,1219,2552],[2377,1585,2379,1242,2542,2079,2553,2554,116,119,1423,1425,191,118,192,1447],[2313,1585,1180,2379,2079,2542],[2137,193,1203],[1711,1188,171],[2115,2319,2542,1209,1219,2079,180,1180,2386,1423,1193,270,2073,271,183,2557,2558,236,243,1455,234,1181,1194,2387],[2450,2529,17,2532,2548,2549,14,15,36,494,611,612,2551,2169,2555,2115,2556,2114,1222,2559,2379,2286,2299,1180,1208,2079,2326,1474,1214,2389,2102,87,2151,1181,1203,2381,169,262,224,1433,1224,154,180,187,1435,1461,1658,158,266,1447],[2548,2532,14,17,2529,2450,2560,593,591,839,482,2419],[2548,2529,2450,2561,846,2532,17,36,738,845],[2548,2529,2450,2561,846,2532,14,17,15,2562,1011,1018,610],[2529,2450,17,2532,14,2548,2561,840,846,2563,592,2422,2419,589,998],[490,479,578,1136],[341,353,352,836,837,831,835,2565,616,1144,730],[1242,1359,244,2396,1209,1189,270,1475,1360,1284,82,250,1215,1395,228,231,200,1974,1575,273],[2378,2144,2086,1354,2278,2377,2114,2031,2115,1180,1220,2113,2396,1469,2273,181,1186,2383,2399,164,2379,2225,162,1724,1242,1218,1185,2381,2087,169,167,170,1189,1359,1475,244,192,1409,2229,1889,175,290,174,1873,1609,1839,260,113,1400,303,2567,2389,1445,265,76,1708,1215,228],[167,166,1189,193,171,1203,1885,266],[1230,2379,2299,1208,1285,2169,2377,2178,2197,2262,2313,1354,2195,1215,1214,2031,1245,225,227,1409,1890,253,2569,1218,118,1475,182,1189,201,1333,1313,107,106,1862],[2568,2169,1230,2379,2299,1285,1208,2570,2115,2243,1469,1218,2383,2399,1275,158,1336,2113,201,180,2376,2397,2114,1189,1248,2313,1184,265,2301,170,167,1890,1227,228],[341,352,489,490,749,750,2571],[2566,341,353,352,615,487,488,2288,1127],[2197,2115,2378,2144,2095,1354,2189,1214,2114,2225,2096]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk4 : checkLearnList db 2475 learnChunk4 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk5 : List (List Nat) := [[2194,352,341,2566,2572,2573,1733,838,834,2197,750,2115,2574,2169,1230,1218,2192,2250,2195],[2378,2144,2086,1354,2377,2114,2115,2536,1180,1220,2542,2273,2535,2326,2473,1218,86,2395,1282],[2377,2178,2262,2313,1354,1216,2109,1214,2557,1218,1425,118],[2115,1180,2301,2212,2275,1425,2558,2073,171,228,1190],[2576,2169,2577,2115,1218,2578,2313,52,2114,1220,54,2129],[2144,2378,1354,2377,1180,2115,2535,190,1218,2395,128,1711,1188,192,1282,2137,237,1203],[492,732,1134],[76,90,269,1480,1607,2382],[2144,2378,1354,2377,1180,2115,1218,169,1185,170,2580,1214,2095,86,2389,2114,2086,2579,338,575,1474,2438,1570,2118,2381,2319,2542,1464,1209,1223,181,262,263,1940,1282,240,224,2582,1472,2383,2399,1261,1331,250,259,154,1711,1586,236,162,2001,1794,1186,270,280,1189,1820,219,174,1463],[2144,2580,1214,2095,2579,342,338,354,2581,2583,616,1134,488],[846,847,848,2438],[2389,575,2438,1570,2118,1644,2381,237,1464,1930,259],[2579,342,338,354,2378,2144,1354,2377,2114,2580,1214,2095,2585,2581,2584,128,2453,1711,2586,616,1134,488],[2377,1354,2178,1216,2129,2557,118,1425],[1181,226,1224,2376,2118,2319,1223,263,2389,1570,2381,2169,244,245,1190,266,1868,93,1481,2383,2391,1323,1701,269,276,1534,1822,178],[2376,2118,2319,1223,76,2389,2383,2399,1701,280,1263,2382,2390,93,1607,1868,269,174,1821,216,178,2015],[1181,226,1224,2376,2118,2319,1223,263,2389,2169,1184,170,2590,1323,90,269,1607,2382,1482,2391,1701,276,1534,1822,178],[2588,85,2376,2389,2377,1354,2178,2169,2579,338,575,2438,2118,1570,2319,1242,2542,2381,1209,1223,1582,1583,262,179,2137,263,2589,1322,163,1644,2252,1186,193,270,1425,2001,192,278,2591,118],[616,1134,488],[2275,2212,2073,1425,171,2558,1190,228],[2115,1180,1218,2594],[2587,2169,2595,2579,342,338,354,2585,2581,2593,2592],[2587,2169,2595,2377,2588,1354,2376,2596,1222,2096,2557,118,1425],[2587,2169,2597,2373,54,1218,2129,52],[2394,169,1218],[2376,2598,2587,2169,2579,342,338,354,2178,85,1181,2599,2553,1455,2585,2581,2593,575,2438,2118,2319,2542,1223,263],[2598,2587,2169,2579,342,338,354,1214,2389,2376,2600,2115,1180,1218,2599,1181,2387,2250,66,1890,2585,2581,2593,575,1474,1930,2438,2118,1570,2319,2542,2381,1223,181,1583,1464,263,219,259,1282,1189,266,228,1190],[1181,2377,2114,1216,234,1238,1455,2251,2361,2073,1203,266],[2587,2169,2601,2373,1218,52,1181,2599,2313,2377,2114,2598,2579,342,338,354,2585,2581,2593,575,1474,2438,2602,2389,2118,1570,2319,2542,2381,1223,1583,263,219,1455,2251,2073,2303],[2587,2169,2598,2601,2373,2313,1218,2377,2114,52,1181,2599,2603,1222,234,1455,236,2361,1711,1203,171,265,2073,2303],[342,489,740,741,1016],[1733,270,2379,2542,2319,2377,2115,2114,2190,225,1445,1974,2381,273,1582,1464,203,162,1566,272,1572,2384,2400,1659],[1218,1234,133,1640,1715,199],[2378,1354,2377,2144,1180,190,1733,2229,193,1522,2379,2115,2114,1464,1694,2381,2384,1405,1640,199],[128,2395,2377,2114,276,272,1951,1662,154],[2378,1354,2377,2144,1180,190,2535,2115,1218,128,1188,192,1733,2229,193,1676,1522,2379,1242,290,2542,181,2319,2156,1208,1890,2395,1282,235,2114,1253,1248,2383,265,2608,162,2609,2607,2190,2606,1362,271],[2379,1242,2378,1354,2377,2144,1180,190,2535,2115,1218,128,1188,192,2229,290,2319,129,1890,2395,1282,235,2114,2086,2190,225,1445,2381,130,1582,1464,1463,203,162,163,1313,1586,90],[2086,1582,2381,1405,1833,92,240,1831],[2378,1522,1354,2377,2115,1218,128,1188,192,2086,2144,131,162,1283,2608,2383],[2378,1354,2377,2115,2144,1180,2535,1218,128,1890,2395,190,1188,192,1282,235,2114,2086,2383,2399,1266,1261,1331,250,154,1971,1430,210],[2144,2378,1354,2377,1180,2535,2115,1218,128,1890,2395,190,1188,192,1282,235,2613,2610,1733,2229,193,1676,1522,2379,1242,290,2542,181,2319,129,2156,1208,2114,2611,1190,271,1834,213,2612,203,2614,2607,2609],[2378,1354,2377,2115,2144,1180,2535,1218,128,1890,2395,190,1188,192,1282,235,2114,2086,342,486,2156,1522,615,614,1208,2379,1733,2319,1242,2542,2229,270,181,290,2613,2615,224,265,2001,250,1283,1462,2383,2391,154,283,2609,1972,1234,269,133,1832],[1423,1189,182],[1285,2388,1208,2115,1248,2322,2617,193,201,1203,1466,262,197,1417],[2144,2378,1354,2377,1180,2115,2114,2086,15,342,2194,2535,190,1218,2395,128,1890,1188,192,1282,235,1447,2605,2616,740,741,1019,615,2079,2031,2542,2388,227,2379,1208,1285,2618,87,2151,1203,2229,2381,130,179,262,2617,1817,1637,1219,201,244,138,1313,90,1586,139,1319,2385,2393,1305],[2388,1354,2377,2115,2114,1185,1218,170,227,1475,1423,171,201,1190,1461,183,1219,136,138,1817],[2388,2377,2115,2114,136,2617,1817,201,138,1461],[1354,2377,2115,2114,486,2079,741,2031,2542,2388,2379,87,2151,1208,1285,1203,2381,262,2620,128,130,1890,227,1563,2621,1219,182,183,1475],[2599,1221,1282,224],[1733,2378,1354,136,1209,270,2144,1214,2095,86,2389,2377,1180,2115,2114,2086,342,1019,741,2156,1522,2379,2542,181,1226,263,262,265,1706,1513,2001,269,2623,2395,128,1282,1890,224,2612,250,203,1462,1461,154,283,162,1832,2384,2400,1695],[15,342,2194,2378,2144,1354,2377,2114,2115,1180,2619,1220,1214,2095,2622,615,2624,614],[490,2605],[1188,236,1585,119,1423,191,116,2379,2319,308,272,1580,121,2480,1453,1560,242,124,1473],[2377,1585,2379,2319,1354,2313,2178,2169,2109,2129,1216,1253,119,118,2383,2391,2627,1578,270,1384,2617],[1218,1219,2470],[118,1585,119,2379,2319,158,162,1420,1422,2399,276,121,1560,1453,124,242,1473],[1181,2379,2542,226,1227,1203,237,1190,234,119,2319,2383,2399,164,1276,1702,1579,286,283,121,1319,1577,2385],[1203,290,1227,1354,1585,2379,2319,2629,118,2313,2627,1578,1662,2391,122,1266],[2377,1585,2379,1242,1203,290,2319,1209,270,78,1354,2169,2629,118,119,2178,1181,2542,226,2628,85,2376,2389,2599,2313,2632,2383,2399,164,2631,1266,1579,122,121,1586,1453,303,300,1675],[2377,1585,2169,2379,2319,2629,119,1423,1242,1209,2178,1181,2542,226,2628,85,2376,2389,2599,1354,1227,2633,162,2630,1422,2480,121],[1585,2379,2319,1209,262,179,118,119,2376,2389,1242,2313,2169,158,162,1265,1422,122,121,1322,1453,244,91,1637,1576,245,197,1833],[119,2379,2381,121,1583,1580,163,164,308,1662],[244,245,1637],[2377,1585,2379,2319,1209,2634,262,179,270,78,1354,2169,2629,118,119,1242,2178,1181,2542,226,2628,85,2376,2389,2599,2313,2635,2636,1453,91,1576,197,1833,2637,1322,122,1301,2391,2383,1578,1323,308,90,1580,1315,203],[2377,1585,2379,2319,1209,270,2169,2629,119,1423,1354,118,1242,2178,1181,2542,226,2628,85,2376,2389,2599,2634,179,263,262,2001,2638,2630,2636,1453,242,1561,124,212,1577,1581,278],[2377,1354,2169,1585,2379,2319,2629,118,119,1242,1209,2178,1181,2542,226,2628,85,2376,2389,2599,2313,78,270,2639,167,2470,1227,2635,262,2636,1453,91,1576,197,1833,2637,1322,122,1266,2383,2391,1323,1578,90,308,1315,1580,203],[2377,15,2626,2625,2169,342,2194,615,618,486,487,1585,741,2379,2319,2629,119,2640,1384,2617],[1208,1354,2169,1218,1184,2129,167,170,2376,1890,228,1221,2396,2319,137,2379,87,2151,1190,1285,1203,2381,244,262,1658,1322,139],[2319,2542,1221,226],[87,237,1216],[1733,1208,270,2169,1181,2599,1354,2313,2642,116,118,1475,191,2643,2379,1285,2460,2396,137,115,2031,2190,1190,244,2644,1203,1444,262,265,2381,121,1658,1881,139,2400,1322,1771,234,2392,2001,1343,278],[740,741,1019],[15,2626,2625,342,2194,2377,2178,2641,1733,78,2645,2646,487,1018,614],[2625,2169,2647,2115,1218,167,15,2626,342,2194,615,618,486,2556,1930,741,2114,2629,2470,2375,2396,2319,136,2031,2379,2286,1189,1180,193,171,190,2166,1203,2618,266,2151,1190,2381,231,1817],[2169,2115,1218,2313,1184,1180,170,2599,1890,1181,228,2130,1221,2319],[2647,2625,2169,15,342,2648,1733,2646,2649,136,1221,2460,228,2379,1890,2643,2387,1181],[2625,2169,15,2647,2115,1218,2650,2250,2096,2129,2376],[234,486,1585,741,2379,2542,226,263,1227],[2651,15,2626,2625,2169,342,2194,2377,2178,2313,1181,1214,2599,2376,85,1455,234,2652,615,614,2646,1513,1225,2643,2379,87,2151,1621,121,171,1184,1374,170],[2115,2319,2542,1219,2079,1180,2386,2175,1423],[2653,2115,2651,15,2626,2625,2169,342,2194,615,618,486,2556,1474,741,2114,2654,2379,2286,2299,1285,1180,1214,1208,2599,2079,87,2151,1181,2031,1203,2381,66,69,262,1885,2621,266,1219,1658,187],[2625,2169,15,342,2653,2655,1733,2646,2649,136,1221,2460,228,2379,1890,2643,2387,1181],[2194,2575,15,342,2604,2626,2656,487,615,614,1018],[836,837,829,835,1141,490,479,1111],[2422,2418,839,479,597],[491,479,558,1116],[1114,1140,336],[2658,2659,2660,2661,716,842,1128,1138,481],[2658,2662,849,848,841,2422,1139,559],[2658,14,2663,493,480,490,2421,842,841,1115],[2345,836,831,723,344,600],[1851,2377,2178,2262,1354,1216,2378,1181,2588,226,234,2481,1966,2299,78,143,2073,1220,2303,119],[1180,2595,2594,193,2453,1224,1189,1186,2190],[2666,2115,1851,2396,2378,2144,2086,1354,1180,2273,181,1966,2667,1220,2376,1216,126,1218,1185,2213,170],[2115,1218,2595,167,54,52,1216],[2666,2115,2668,2169,1218,2669,1220,2376,2397,1238,142,2086,1354,1185,2213,170],[479,2419,2670],[2665,2671,603,597,733,488,839,1142],[2672,346,706,707,1125,479,481,1143],[2673,703,487,490,597]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk5 : checkLearnList db 2575 learnChunk5 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk6 : List (List Nat) := [[559,2671],[2376,1211,262,1203,87,290,1242],[1242,1285,2379],[2677,2676,1210,262,290,1203],[1208,1209,2375],[2450,2529,2679,2678,2564,2657,2664,2665,14,2674,846,841,2675,2419,2510],[2564,2345,2680,2450,2529,2657,489,490,485,38,750,599,838],[2345,602,2281,832],[487,488,1108],[2680,2450,2529,2679,2678,2564,2657,2345,2681,2682,345,2683,638,24,834],[2377,1354,2378,2313,2169,2178,1181,2599,1325,118,1212,1324,1368,168],[1851,2377,2178,2262,2313,1354,1212,2378,2169,1181,2599,226,1325,118,1469,2504,2383,2685,145,1618,1619,167],[2378,2086,2144,1212,1309,1317,168],[1475,167,192,197,1889,1839,174],[2677,1966,290,1851,2396,1312,1486,2381,113,2688,1220,2203,141,2299,1186,1603,1217,264],[2490,2679,2678,2677,489,490,758,843,1116,2686,2115,1228,2221,2378,2144,2273,2086,1354,1212,1966,169,290,1310,128,1185,170,2687,2689,90,2389,2376,87,1488,1220,1351,2381,113,2688],[638,1112,487],[170,167,192,191,1541],[2178,2377,2313,1212,1354,2378,2169,1181,2599,1325,118,1184,2692,170,1573,2383,1733,78,2685,1851,2679,1217,263,262,265,1312,1486,2381,1618,1513,145,174,1222,240,1899,1900,168,113,1317],[1911,1770,308],[1851,2679,2677,2377,2178,2313,1354,1212,2378,2169,1181,1573,2599,226,2383,2399,1325,118,1184,170,2692,2693,2376,85,1222,1513,234,174,1966,1773,290,87,237,302,1351,1190,2381,271,2694,159,1489,240,1899,1900,168,113,1317],[1324,1368,168],[2680,2450,2529,2679,2678,2564,2657,2684,14,2418,2421,1851,2490,2690,2691,1733,843,840,1113,637,2695,2115,1228,2221,2378,2144,2095,181,2086,1354,1212,169,1310,128,228,1573,2511,2383,2696,145,1618,1619,167],[1218,2086,1354,1185,1216,170,167,2213],[1733,2197,2115,1218,1469,2399,2383,2698,2378,1230,1606,1441,2379,2192,283,2299,2396,2195,1186,52,69,72,2190,1180,1190,2273,271,1238,1796,266,308,272,1720,1252,75],[1733,2197,2115,1218,2699,2376,1220,54,1180,2166,86,1230,1606,2151,2381],[2679,2677,2345,344,2682,485,598,599,1733,2700,2169,2225,2378,2189],[14,489,490,485,740,599,1027],[14,2679,2678,2419,2702,602,595,840],[2216,2377,2178,2262,2313,1354,1216,1212,2378,167,2169,1181,2599,234,1325,1238,118,142,1220],[2704,637,704,701,30],[2450,2529,2564,2657,2679,2678,2680,2697,2701,14,2703,346,2704,2705,487,488,1120,1118,708],[329,17,23,609,682],[321,334,2707,475,476,875,1132],[2708,874,877,23],[2377,1585,2379,1230,2313,2378,1307,2319,2086,2225,1185,2226,1384,78,1215,228,1188,200,1333,103,2262,1214,192,1207,1182,226,1359,244,225,1690,2079,1808,2381,1219,2161,1335,179,185,162,1203,1681,2307,237,198,1247,1390,1889,1408,232,2391,245,2385,2393,1385,1283,102,231,1946],[2377,1585,2379,1230,2378,2086,2319,2225,1185,2226,1384,78,1215,1182,226,1359,2079,228,1307,1808,2313,1188,200,1333,103,2710,119,121,1422,259,1929,1283,2399,2391,1390],[2377,1585,2379,2225,2319,1230,2378,2086,1185,2226,1384,78,1215,1182,226,1359,2711,170,171,1423],[2115,1585,1808,2379,2381,2319,1464,1219,162,179,2113,1203,143],[2115,2379,162,2319,1464,1219,2381,179,2480,1203,1423,193],[1180,2079,2115,2301,2713,2114,2113,2714,2299,1182,2273,1248,2322,1817,2381,1602,107,1333,1360,189],[2115,1180,2301,2079,2713,2114,2113,2714,2299,1186,1182,138,2715,136,2151,1817,2381],[2115,2716,2313,2286,2114,2319,2113,1220,1186,2714],[2086,2226,1185,1689,2395],[2712,2115,2717,2388,2718,2378,1230,2286,1180,2301,2079,1245,137,1219,182,179,1423,1203,193],[329,608,613,474,475,774,2719],[2377,2313,1728,98,78,2086,1307,1522,1206,1215,2379,2225,225,228,1230,1185,1690,170,281,1188,1725,200,103,1333],[1230,2379,2313,1333,107,1370,2381,1693,1495,223,2273,1681],[168,200,1188],[2377,2313,2262,1214,1733,78,1203,2722,193,1676],[1733,78,2377,1184,2721,2378,2169,1249,1230,1207,2379,2090,2130,1245,1215,137,228,1186,2226,1730,209,2723,1336,158,2724,265,224,1708,266],[2377,2313,1728,98,78,2086,1307,1522,1206,1215,2379,225,228,1230,1690,2723,281,1333,1725,103],[1733,2377,78,2313,2725,2726,2378,118,2169,1249,1230,1207,2379,2090,2130,1245,1215,137,228,1186,2723,1188,2226,1333,1374,107,171,1370,1676,121],[2379,2319,2115,2313,1184,1180,2301,191,170,2273,1188,192,2229,143,1352,1445,265],[2229,237,301,1708,265,288,1445,2389,296,1691],[2729,86,289,266,1203,1445,301,296,1691],[2727,2115,1683,1733,2086,1307,1522,2718,1206,2379,2225,2319,1230,1185,1221,1362,2156,225,228,1182,2723,226,1336,1359,162,244,1464,1646,2052,2381,2728,2114,153,1220,2045,2730,2273,263,1180,1203,61,193,1676],[1733,329,17,607,23,1683,2727,2115,2731,2378,2169,1249,1230,1207,2379,2090,2130,2299,1245,1181,1215,271,228,1690,2723,281,1336,158,1729,153,2313,1180,2301,1333,2273,169,107,1188,1370,192,2381,2229,87,1248,1495,265],[17,2706,2450,2709,2720,2732,474,475,876,774],[874,875,873,2327,1132],[1733,2377,78,2313,1585,2379,2225,2319,1230,2378,2095,2086,2718,1185,1214,1215,2318,116,119,1222,1676,235,224,121,1445],[1185,2115,2313,1184,1180,1214,191,170,190,179,1248,1203,143,1222,1447,236,192,1188],[1180,1214,190,167,192,1248,1188,236],[2086,2115,2319,1230,1186,1219,2095,2225,1185,2736,2114,1222,235,1447,2737,56,53,1215,228,166,1188],[2738,2379,1585,1186,136],[2718,2739],[17,2706,2450,334,321,329,2733,20,2317,2734,611,1733,876,774,2735,2115,2740,2378,2169,1249,1230,1207,2379,2286,2299,1585,1180,2114,136,2079,1222,1186,1219,1245,233,182,271,1512,1423,1690,267,1203,87,193,1214],[17,18,588],[2742,475,476,862,462,1111],[1307,2086,1206,2723,1184,1413,1220,191,170,1959,1188,214],[2262,1210,78,2377,2086,1307,2718,1206,1215,289,233,225,228,1708,1711,2723,265,288,244,1203,1195,2396,226,1186,1689,2379,143,1646,301,2744,2394,121,1193,2310,170,1225],[2378,2396,137,1245],[1249,1793,1866,276,1245,271,2169,1207,1215,1864,232,176,1347,1279,2384,2400,246,1865],[68,69,1711],[1230,2379,1186,2169,1184,182,1413,1226,193,1425,1867,214,109,1866,1864,2747,2399,176,1247],[1960,1733,2377,2262,78,1210,2745,2378,2169,1249,1230,1207,289,233,2746,2748,1215,228,2723,1708,265,288,1203,1635,282,2749,118,1425,2558],[1307,1211,2744,289],[2376,143,1210,1203,289,233,265,1708],[1184,2718,2319,1186,2225,1185,2086,1206,1307,1711,244,1646,2752,1211,1220,2751,289,191,301,1961,1203,265],[1211,233,262,1879,1203,301],[2718,2319,1186,2225,1185,1230,2086,1206,2115,2313,1184,1180,170,2273,2753,243,228,1635,1215,1224,254,79,181,1190,244,1646,1195,2754,2376,143,1210,1203,262],[2718,2319,1186,2225,1185,2086,1206,1307,2750,2115,1733,1711,2723,2752,244,1413,1211,1220,1646,289,233,1708,265,1203,301,193,1879,1425,1867,176,214,164,1279,1959,1402,252,191,260,1696],[1190,1203,1600,301,193,174,1879,1425,1224,258,56,214,186,1180,1809,181],[2086,1206,1733,2756,228,1230,1215,79,1190,244,1646,243,2718,2319,1186,2225,1185,1307,2750,2115,1960,1211,1220,289,233,189,1413,2757,262,265,179,1195,1793,1224,263,276,170,174,176,1193,1868,1879,169,292,301,196,2050,1961,2398,297,1403],[2086,1206,2718,1307,2750,2115,1960,1733,2319,1230,1186,2225,1185,2755,2756,228,1215,79,1190,244,2758,2376,2397,143,141,1210,1203,1421,289,233,262,61,1961,1195,1180,181,1224,168,170,171,174,1413,1621,1868,176,292,148,297,1882,1403,196],[1733,2086,2718,1206,2759,2379,2299,1186,1215,2396,225,228,1195,1711,244],[2760,2378,1230,2379,2299,1711,69,2195,1245,1215,2750,2115,1249,2169,1207,2723,1413,2746,1733,1211,1220,289,233,1708,265,1203,193,1425,1867,214,183,109,1866,1864,2399,230,1402,2747],[2760,2378,1230,2379,2299,2746,2169,1207,1249,2750,2115,1733,1711,2723,69,2761,2376,142,1210,233,1708,141,265,288,1635,1203,282,2749],[169,52,1180],[1413,186,1865,1193,181],[1211,1220,189],[17,2743,1733,874,869,18,587,2425,2750,2115,2760,2378,2169,1249,1230,1207,2379,2299,2746,1186,2762,243,228,1215,2387,69,1689,1190,271,2763,1279,1224,75,246,249,182,183,1184,2764,2765,2376,142,141,1210,1505,189],[622,474,475,476,462,774,1111,864],[17,18,586],[2741,17,2706,2450,2766,2767,2768,474,475,876,774],[17,18,585],[862,874,875,873,1141],[17,2450,2741,2769,2770,2771,589,623,851],[2426,990,932,935,478],[2396,2169,1221,226,1689,1181,2387]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk6 : checkLearnList db 2675 learnChunk6 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk7 : List (List Nat) := [[1851,2381,61,2301,2526,224,266,179,263,1708,1966,265,193,1189],[1522,2379,1351,2381,2203,1851,2396,1874,1711,129,1185,1221,227,1362,2775,2526,119,224,266,2303,1708,265],[1221,2395,2453,1689,1184,2480,170,1224],[1851,1966,1203,263],[1220,2777,193,228,2073,2303],[609,1874,2773,1851,2490,1021,2396,941,2774,2378,2156,1522,2203,2379,1351,2381,61,2776,2778,2779,2115,119,2262,2352,1214,1217,179],[766,764,477],[2780,584,2781,1022,991,2426],[2782,607,608,1024,1025,765],[2772,17,2706,2450,18,2783],[2772,17,2706,2784,474,475,760,761,582],[762,938,507],[2086,1206,225,1203,1211,1307,289,233,1708,288,244,2723,2379,129,2319,1185,1219,227,166,1195,1225,2079,226,193,2310,1193,2381,2386,1947,258,1879,301,196,1714,259,162,1929,1257,2399],[1307,1211,289,2086,1206,233,1708,1889,245,265,1227,2787,1585,2322,136,1225,1219,166],[2086,1206,1307,1711,244,2788,2073,271,2303,2558,171,183,1219,1224,2396,125,1195,1185,227],[1185,1689,2395],[179,1225,1505,170,183,1423,1190,171],[228,1227,265,2791,1219,2319,136,2379,1585],[193,179,1203],[1225,168,170,171,1193,1885,2079,169,1181,79,1182,2286,87,1214],[2790,2086,1206,1307,1211,289,233,2789,243,2792,2073,271,2303,2794,2247,2793,244,171,1219,1224,2396,227,1195],[2376,1210,233,289,2792,1708,2752,141,1585],[1708,141,1585,2161,2379,2319],[2086,1307,1206,2790,2795,2376,1210,289,233,2796,2073,2303,2797,243,2794,193,2793,1203,1219,134],[1689,1181,2387],[1711,1708,244,265,1203,1227,225,226,1195,2388,1182,2379,2286,87,2322,1214],[179,1225,1505,168,174,169,183,1454,1193,1190,263,182,244,1195],[2319,136,2379,1585],[2802,1219,289,1889,2800,243,228,1227,262,265,2801],[1210,1211,2376],[2804,2798,2378,2169,1249,1207,2799,289,233,2803,2073,137,2303,1219,2793,183,1225,2558,1505,168,169,243,1193,2386,1214,1180,85],[2804,233,1889,245,2086,1711,1708,244,259,85,1947,1284,258,2383,1750],[1227,1224,179],[2426,463,2786,2804,2805,2373,2394,2115,2377,1585,2379,119,1423,1425,118,2086,1307,2790,1206,289,200,170,233,1889,1764,1225,2017,214,116,191,124,212,1614,2381,130,121,1422,2806,2807,228,2073,2303],[2299,1585,2094,2377],[1851,2396,1219,1222,2169,2095,2809,2379,2453,1351,2313,1184,2381,1214,2480],[1851,2810,2376,2203,2809],[2395,128,1689,1184,170],[1851,2396,1219,2079,2811,2073,2303,183,2793,2558,1225,2812,1207,1222,243,168,2376,1193,1214,2386],[2778,2361,1851,183,1425,2557,1455,234,263,2799,2095,79,1217],[1851,2079,2396,2778,1219,2813,237,1711,2814,2073,1190,228],[191,192,1447],[2785,21,20,2772,17,2706,2450,612,2808,1851,2490,879,323,2079,2439,2815,2373,2115,2377,1585,2203,119,1423,1425,118,2816,1214,2553,2095],[2785,20,2772,17,2450,2817,886,583,888,764],[463,994,763],[2772,17,2706,2450,2785,20,21,2818,611,610,2819,2426,2490,1023,880,2439],[17,18,587,2742,2770,2423,2429,999],[474,475,462,760,2423,572],[591,589,2429,881],[853,856,857,855,1141],[2823,2824,623,858,854,763],[17,2706,2450,2772,2820,2821,2825,474,475,2822,761],[1015,1013,1016,935],[2319,1182,1221,2388,225,1195],[1711,2169,2774,1207,244,2828,2130,2541,2644,2389,2262,54,1203,2578,1180,265,1188,2273,1961,192],[2378,2156,2086,1522,1216,2379,2262,54,1182,2536],[1220,2830,2169,2829,228,1221,2319,136,2541,2389,87,1352,1203,265],[2831,2376,2397,1216,2086,2378,142,1238],[2137,2557,167,1203,1425,237,1711,228,1224,1190,183],[2301,1220,2313,2377,2114],[2832,2833,2834],[2835,2373,2115,2262,78,1214,2833,1216,2830,2130,2774,1182],[330,335,333,17,20,2827,607,609,1733,1011,27,2836],[582,1016,937],[2834,2802,2833,1219,179,2793,1227,1423,182,2717,1186,2262,78,2379,1216,1182,2387,226,1689],[2834,2839,2073,2303,2557,2793,2247,1219,171,2396,2319,137,2807,69,1307,2790,1206,271,227,244,1195],[2840,2373,2394,2115,2377,2262,1585,1808,1214,119,121,116,1425,1422,118,162,2086,1363,1206,1216,233],[330,335,333,474,475,476,2838,770,772,2841],[179,2793,1203,1223,1423,143,182,1186],[1214,1216,52],[265,76,1182,2079,263,1455],[2802,1219,2843,1225,2844,2217,2845,2376,1223],[2793,193,1219,1203,2319,137,134,2118,2086,1216],[2846,2073,2303,2847,1474,1225,219,2844,171,2389,2376,2217,1711,1570,2319,2812,2381,1223,1207,1583,76,168,243,2378,1182,2790,2079,170,1193],[2833,2557,2073,2303],[1214,2313,2286,53,2377,1182,1248,263],[265,2850,2217,2845],[2849,2802,1219,2851,1203,1223,2361,2376,2397,143,1248,1585,2377],[1214,2286,2319,1219,1223,183,2850,2558,236],[2853,2217,2319,1219,1223,183,266,2558,1505,236],[2854,2376,1214,2313,2377,2114],[2848,2849,2852,2073,2303,2855],[2115,2377,1585,119,1425,2379,2319,116,2849,2843,192,1223,1189,1224,265,228,1708],[2856,2373,2115,2377,1585,2379,119,2319,1423,1425,118,2790,170,2857,1214,2376,1223,2845,1384,2617],[322,689,690,2439,2858],[2849,2793,179,1423,1203,182,1186,143,1222,2139,2169],[2374,2169,1216,2095],[2376,1214,2313,2377,2114],[2861,1222],[1214,2313,2377,2386,1423,2862,1733,2802,1203,2361,237,1513,1248,1711,61,128,1207,243,1193,201,1678,293,1673,2384,2400,1659],[1733,1214,2286,53,1182,2079,2864,265,2850],[2389,2862,1203,2361,87,1455,2079,1182,2388,2299,1445,163,2381,1583],[1733,2802,1219,2860,2862,2863,2865,2389,2102,2095,1206,2169,2799,233,234,1433,2866,265,2845,76,1455,2379,2286,87,2151,2079,169,1585,1961,2381,2377,154,266,1658,187,1757,93,1759,2037,2384,2398,1498,1334,242],[2867,2394,2115,2377,1585,2550,119,2553,1423,1425,116,118,2816],[330,333,2859,612,886,888,772,2868],[1216,2374,1221,231,65,1457],[2802,1219,2793,1423,179,1203,182,1186,143,2480,2381,2379,191,2079,1182,2156,2169,1249,2799,1583,1207,1221,169,163,228,1277,1188,2723,196,183,192,1661,1952,199],[1733,2802,1219,2793,1423,179,1203,182,1186,143,2480,2381,2379,1677,2392,191,2386,1930,2870,2871,1180,2377,78,85,1182,2774,2378,86,2086,1307,2790,1362,1708,1206,250,252,271,228,243,1404,1221,281,185,130,131,1717,1556,98,189,1657,1264,187],[192,2353,2378,2799,1238,234],[1733,2802,1219,179,1203,2872,237,167,2793,1423,182,1186,143,2480,2379,1677,2392,191,2386,2873,1188,228,236,1221,1190,2374,2395,2169,128,130,1206,1689,2378,2156,233,243,252,1307,1182,1457,1508,271,2079,286,196,301,1404,1420,281,276,1719,1721,162,187,1556,1314,250]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk7 : checkLearnList db 2775 learnChunk7 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk8 : List (List Nat) := [[1219,2793,1423,191,182,179,1188,183,192,2353,1190,1952,2378,225,199,1249,1404,2723,185,1661],[1733,2802,1219,179,2793,1203,1423,2386,182,191,1677,1186,2392,2379,143,2480,2381,2872,167,237,2874,66,1206,233,2875,228,236,243,1221,1190,2395,2169,128,130,1689,2378,2156,252,1307,1182,271,2079,1404,1180,281,1717,98,1657,187,1314,131,250,1556],[2378,2086,2377,1585,78,2802,1930,1216,250,85,86,1453,1708,91,228,243,1221,129,131,1190,1556,271,189,1437],[1585,2379,1182,2774,2378,1718,102,2086,1206,233,2790,1307,1733,2802,1203,1445,237,301,227,1190,1221,271,2395,1437,1722,2723,236,243,1453,300,1405,294,2001,1701,278,276,1457,1716,2384],[1733,2876,2115,78,2377,1585,2379,1182,2774,2378,2086,1206,2373,116,119,1423,191,1676,121,2802,2480,1307,2790,2877,233,170,1253,1508,2383,2391,196,1718,102,2878,224,265,267,1453,1300,242],[2115,2377,1585,119,1676,121,2384,2392,1668],[233,1585,2379,1182,1733,2802,1203,1445,237,227,1190,271,1437,200,2723,243,278,286,1556,1420,162,2399,276,1672,1716,2400],[1733,2802,2876,2373,2394,2115,116,2377,78,1585,2379,119,1182,1423,1676,2774,191,121,2378,2480,2086,1307,2790,1206,170,2877,233,2879,85,1453,91,2880,1343,2881,224,263,1221,129,1190,271,1404,1437,267,2723,1278,243,122,2001,1314,250],[1219,2862,1930,1225,2844,166,1221,2374,2395,2169,2812,131,1206,1689,2378,2156,86,168,170,1522,1708,1461,2379,288,1182,1193,2079],[1733,2802,2882,2883,1219,1214,53,2286,1182,2774,2378,2086,1206,233,1508,1522,1307,2079,1474,2386,1423,219,2313,2377,1253,2383,2391,1663,2862,265,236,1203,2723,301,1461,162,1464,1664,61,308,1881,1957,2400,276,1716],[1733,2802,1219,2882,2862,1253,1214,2383,2391,2313,2286,53,2377,1182,2774,2378,56,1718,2884,1513,2850,1505,61,300,1673,2384,2400,1659],[2885,1733,265,1203,87,2802,2882,2883,236,85,66,1206,233,1219,2862,1474,2378,2156,1307,1522,1182,2723,2079,1461,1180,162,2386,2313,56,1464,1423,1188,61,219,166,1881,1221,2400,2395,131,1462,1261,154,2383,2391,1278,1716,1663,301,276,1664,1957,308],[1733,2802,2882,2883,2885,66,1206,233,2389,2862,85,265,236,1203,87,2886,1249,2774,2723,1182,1461,2388,2299,162,1445,1464,2381],[1219,2378,2156,86,1182,1505,2079,56,2353,1180,1184,2377],[2389,2862,2802,1203,87,2888,2169,1249,2774,1221,1182,228,2388,2299,78,2723,1445,1461,2381,162,1464],[2882,1733,2802,2883,2885,66,1206,233,2887,2889,224,2845,1221,2379,2169,1522,2378],[2826,17,2706,2450,333,330,2837,2842,2869,611,610,1733,1018,1019,2802,771,2882,2862,2890,2373,2115,1214,2377,85,2389,1585,1513,2379,119,121,2845,1423,1445,1226,182],[17,18,587,2742,2768,2770,1027,998,679,2424],[1851,2080,2079,2377,1180,2386,2286,1424,1351,61],[462,679,572,2424],[475,476,462,2893,2894,1122,1123,888],[1203,143,2379,2804,290,2849,1216,2387,2374,2086,1689,1207,2378,1238,1583,190,163,1180,1258,78,68,1182,1711,226,258,1600,1947,245],[2849,1180,1654,190,2594,1282,1279,249],[2849,2804,1733,2802,1960,179,2793,1203,1423,1425,290,2386,182,183,192,1677,1186,2392,2379,143,2480,2381,2896,2897,85,2351,228,68,1190,1600,1206,129,174,245,1279,1947,252,258,1185,1258,2378,163,1583],[1733,2802,2849,2898,1219,2115,2377,1585,119,1423,1425,118,192,2086,2790,1216,170,85,1224,1708,228],[1225,1216,166,174,2387,2086,1689,2378,2763,1249,68,289,1711,1708,171,265,1425,1600,183],[1206,1207,2374],[2901,233,1733,2802,1960,1216,2900,2086,1219,1226,2378,118,265,1249,1505,289],[1203,87,2901,168,2378,86,2790,1600,170,79,1193,1182,2079],[2901,168,233,85,265,288,2903,2799,169,1180,1193,2386],[2901,86,2903,1708,243],[2901,233,1225,166,2905,1249,289,1505,1600,183],[2378,86,2790,2791],[1708,2169,1225,1733,1583,1656,163,283,1258,254,176,1639,2400,160,1703],[2899,1795,2804,2902,93,2376,2389,2901,233,1225,168,1960,174,1733,2802,1219,166,2904,2906,76,262,2907,2169,1249,2799,289,169,1505,1708,2791,183,243,1185,1190,1193,171,244,2386,182,1867,1621,1180,1186,1195,164,87,2377,68,263,1439,2391,2908,2381,1641,1642,254],[2892,17,2901,689,690,679,29,591,881,2424,2804,2899,233,1225,2909,2115,114,2377,1585,119,1423,1425,170,118,1185],[2892,17,2895,2910,624,590,856],[1219,2793,1423,2386,182,1186,2379,1229,1290,2377,2079,1384,1182,78],[2375,2396,2319,2802,2379,1294,1585,2377],[2373,2394,2115,2377,1585,2379,119,1290],[2397,2376,2378,142,1238],[2397,2376,1585,1808,2379,143,2381,1421],[593,623,2913,2914,2912,1219,1220,2915,2086,2790,2916,2377,2213,1229,182,2379,1186],[2917,1733,2802,2901,2912,1219,589,179,2793,462,2893,1203,1423,2424,2386,182,1677,1186,2392,2379,143,2225,1230,2480,2378,2381,2086,2790,2329,1654,1655,170,252,1180,2400,163,1293,2079,1673,1349,2383,1182,1247,1303,79,232,242,1190,1277,244,301,1646],[2115,2914,2377,589,1585,1808,119,121,1676],[2917,1733,2802,2919,1219,2901,589,462,2893,1220,2424,2376,2397,2915,2916,2718,2086,2790,2329,2213,141,1186,1216,235,2386,2379,143,233,1180,1203,1421,1961,2079,224,2381,266,1182,1446,1190,82,244,1289,1195,180],[1225,2861,2863,170,2915,1185],[2392,2086,2790,252,1292,2383,2391,1777],[2377,1585,2379,1733,2802,1219,1184,182,1677,2921,2392,2313,1494,241,2901,233,1383,99,2922,2378,2915,1433,163,1583,2381,78,1182,2799,226,234,1249,2169,2079,1290,1514,1203,1445,237,235,1190,1955,271,210,1382,1297,2383,2391,1465,1511,1954,220,73,242,247,243,1774,1673,1678,174,2400,201,1288,1956,246],[2392,2387,252,1507,1288,187],[2901,2377,1184,2921,233,1585,2379,2313,1733,78,1182,2079,1290,2802,1219,182,1677,2392,1494,1383,241,99,2922,2378,2169,2799,234,226,1238,2923,266,1190,171,244,2924,1955,210,1297,2383,2391,1511,1954,247,243,1678],[1733,2802,1219,2901,2377,78,2313,1585,1184,2379,2921,233,2925,2389,2376,2095,85,1433,163,1583,2381,1453,91,1338,1382,180],[2863,2376,2915,1216,2086],[2384,2400,1497],[1680,1501,307],[2299,1850,2381,2928,1733,2802,1186,227,2927,235,1219,182,1423,1447,1498,300,1679,293,1495,266,1190,171,244,2929,2392,2924,1494,241],[1505,1961,183,237,1190],[1219,1339,1499,180],[2926,1229,2901,2927,233,1383,108,1733,2802,2932,2286,2185,2379,1186,1585,2299,1219,1307,2790,1850,235,227,2381,2928,2930,2397,141,1495,2931,266,1190,244,146,1493,1506,2392,300,2929],[1733,2802,2926,1229,2379,1186,227,2927,235,2387,2933,2932,157,2378,1585,2901,233,2915,1433,154,1509,281,2799,234,1238,2286,1180,169,1249,1383,108,1219,182,2185,2299,2384,2392,1498,300,2929,244,1190,183,271,1188,1496,236,187,279,1301,1503,2391],[265,236,1203,1188,237,183,1190],[1733,2933,2802,2932,157,2378,2926,1229,2379,1585,2901,2927,233,2915,1433,154,1509,281,2799,234,1238,2286,1180,169,1249,1383,108,1219,1186,182,2185,2299,235,227,2934,1494,241,2924,2935,1504,300,1680,160,2929,244,1190,271,1496,187,279,1297,1503,2391],[1733,2802,2932,2901,2927,233,2926,1229,2286,2185,2379,1186,1585,2299,2933,157,2378,2915,1249,1433,154,1509,281,2936,1955,279,1496,271,225,1190,1658,237,2381,1203,1444,264],[2917,1733,2802,2919,1219,2918,2920,851,858,854,771,2926,1229,2379,2286,2299,2185,2937,2376,2151,2381,2928,1498,91,1338,1382,180],[2706,2450,17,2826,2891,2892,2911,2917,2938,592,851,858,854,773],[694,692,680,941,932,2490],[2377,78,1184,1217,191,265,1352],[2388,1180,2273,1248,265,1445,191,1184,2453,1218,168,174,1333,1609,82],[2313,2144,61,2453,2799,1422,2599],[2379,1351,2381,2203,2778,193,1851,2396,1189,2941,2094,2942],[2778,193,1425,1851,2944,179,181,183,1217,1180,2073,78],[2169,2799,2599],[2778,193,1425,192,2901,2379,2203,1351,2113,162,2943,2945,2389,2262,1180,2946,2378,1307,1354,2790,200,2453,1333,1218,103,170,1353,90,303,2228],[1851,2396,2849,2778,193,1425,192,1889,2947,1186,2299,2901,245,1217,179,263,264,1189,1312,2190,2094,2381,2807,2377,2941,168,2313,1354,1184,1370,1333,1551,2378,170,107,196,2799,2946,1890,1712,243,290,262,1380,1601,274,248,159,1710,269,1886,1884,148,2393,212,1554,1399,2401],[2385,2393,1713],[2450,2849,2939,2706,2901,2940,616,468,469,470,458,1131,1851,334,2778,2396,769,193,1425,192,1889,245,2947,2299,1186,2948,2389,2376,2262,54,87,1180,1351,181,2946,2381,72,1189,2378,2190,1307,2790,1227,2807,200,170,174,1333,1610,103,113,1353,303,269,1888,2228,2390,2949,1709,1397,259],[331,560,563,318,1129,1128,473],[2706,2939,2951,2450,2940,616,2950,2834],[2939,2706,2450,2951,2940,616,2952,469,470,458,2373,2115,1131,2377,2262,2778,1354,1214,193,118,1425],[581,1733,2377,2197,78,1354,1182,2378,2169,2774,2799,2946,1218,769,226,1227,1883,249,1881,174,1889,1563,266],[579,581,681,878,869,321,1130],[884,459,2426],[2849,1733,190,2946,1248,2378,265,1354,1203,2453,193,1218,1425,1676,192,174,1889],[2849,2901,1180,2386,2313,2144,1475,2453,1249,192,200,1218,1889,1193,174,243,1676,1711,171],[2849,1733,2379,2954,2958,190,2946,2957,2378,86,1354,1889,2229,2453,193,1218,1676,174],[1733,1354,1184,2378,2169,2799,2946,1218,170,1890,228,1227,1883,249,1881,174,1889,1563,266],[190,263,1180,1182,2386,57,1475,1676,192,174,1889],[2849,581,1733,769,2959,2299,2960,2377,136,1186,2190,1227,2807,265,2961,1248,54,1180,2946,86,1889,2229,174,193,1676],[1354,1184,2378,2692,2169,1218],[564,2956,1733,2962,460,2426,1851,2778,193,1425,2963,2377,2114,2096,2169,2453,2095,2299,2094],[2377,2313,1354,2960,1214,2378,85,2799,2946,234,1455],[233,289,1889],[2426,2440,2490],[2901,2386,2144,1475,2169,1249,2946,200,1218,2966,1193,174,288,1513],[1733,174,1676,1513,171,265,1711,1227,228],[2964,2862,564,2956,579,581,1733,2901,769,2965,2967,2804,233,2960,136,2968,1180,1214,2946,86,1889,2969,1218,2453,130,2299,1186,2151,1182,2190,181,1224],[2862,1214,2313,2144,2377,2169,2799,1222,234,2361,1248],[564,2964,2862,2970,460,2426,2778,2971,2095,2169,2799,2946,1222,234,2361,1455],[115,182,1186],[1883,1637,249,174,1881]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk8 : checkLearnList db 2875 learnChunk8 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk9 : List (List Nat) := [[2939,2706,2450,2953,1733,564,581,579,2955,2956,2972,2394,2115,2377,1354,2378,118,2799,1475,1425,119,2558,228,2973,1224,171,2974,769,473,460,2553,1130,193,2778],[324,325,327,2208],[615,468,470,942,939,334],[472,468,1127],[1229,1891,2379,2381,1620],[2377,2313,2470,167,1213,78,1189,1236,193,171,226,1203,1885,1190,266],[318,331,329,2978,768,945,2979,2377,2313,1354,2378,2169,2799,2946,1218,2980,2862,1214,85,2118,1455,2319,1223,76,263,1182],[473,471,945],[2394,2373,2379,119,1290],[2981,2373,2115,2377,1354,118,1475,2983,2299,2973,1213],[2706,2976,2975,2939,2450,2977,329,331,2982,2984],[1733,2197,2259,468,614],[2197,2115,2379,2225,1230,1218,2378,2144,2086,1354,2790,1180,2237,170,1475],[2197,2115,2299,2189,2378,2169,2799,1230,1218,2763,2192,2089],[2197,2115,2988,2225,1218,2379,1230,2378,2790,170,1475,334,167,192,1889,943,470,2987,614],[1733,321,2197,2115,2986,2988,2379,2225,2319,1230,1218,2378,2144,2086,1354,1180,2114,2087,2599,1676,1359,174,2989,2834,1214,614,2440,86,2251,1223,1621,76,237,1182,2235,263],[2389,2381,90,113,1613],[1354,2377,2115,1307,2086,2460,2901,2395,129,128,2723,1551,196,223,2991,1645,281,1404,271,225,1190],[1851,2774,2378,1733,2396,2460,2379,1351,2381,2389,2203,86,1405,2144,1354,2377,1180,181,2115,2156,2778,193,199,1676,1372,273,2992,1221,1218,2190,228,167,2526,1708,265],[2774,2144,2378,1354,2377,1180,181,2115,2396,1226,1733,265,1706,269,1372,205,1307,1505,200,1551,263,2086,2460,2379,2901,1218,1225,2395,129,233,1722,1461,217,131,162,1283,1694,2383,2391,2384,1701,1572,276],[265,228,224,1708],[1733,2901,468,459,614,2426,1851,2396,2774,2460,2378,2144,2156,2379,2203,2086,1307,1354,2377,2115,1180,2094,181,2389,86,2993,1226,265,263,1706,1505,90,269,200,1372,1551,205,2994,169,2995,1221,129,128,1722,1708,233,1461,131,162,1705,2383,2391,1701,276,217,1694,1572,2384],[2985,2706,2976,2975,2939,2450,2990,2996,768,767,2068,994,2426],[2985,2706,2976,2975,2939,2450,2997,473,469,471,614,1026,1023,943],[471,472,1126],[2377,78,2313,1354,1213,2378,2470,2169,1218],[1229,2379,2299,2378,2144,2095,1354,1180,1213,136,190,179,2470,1186,1248,2190,1227,2935],[3000,3001,2169,2946,2096,1180,2114,2313],[2377,1354,2378,2946,2553],[2862,3003,1229,1891,2381,2151,1214,61,57,1676],[3002,2373,2115,2983,2377,78,1354,1213,118,2973,1475],[2706,2976,2939,2450,2975,2985,1733,2998,329,331,565,318,562,2999,767,473,1130,3004,3005],[330,335,333,2977,687,683,932],[2901,2580,2169,2669,2588,2376,2118,2319,1223,179,2799,1733,78,1182,226,1224,168,2389,1570,2381,1583,85,2377,2313,2178,1249,2849,1184,1551,170,196,1890,1277,243,163,1666,1644,1186,281,193,1425,1676,192,174,223,1925,1687,279,1656,271,286,1262,1343,100,2384,2392,1271],[2580,2169,2669,2377,2588,1354,2389,2376,3008,118,1425,119,193,1644],[2862,2377,78,2313,1354,1214,2378,85,2118,2946,1455,2319,1182,263,1223],[2862,2453,162,2599,1218,1282,168,233,1461],[1733,3009,3010,2862,2901,2378,2144,2086,1354,2790,1180,1214,136,2251,2389,2118,86,1223,1513,1570,76,2381,1182,1464,181,263,2229,3011,1186,2190,1224,168,169,174,1551,1282,223,233,237,1684,1711,250,243,2001],[1733,3009,3010,2862,3012,2169,2946,1218,1180,52,2313,136,2602,2251,1223,2118,1455,76,263,1182],[1733,322,335,686,687,685,579,1135,3009,3010,3013,2115],[688,684,931],[2939,2706,2450,2976,3006,333,335,330,3007,3014,3015,614,468,470,928],[2778,193,1423,1851,2079,2386,1180,2377,1585,2203,2396,2379,1351,2381,2480,1189,2901,1354,2378,2169,2629,118,1188,243,1666,281,78,1217,263,265,2799,2178,191,1889,245,1665,113,1552,196,1712,262,290,1555,1678,269,247,1323,1561,2383,2399,124,212,1487,1283,1731,1884,101,250,158,1762],[2901,1851,2079,2778,193,1423,2386,1180,2377,1354,2396,2378,2169,2629,118,1188,243,1585,2203,2379,1351,2381,2480,1189,78,1217,263,2799,226,1249,2178,289,266,1712,1563,196,245,1552,1665,113],[1851,2079,2778,193,1423,2386,1180,2377,1585,2203,2396,2379,1351,2381,2480,1189,78,1217,263,1354,2378,2169,2629,118,2799,226,2178,2901,1188,243,3018,3017,233,237,1712,1637,196,245,1552,1665,113],[1423,2386,1180,2377,1354,2378,1249,2169,1585,1580,1422,164,162,1323,1568,269,259,1555,1190,271],[1851,2079,2778,193,1423,2386,1180,2377,1585,2203,2396,2379,1351,2381,2480,1189,78,1354,2378,2169,2629,118,2799,226,2901,1217,3019,167,170,1890,243,1666,281,3020,174,1889,1563,266],[1851,2079,2778,193,1423,2386,1180,2377,1585,2203,2396,2379,1351,2381,2480,1189,78,191,1316,1437,123,211,271,1190,1563,237,245,1227,1557,2474],[1851,2079,2396,2778,2901,193,1423,2386,191,1180,2377,1354,1585,2378,2379,2203,2169,1249,2799,1351,2629,226,2381,3021,85,1453,91,1553,247,3022,168,1561,124,212,204,1674],[2313,1354,1180,1214,2378,85,2799,1455,226,234,263,1227],[457,467,466,465,464,1127,1133,1851,334,327,575,2396,2079,768,3023,3024,2377,2115,1180,1219,2386,2175,1423],[466,465,3025,1733,550,576,577,2284,767],[936,1134,575],[1585,2379,1733,78,1182,226,2178,1354,2915,2378,2313,2802,1216,2109,1458,233,234,1188,2385,2393,101,1238,243,236,1667,2001,113,278,1421,1445,237,266,1190],[1733,2901,1354,118,1188,243,1666,281,2378,2799,1585,2379,2313,2946,1180,78,1182,226,119,1676,121,1475,2178,1249,2915,1671,1665,113,1583,1685,163,223,1586,1300,162,247,1672,1678,249,244,1669,1190,124,212,271,1674,1437,204],[203,245,1437,1563,271],[233,2474,1227],[1733,2802,1671,2901,2313,1354,1585,2378,2915,2379,2169,1249,2799,2946,2629,1180,2880,118,119,78,1475,1676,1182,191,121,226,2480,1343,3028,85,90,1453,91,3030,3031,3029,168,174,1437,1563,271],[1733,2802,1671,2901,3032,2377,2114,2115,1219,2629,2793,2470,2169,128,1423,2378,2144,1188,2480,182,1307,1180,200,183,130,1186,2079,1551,1563,2379,1182,185,225,81,1555],[2313,1354,1585,2378,2379,2946,1180,3024,78,1182],[2379,2151,1186,130,2190,1563],[2802,2377,2115,1219,2901,1218,128,1188,2723,183,1551,185,3035,1182,2299,81,129,1555,1190,225],[2802,3034,2377,2115,1219,2862,1214,1180,2079,2946,2378,1307,2790,3036,170,166,1475,1423,183,171,1190],[2939,2706,2450,3016,464,465,466,467,457,3026,1671,333,335,330,3027,1733,576,2802,937,3033,3034,2377,2115,1219,3037,2386,2175,1423],[471,459,2978],[1138,1111,458],[693,469,672,627],[3040,470,461,1140,1128,694],[3042,2490,458,1116,2940,568],[3041,3042,2490,3043,1112,317,320,597],[3040,470,461,626,1140,1128,674],[3039,3045,473,2982,942,2345],[2345,667,599],[2396,2313,1354,2185,2378,2169,2799,2946,2980,1290,1218,2379,118,2299,1186,1475,1213,182],[2778,1851,193,3048,2377,2115,1229,2185,1469,2379,87,2386,2144,2383,2399,2299,1475,1217,192,179,263,1376,1189,265],[2313,1851,2396,1184,1220,2203,2299,1186,1213,182],[1851,2396,2313,1354,3050,2983,118,2299,1186,1475,1213,182],[2450,2706,2939,3038,3044,3046,1851,2396,2778,2490,468,458,1116,3047,939,19,768,3049,3051,2377,2115,1229,2185,1220,2379,87,2386,141,2299,1186,1603,1217,264],[2450,2706,2939,3038,3044,3046,2490,3052,626,1112,317],[3038,2939,2706,2450,3044,3053,469,626,638,19],[3038,2939,2706,3054,464,466,467,457,1112],[458,569,559,2425,2423,869],[860,694,673,596],[2804,2778,290,2901,233,1851,2379,2203,164,1351,1590,1879,2381,254,258,1190,271,1571,285,1963,263,1217,2526,85,280,1642],[263,265,1701],[1890,2313,1354,2378,2946,1180,78,2178,1851,2799,226,1249,2169,2396,2901,2804,233,2778,276,3058,1186,280,1700,3059,1217,2376,90,87,85,93,1879,1351,1565,254,2381,2383,1642],[2778,193,1425,192,1867,2804,189,1960,2901,233,1851,1733,1354,2378,118,2169,2799,1184,1551,1218,226,191,196,170,174,1868,3060,1793,179,183,1600],[2377,2115,1218,1224,2453,2190,1186],[2386,170,1180,1689,169],[190,169,1707],[243,288,2351],[1960,2377,2115,1551,223,196,2396,1733,1793,3062,276,174,3063,3064,1193],[2901,2804,233,2778,1851,193,189,1425,192,3061,2377,3065,3066,181,1180,1193,2386],[2203,164,1639],[1733,2313,1180,78,1851,2396,2804,1793,1226,276,263,265,262,1505,1571,118,282,1965,214,285,1906,1190,2400,171,1867,3068,1186,280,264,3059],[1960,2901,2804,233,3067,1225,174,168,1851,2396,2778,1733,2313,1354,2378,2169,1249,2799,2946,289,226,1180,3065,2178,78,1666,1193,281,170,3069,182,1186,2379,2203,1351,2381,2526,263,265,262,1505,1571,118,183,282,186,1551,1190,223,171,1867,3068,164,2400,1323,1906,269,276,1327,1562,2382,2391,1564],[2901,1180,1193,2144,3065,1249,289],[2381,2804,262,265,1851,263,2086,2396,1571,1958,282,113,2513,1612],[2804,2378,1307,289,2995,1851,263,276,2086,1689,2778,290,2901,233,2379,2203,164,1351,1590,1323,303,269,1888,2390,297,3059,1964,2391,280,251,3072,79,76,1190,1648,258],[276,280,264,3059]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk9 : checkLearnList db 2975 learnChunk9 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk10 : List (List Nat) := [[1851,2396,1733,2804,2778,2901,233,3067,1225,168,3070,2377,3063,3071,2946,2378,1307,289,1793,1226,3074,1186,265,2351,128,1960,174,276,169,263,2115,1551,223,1707,267,1795,1867,3073],[2804,2778,2901,233,3067,1225,168,3070,2377,3063,3071,2946,2378,1307,289,1851,1733,1793,1226,276,263,265,262,2995,3075,171,1190,79,1571,282,285,1965],[3057,2901,1113,1139,2804,317,320,1851,2778,233,596,3067,1225,168,3070,2377,3063,3071,3076,181],[3056,3077,859,878,885,461,2428],[470,458,1110,570,2428,2425,667],[595,928,24],[2299,78,2379,1229],[1733,2901,2373,2144,3000,2169,1249,1229,1218,2966,57,174,1676],[1733,3081,2901,233,3082,1213,179,2793,1203,1227,290,2190,225,1195,2185,3048,2377],[2373,2968],[2706,2939,3038,3055,3079,2450,3078,1733,2901,2804,459,461,233,1139,3080,19,2345,767,3081,3083,1225,3084,1213,166,1227,265,1513,174,1889,1563,266],[595,2428,24],[2450,2706,2939,3038,3055,3078,3079,3085,1108,472,3086,19,2345,2427],[458,2778,1852,1733,2901,598,2423,2197,2988,2115,2379,2203,2225,1469,1230,1220,1218,2383,2399,164,2144,193,168,167,3063,1647,1180,1676,1551,1475,301,174,223,192,3064],[674,667,940],[2377,2178,2313,1212],[3090,2115,1228,1218,2144,2374,1212],[3091,1475,2386,170,1689,2790,2395,2599,2378,1325],[193,167,192,1676,1889,174],[2778,1851,2378,118,2799,1220,226,142,1637,1889,237],[2778,3093,1851,2396,1733,265,1513,174,3094,1354,2790,2377,170,2115,1603,1220,264,2203,1186],[2778,2490,1852,3078,468,458,3088,3089,1117,3091,3092,3093,3095,1226,166,183,1227,1190,237],[3055,3038,2939,2706,2450,3078,3087,1852,2490,3096,595,637,31,671],[2939,2706,3097,460,471,469,473,3055,3038,2450,1109,3057,3080,19,2345,2427],[469,693,672,596],[3055,3038,2939,2706,2450,3097,473,469,471,3098,1852,3099,595,637,3089],[3038,2939,2706,2450,3055,3100,464,466,467,457,1108,1113,883],[469,470,458,1122,1124,688],[686,2510,627],[3103,626,638,19],[3102,3104,466,467,457,1119],[2893,2670,599],[3105,332,328,3106,603,602,686],[458,470,469,686,687,1123],[928,598,678],[2373,2144,1218,2169],[2901,3000,1218,1229,2169,87,2378,1508,1307,1354,196,128,1551,2723],[3081,3110,1213,179,1203,3111,2115,2983,2377,2973,1354,1475,118],[1733,3081,3083,3112,2470,1213,2373,2144,54,52,2129],[1218,1220,2374,2376,126,1216],[3110,1213,3114,2115,2983,2377,2973,1354,1475,118],[1220,2915,2086,1354,2790,2213,170],[1733,2704,468,470,464,3108,3109,2345,3081,946,3113,3115,3116,2373,2115,2983,1213,2377,2973,1354,1475,118],[686,687,685,668,1121,319,457,596],[2705,595],[2374,2169,2378,1354,2377,136,1229,1223,2217,126,1216],[1733,3081,3110,1213,179,2793,1676,3120,1218,2983,121,1620],[3081,3110,1213,2395,2169,3120,126,1689,2378,224,235,1354,2377,128,1229,1188,2379,183,1644,1190,237],[1733,3081,3110,1213,3121,1225,3122,1218,2115,2983,2377,2973,1354,1475,118],[2144,54,52,2129],[3124,1354,1184,2378,3063,2946,2178,1290,2129,2217],[3124,1213,2793,3125,2377,3063,1180,1475,2212],[3126,2373,116,1213,179,115,1223],[3081,1226,1213,265,2313,2144,52,2377,136,2799,1229,2379,2217,57,1186,1216,1621,2190,234,237,1238,1190,266],[2915,1203,1223,2319,137,2644,1190],[183,266,1505],[3123,1733,3081,3127,3128,166,1354,1184,2378,3063,2946,2178,3129,265,3130,1190,171,1621,1290,2644],[3123,1733,3081,3127,3128,166,3131,2377,1229,3063,1180,1475,2946,183,2378,1190,2086,171,2644,1203,1621,265],[3123,1733,3081,3127,3128,166,3132,2386,2313,2175,52,1475,2377,183,1229,1190,2644,1203,1621,265],[1733,3119,19,2345,3081,625,688,684,946,3123,3127,3128,3133,2115,2983,2377,2973,1354,1475,118],[2450,2706,2939,3038,3101,3107,3117,3118,3134,466,467,457,1120,1118,688],[1852,2893,1027,2670,598],[328,3136,1852,686,881,596],[1437,1432,189],[1851,2079,3110,1180,2377,1585,1354,2378,2169,1218,119,1423,1733,78,2880,2915,2396,2379,1351,2381,2480,1344,211,123,2901,118,1188,243,1666,281,2178,2799,226,2481,2389,85,1453,91,1249,2778,3138,271,1190,244,237,1678,247,1300,196,1277,122,163,1301,2383,1323,303,90,1675,1670,300,307,1600,1599,245,189,1557],[1733,1851,2079,3110,1180,2377,2901,1354,2378,2169,1218,118,1188,243,1666,281,78,2178,2799,226,2481,2915,1585,2379,1351,2381,2389,85,1453,91,119,1676,1423,2880,1249,2396,2778,2480,1344,123,211,3139,2474,1557,203,1437,271,1190,244,237,1678,247,1450,1300,269,196,1323,1277,2383,122,1301],[1851,2079,2396,2778,1733,3110,1180,2377,2178,78,1354,1585,2378,2915,2379,2169,2799,1351,1218,226,2381,119,118,2481,1423,2389,85,3140,1225,1505,237,1190,266,1226,1445,182],[1445,1600,300,1675,303,1323,2383,2399,164,1558,1957,280],[2901,3141,168,1851,2079,2396,2778,1733,167,193,1423,1676,2386,191,170,3063,174,1890,1689,2790,2377,2178,78,243,228,2395,2378,2915,1585,1216,1666,1249,2379,85,281,1351,2381,2480,1453,1219,91,118,1437,271,1190,244,1678,247,1450,3142,269,1323,2383,2399,1298,1698,113,210,122,1591],[3143,3141,1851,2079,2396,2778,1733,1219,1226,2373,2115,114,265,2377,2178,78,1513,1354,1585,174,121,2378,2915,118,2379,119,2799,1475,1505,1351,226,170,266,2481,1190,2389,237,1453,300,1675,303,1323,2383,2399,1298,1698,113,210,122,1591],[0,1160],[3145,3],[3145,1161,1165,1],[3147,3146,3145,4],[3148,3147,1163,1164,9],[3147,3148,3145,3146,1167,1173,7],[3147,3145,3150,1177,2],[1249,1307,2378],[3152,2901,2677,2679,244,225,271,1190],[1302,1306,2377],[1204,1205,2373],[3146,3145,3148,3147,13,2901,3152,3154,243,2723,3155],[2386,2175,1423],[2901,3141,168,3144,166,1851,2079,3143,2396,1733,1551,185,3157,1180,2377,2178,78,1354,1585,1184,2378,2915,2379,170,182,2169,2799,2481,1351,1890,85,2381,243,1513,2526,174,223,3130,1559,1190,247,244,1678],[3146,3145,3149,3148,3147,5,3151,6,3156,3150,3153,10,1172,2939,3038,3101,3135,3107,1852,1851,2778,328,3137,1733,3136,601,3119,3143,3144,3141,2079,166,3158,2373,2115,114,2377,2178,78,1354,1585,2378,2915,118,2379,119,2481,1475,1351,1676,2389,85,170,182,2381,174,1453,1505,2526,300,3130,1675,1190,303,237,1323,2383,2399,1298,1698,113,210,122,1591],[2082,2287,2377,2378,2144,2115,2086,2278,1180,2147,2379,2299,1186,1215,125,1218,1185,166,170,1475,2212,1226,134,224,1200,1216,2389],[3148,3149,3146,3147,3145,5,3151,6,3156,3150,3159,2706,1815,1172,14,2402,11],[3148,3146,2345,442,3160,602,603,723],[3148,3146,595,598,981],[2144,3110,52,2244],[2376,2915,2086,2698,1216,126],[3148,3146,3162,2345,723,596,1391,2377,2115,3164,1180,3165,1200,1220,2389,191,1475,2212,1218,2374,128,1216,1890,235],[3149,3147,3145,3148,3146,3161,5,3151,6,3156,3150,3159,2706,1172,2345,11,12,3162,3166,599,3163],[3148,3146,3147,3145,6,5,3156,917,918,915,589,592,752,1045],[2377,2115,2386,2286,1423,2319,1230,1219,2378,56,53,2086,2558,128,1185,2213,54,179,1217],[2376,2299,1186,1217,134],[2376,2915,2086,1216,126,1185,2226,3170,2379,143,1239],[3149,3147,3145,3148,3146,3167,3161,5,3151,6,3156,3150,3159,2706,1172,11,12,3168,593,591,1391,2377,2115,3169,1180,2079,2273,3171,1200,1220,2389,191,1423,193,1239,2006,2379,2137,264,2299,1186,1216,2746,2086],[2376,2915,2086,1216,2226,126,1185],[2914,2913,1219,1391,2377,1229,2379,1186,182,1423,1295,184,3173,1200,1220,264,193,1516]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk10 : checkLearnList db 3075 learnChunk10 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk11 : List (List Nat) := [[3148,3146,3149,365,623,624,728,897,904,727,1156],[228,166,1188],[3148,3149,3146,3147,3145,3167,3161,5,3151,6,3156,3150,3159,2706,1815,1172,3172,365,2913,2914,1219,3174,3175,906,907,903,752,1287,2927,2378,2915,2169,1230,1200,2379,2286,2389,235,2299,1585,1233,2377,2185,1294,1245,183,3176,1215,69,71,1799,1241,234,1238,1237,289],[3146,3148,3147,619,620,908,910,2441],[1391,2377,1229,2379,2299,2115,2090,1522,2130,1294,2378,2915,1215,1181,1200,1220,228,2389,1216,234,167,1238,1188,192],[2137,2379,2299,1215,1181,229,234,1516,2338],[167,1200,191,235,2169,2379,2299,1388,2137,2382,2390,3180,69,1814,57,193,1213,1516,184],[3147,3148,3146,1815,365,3178,1391,2377,2115,1229,2379,2299,1393,3179,2442,1287,2927,2378,2915,2746,2169,1200,1220,235,191,1233,1295,3181,622,621,982],[3149,3147,3145,3148,3146,5,3151,6,3156,3150,3159,2706,1172,3161,3167,3177,3182,11,585,12,587,588,981],[3147,3145,371,973,969,971,739],[2862,1200,2389,1214,2386,2313,2286,1423,2319,1219,53,2362,1182,1217,1225,2850,263,2361,1239],[2379,2130,2299,1216,1217,2137],[2389,191,1423,193,3186,2319,1239,1219,190,179,1180,1217,53],[3187,1200,2376,2397,2114,3186,1585,1239,143],[3188,2377,1585,1184,2379,191,1200,2376,2397,143,1239],[3185,3189],[2862,1214,1200,2389],[2373,2115,2377,1585,119,1423,3191,116,191,1200],[3149,3145,3147,3148,3146,3150,5,3151,3159,6,3156,2706,3183,1172,2194,11,12,3184,3192,371,611,612,972,970,3190,922],[3149,3148,3146,3147,3145,3183,5,3151,6,3156,3159,2194,3150,2706,1172,11,12,371,3193,443,444,967,736],[3147,3145,371,576,973,969,971,743],[2286,3157,2319,1219],[3191,2389,191,1253,1184,1475,2383,2391,2377,192,1792,1180,2166,2378,1218,2169],[2915,1354,2377,2114],[3149,3147,3145,3148,3146,5,3151,6,3156,3159,3183,2194,3150,2706,1172,11,12,3192,3194,442,3195,3196,3191,3198,1200,2389,191,3197,1184,1475,1423,618,2377,192,193,1180,2166,2079,190,1218,2006,2374,2137,1216],[3147,3145,3148,3146,5,6,3156,2194,3184,609,606,967],[3149,3146,3145,3148,3147,3150,5,3151,3159,6,3156,2706,3183,1172,2194,11,12,3199,3200,971,972,970,925,924,732],[3198,1200,2389,3191,2144,3110,2169,2844,52,235,1181,1890,2599,234,236,1455],[192,190,2212,1238,1218,2378,2453,1522],[1475,1184,2377,3203,1180,3110,3124],[2115,118,2377,1354],[3148,3146,3147,3145,3200,3198,1200,3202,191,1475,3205,2389,371,5,6,3156,2194,614,616,3204,973,969,742],[3149,3146,3148,3147,3145,3150,5,3151,3159,6,3156,2706,3183,1172,2194,11,12,3199,3200,3198,1200,2389,3202,191,1475,3205,3201,3206,968,617,3204,371,924,742,515],[3205,192,2273,2212,1238,1218,2378,2453,1828],[3149,3147,3145,3148,3146,5,3151,6,3156,3150,3159,2706,1172,3183,2194,11,12,3199,3200,3198,1200,2389,3201,3202,191,1475,3205,1184,2377,3206,968,617,3207,1386,2385,2393,3208,1180,3110,3124],[3149,3147,3145,3148,3146,1815,6,5,3156,3150,2410,897,898,747,915,443,623],[3149,1815,1172,1147,1149,1287,1393,2378,2379,1230],[3149,1815,1172,3211,907,905,1148],[3146,3145,3148,3147,6,2913,2914,1219,3210,366,3212,1391,2377,1228,1229,2378,2379,2286,2086,2299,1212,1215,166],[3148,3149,3146,3147,3145,3209,5,3151,6,3156,3150,3159,2706,1815,1172,2403,11],[3147,3148,3149,3145,3146,3209,5,3151,6,3156,3150,3159,2706,3161,3214,2345,3213],[3147,3145,917,918,915,747],[3192,2378,1230,2379,2286,2299,1585,3191,2746,2377,1219,2114,179,1200,1217,2389],[3146,3148,3147,611,916,914,2443],[3146,3148,3147,3145,6,5,3156,15,3217,1287,2194,1815,3216,3218,443,745,744,582],[3148,3146,3147,3145,3149,3209,5,3151,6,3156,3150,3159,2706,1815,1172,3215,2194,15,3192,11,2407,3217,2086,1287,3219,1354,2278,442,2284,2287,3196,2377,3191,1180,2147,2379,2299,1393,1522,1186,1215,125,2233,750,1159,917],[3147,3145,2345,902,901,900,747],[2386,182,1213],[2377,2115,1220,2376,141,1217,1603,264],[2389,264,1217],[3149,3145,3146,3148,3147,3161,3214,2345,3220,3209,5,3151,6,3156,3150,3159,2706,1815,3178,2410,1391,2377,1229,2379,2299,1393,3221,622,899,2442,1287,2746,1186,3222,3223,3224,1200,2376,142,1217,2137,1541,2387,2226],[3148,3147,2345,909,912,2441],[3148,3146,3149,2345,1815,1172,3211,3226,644,1148,911],[3149,3145,3146,3148,3147,3220,3209,5,3151,6,3156,3150,3159,2706,1815,3161,3214,2345,3225,366,3227,1391,2377,1228,1229,2378,2379,1287,1522,1393,2442],[3148,3146,3147,3145,6,5,3156,15,2194,604,606,605,921,919,980,746],[3146,3148,3147,3145,6,5,3156,15,979,977,748,746,919],[2378,1230,2379,2299,3224,2746,1186],[3145,3146,3148,3147,6,5,3156,15,2194,1815,3229,1391,2377,2115,2114,2834,1200,2389,3230,609,978,976,2442,3231,1522,2379,1230,2156,1182,1217,2094,179,263,1189,1239,193],[3148,3146,3147,3145,5,6,3156,2194,614,980,2068,750],[2378,3231,1230,1200,2379,2376,1371,2384,2392,1286,2377,2114],[3146,3145,3148,3147,6,5,3156,15,3234,1287,1815,3233,2444,920],[3146,3145,3148,3147,3232,6,5,3156,15,3234,1354,2377,2114,1200,2389,1371,2384,2392,3235,1522,1523,2379,105,1230],[1393,2379,2225,2319,1230,2378,2144,1354,3191,2377,2115,2114,1180,1218,1200,1223,190,2087,2389,179,1248,1189,2251],[3145,3146,3148,3147,6,5,3156,15,3232,3237,2194,1815,3236,615,616,729,730,2444],[3147,3145,1391,2377,2114,1200,3231,1287,2389,979,580,579,1371,754,2384,2392,1522,1523,2379,105,1230],[2278,2086,2299,2189,1186,1215,125,2233],[3149,3146,3145,3148,3147,3150,5,3151,3159,6,3156,2706,3228,3209,15,1172,2194,11,1815,2407,3220,3232,3238,3239,1391,2377,2115,2834,2114,1200,191,1475,192,1295,3231,2389,3237,924,923,3164,1180,2273,1248,3240,2379,2225,1239,1218,2361,173,1411],[3148,3147,3149,3146,3145,5,3151,6,3156,3150,3159,2706,1815,1172,3209,3220,3228,2194,15,11,2407,3232,3238,1391,2377,2115,2114,2834,1200,3231,191,1475,1295,192,3241,1522,2225,1218,167,173,1411],[349,350,437,3212],[3148,3146,2345,619,620,3211,913],[3148,3146,3149,3147,3145,1941,1815,1172,6,5,3156,14,350,2345,340,349,3243,3244,440,441,744,1150,746,913],[3148,3146,344,890,589],[1228,2377,276,272,1937,2383,2391,1943],[2679,2054,262,1228,2377,1184,191,2379,2542,2313,2389,2169,2677,1225,1212,235,68,1235,234,226,1190,237,244,1246,161,1847,249,1621,1237,2053,1938,71,219,1859,1956,2391,307,1618,1902,295],[2679,2378,2915,2169,1228,1200,2377,2389,2313,1585,2379,2319,2542,2079,1325,118,1184,1219,2222,191,182,180,1944,1384,1466,212,270,213,2055,2392,3247,2054,265,262,3248,263,1237,166,1190,171,1621,237,1216,68,71,1939,2383,2399,1937],[2377,2395,128,1310],[2389,235,1216],[3249,2086,1311,2383,2391,1389,3250,1185,3251,1200,2376,1216,141,2397,2377,1228,2115,2679,2379,2319,2542,1219,2079,180,1180,1466,2386,56,53,1193,1830,270,59,143,1237,1803,233,262,240,197,1826,2054,1251,1944,1502,226,276,2392,64,289,2026,1319,187,279,1699,1341,154],[2299,2086,3251,1200,141,2397,2376,2377,2115,2679,2677,2319,2542,1186,1219,2079,182,227,180,1180,1466,56,1830,59,1237,290,262,1803,2054,197,276,1944,1502,64,289,1319,187,279,1699,1341,154],[3149,3145,3148,3146,433,439,437,1941,2679,2677,1815,1172,3150,1156,1155,3246,2419,713,636,3249,2086,1311,2383,2391,1389,2377,2115,1228,3250,1185,3251,1200,2376,141,1216,3252,2299,3253,2286,109,1180,1212,1827,2079,169,167,170,102,2031,1310,1944,1423,227,208,201,171,1758,1466,1190,219,175,271,1826,233,243,1902,277,1824,1825,279,242,1341,1504,154,252,1550,1847,272],[3147,3145,3148,3146,3150,3245,6,5,3156,437,438,439,433,3254,355,346,737,735,591,896],[3146,3148,3147,629,630,711,709,2445],[3146,3145,3148,3147,3149,3242,346,344,5,3151,3159,6,3156,3150,2706,3255,3245,1941,1815,1172,3256,435,436,926,1155,706],[2386,170,1212],[1228,2378,2086,3251,1200,2376,1216,2397,1237,233,2379,143,2542,1803,240,1826,226,1883,252,249,1517,2056,105],[3149,3145,3147,3148,3146,5,3151,3159,6,3156,3150,2706,3242,3255,3245,1941,1172,344,346,3257,1391,440,2704,2377,926,927,2115,1228,713,2378,634,2086,3250,1185,3251,1200,2376,2397,141,1216,3258,1295,2213,167,1212,56,59,1425,1237,233,3259,193,57,2319,1803,1186,240,227,1826,1883,252,249,1517,2056,105],[2319,2915,1200,2389,2378,2178,1181,3251,1216,234,226,1890,1238,1239,236,237,1190,266,1217,78,80,2303,1800,193,160,1226,1280,183],[2313,2915,1200,2389,2378,2169,1243,2679,2677,2542,3261,2115,1180,1218,1184,2599,181,191,170,1181,1226,1890,71,263,262,1238,1239,266,2073,228,1190,244,237,1942],[2299,3224,2031,1186,2396],[2169,2115,1218,2387,52,2763,71,1890,1180,181,1226,262,263,1238,1239,266,2073,228,1190,244,237,1942],[2169,3264,1181,1216,2599,234,226,1180,1238,1239,2386,237,1475,1190,183,266,1226],[1243,2679,2677,2378,2915,2169,1200,2389,3263,2379,2542,3262,2377,2115,1218,3265,191,3124,1475,1180,2212],[2086,2379,2453,1185,3251,1200,2376,2397,143,1239],[3148,3149,3146,3145,2679,1815,3150,585,597,595,596,723,2419,1243,3266,2086,1354,2377,2115,3267,2299,3263,1200,2376,2397,141,1216,1217,126,262,2137,1185,1218,1486,1795,170,240,148,1829,59,173,1180,1790,2599,2383,2399,1181,1240,1518,2384,2392,105,154,1791,1789,1788,246],[1711,2073,1190,228],[2915,1200,2379,1186,264,1391,2377,2115,1220,191,1295,2389,2378,271,1241,59,1180,2273,1238,2338,192,1516,1280,184,160,1793,1349,280,287,1519],[2378,1230,2379,2299,2746,3270,1245,3269,2089,69],[1603,2386,170,1180,181,1226,1224,224],[1793,1224,272,276,225,226,1801,1359,2383,1247,232,260,2029],[2679,3271,2086,1391,2377,2115,2379,2225,2542,1185,2226,3251,1200,2376,141,143,1216,3272,167,2137,1279,252,2026,270,3273,181,180,1180,1193,2386]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk11 : checkLearnList db 3175 learnChunk11 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk12 : List (List Nat) := [[2679,3271,2086,3274,2299,1215,1391,2377,2115,2319,2542,1186,226,3173,2226,1359,1200,1220,1185,2389,264,191,128,1216,1295,237,1516,184,229,1793,1859,280],[2086,1391,2377,2115,2389,3251,1216,1185,224,126,128,125,1220,1711,1186,191,2644,1295,1516,184,229,1793,1859,280],[3147,3148,3149,3146,3145,3150,5,3151,3159,6,3156,2706,3242,3245,2679,1815,3255,3260,3268,434,587,588,586,981,2419,3271,2086,3274,2299,1215,3275,3276,1200,3173,2031,1186,2396],[3146,3148,3149,3147,3145,1941,1815,1172,6,437,438,439,433,1153,1146,1154,894,918,755],[1287,2378,2169,2387,71,1233],[2389,2542,1181,226,1228,2377,2313,1212,169,1325,1243,2679,2677,234,1239,290,237,2361,1486,3269,240,271,183,1793,1226,272,276,1895,1773,2400,302,268,295,1624,1896,1902,2382,111,177,270,1893,2303,2383,201,1897],[2379,1287,2378,1228,2377,2313,1243,3279,1212,2169,1181,169,1325,118,1184,170,1233,173,2692,2389,3280,1222,2397,143,1239],[2379,3281,1200,2376,2397,143,1239],[134,145,268,1894],[2542,1239,276,2361,1773],[3148,3146,3147,3145,1243,3278,3245,2679,6,5,3156,629,631,630,896,895,757,1287,2378,2169,1228,2377,2313,3279,1212,1181,169,1325,118,1184,2692,170,1795,3282,2299,3263,1200,2376,2397,142,3170,148,1217,1541,182,262,224,1793,1486,240,3283,1618,3284,109,1867,171,3269,271,1367,215,1344,2384,2392,1286],[1890,1902,1901,243],[1184,170,2383,2391,1375,1373,173],[234,237,1239],[2389,3091,2169,1228,2377,2178,2685,2313,1181,2599,226,1325,3205,1184,170,191,1944,212,3287,1618,295,3286,271,1190,3288,1848,1227,249,264,268,1915,269,273,1909,2399,145,1472],[2383,2391,1792],[2679,2542,3289,2378,3290,1354,2086,3250,1185,235,1848,252,2377,2221,2599,1310,3258,1475,181,2144,2389,1944,1226,208,264,263,1838,2385,2393,1912,1913,204,2384,2400,1697,255,1618,295,268,1608,270,306,1916,79,266,1344,2000,215],[2379,2542,3091,2679,2389,3289,2378,2086,1354,3250,2377,1185,2115,2221,3258,235,2696,181,1475,161,3290,3291,1619,190,295,1239,193,1189,270,1608,1902,200],[2379,3292,1200,2376,2397,143,1239],[2376,3091,2086,1354,3290,3250,2377,2115,1228,2696,2144,145,1618],[2376,3091,3294,2378,2169,1228,2377,2178,2685,2313,1181,145,2599,1618,1325,3287,3205],[3295,116,3091,167,2376,2086,1354,3290,3250,1619,2696,145],[3148,3147,3146,3145,3149,3150,3245,1941,1815,1172,6,5,3156,2421,3285,436,3091,1153,1152,1154,3293,3263,1200,2376,3295,167,116,3296,2378,2169,1228,2696,2377,2178,145,3287,1619],[3145,3147,3149,3148,3146,3150,3278,3245,1941,1815,1172,6,5,3156,3297,345,3211,1148,1146,893,436,629],[1185,1391,2377,2115,2389,3263,235,2379,1239,143,1220,1411,193,192,1425],[2376,2379,143,1239],[2385,2393,1828],[134,145,268,1892],[3148,3149,3146,3147,3145,3298,1391,2377,2115,1228,2378,2086,3250,1185,3258,1295,434,441,440,3150,3245,2679,1815,6,5,3156,2421,756,757,755,1243,59,1180,1212,2273,169,173,1310,3299,1200,2376,141,1603,2470,167,1858,148,3300,2299,1217,262,1486,197,3301,1396,255,3302,1841,270,2073,1189,266,171,193,1885],[1391,2377,2115,1220,2470,1228,2378,2086,3250,1185,3258,1295,173,235,2389,1849,252,2226,2031,2396,1186,2379,2679,2677,2273,169,2087,1310,1359,1189,1696,244,270,228,260,1409,1215,1227,1402,175,253,79,262,2383,1844,1237,1619,153,80,268,1842,2385,2401,156,1408,1835,198,161,1845],[2470,189,262,1193,1227,270,226,1189,1359,171],[1391,2377,2115,1220,1228,2378,2086,3250,1185,235,2389,2226,2031,2396,1186,2379,3258,1295,2679,2470,3304,1180,59,3305,1237,263,1227,226,1310,1359,228,171,1189],[1391,2377,1228,2378,2086,1212,56,1188,2115,3250,1185,3258,1295,59,235,2389,2396,1186,2379,2273,181,1237,290,262,2054,1227,276,228,2027,232,1247,2383,164,1619,1802,295,288,1902,271,289,2072],[1391,2377,1228,2378,2086,3250,1185,235,2389,2115,3258,1295,1212,56,59,3307,1743,226,1227,262,263,1237],[1391,2377,1228,2378,2086,3250,1185,2226,2031,2396,1186,2677,2679,1849,252,3308,3306,143,141,2397,2115,3258,1295,173,235,2389,2379,169,181,2087,1310,1359,1189,1696,1621,244,270,228,260,1409,1215,1227,175,253,79,262,1844,1237,153,80,1842,2385,2401,156,1408,1835,198,161,1845,268,1619,1840,2383,2391,103,1392],[1391,2377,1228,2378,2086,3250,1185,1849,252,2226,2031,2396,1186,2379,2115,3258,1295,2679,2677,2389,235,3308,3306,2397,3309,1180,59,1237,262,3305,1227,1226,166],[3310,1391,2377,1228,2378,2086,3250,1185,3258,1200,141,1603,2470,167,2115,1295,173,2397,2376,1849,252,2226,2031,2396,1186,2379,2679,2677,169,2087,1310,1359,1189,1696,244,270,228,260,1409,1215,1227,175,253,79,262,1844,1237,153,80,1842,2385,2401,156,1408,1835,198,161,1845,268,1619,1840,2383,2391,103,1392],[3310,1391,2377,1228,2378,2086,3250,1185,3258,1200,141,1603,2397,2376,2226,2031,2396,1186,2379,2115,1295,2679,167,3311,1180,3305,59,1237],[3145,3147,3149,3148,3146,3150,3278,3245,1941,2679,1815,1172,6,5,3156,3298,1391,441,434,2377,2115,1228,2378,2086,3250,1185,3258,1295,3303,345,2226,1150,1151,2031,893,2396,632,1186,1849,2379,252,3310,1200,2376,2397,141,143,3312,1212,56,59,1188,1237,1803,262,2026,228,1227,240,233,1409],[3148,3146,3149,1941,1815,1172,585,597,595,436,893,1154],[3149,3147,3145,3148,3146,3242,5,3151,6,3156,3150,3159,2706,1815,3245,3277,3278,3313,2418,3314,440,441,434,744,746,588,893],[2379,2225,1230,2378,2144,1354,1185,3191,2114,170,1411,1475,192],[2031,1186,2396],[2299,1215,166,3317,2278,2190,2378,1189,2169,1230,1181,57,2599,1180],[2313,3191,191,1475,1184,3205],[3319,2377,173,3318,2379,2225,3316,1230,235,2378,1185],[3110,1218,3191,2169,2225,3240,2378],[3319,2377,2115,3321,3320,2387,2086,52,1890,2378,3191,1230,191,167,2470,2379,69,1475,3317,192,264,1885,1227,193,228,1189],[2862,116,3321,2470,167,2397,2114,1248,3316,1354,3317,3318,2378,142,1230,69,1885,193,1189,2190,265,1227],[2470,167,2377,2197,1354,1189,142,171,193,1885],[3322,1200,2862,116,3321,173,3324,2376,3323],[3148,3146,3147,3145,436,435,433,6,5,3156,15,341,2194,614,615,750,1524,3325],[3149,581,731,1158],[3145,3147,3148,3146,3149,6,5,3156,15,353,341,2194,1941,1815,1172,433,436,3326,3327,616,1157,893],[3148,3146,3147,3145,6,5,3156,611,604,891,439,748],[1230,2379,2299,2169,1181,1215,169,166,1180,1226,2313,167,2114,1222],[2387,3279,2763,69,1483,1711,3269,243,271,1194],[1287,2378,1230,2379,2299,3331,2195,1215,2226,3330,1245,264,224,266,1541],[1287,2378,1230,2169,3332,2377,2748,2313,2226,3191,167,1222,116,142,1184,1541,191],[2115,1222,1225,2114,191,1184],[2115,2862,2114,191,1184],[2378,1230,2379,2299,2746,1181,1215,234,229,1248,1516,2361],[1287,2378,1230,2169,2389,264,3334,3335,235,1233,3336,3279,69,1483,1711,3269,243,236,271,1248,1194,234],[2384,2392,1286],[2679,1287,2378,1230,2379,3317,3333,1279,2299,2115,3337,1200,2376,2397,2862,2114,142,1248,1184,182,1224,225,227,1541,2137,236,1711,69,1181,2195,1409,249,240,3338,1457,1515,231,198,1855],[264,191,1184,118,116,1425,1516,193],[3148,3146,3147,3145,5,6,3156,2194,15,341,3328,3329,2679,893,892,746,1287,2378,2169,1230,2379,2299,3317,2746,3333,1279,3339,2377,2748,2313,3338,1181,2195,1215,2226,3191,249,225,1233,1409,229,3340,1200,2376,2397,116,142,1184,1541,182,2137,240,1343,1515,231,198,1855],[3148,3146,3149,606,1158,890],[3145,3147,3148,3146,6,5,3156,15,353,341,2194,1941,1815,1172,3328,3329,3342,889,3341,605],[1230,2378,2086,1359,3269,226,79,1215],[1200,1185,235,173,171,1411,1425,192],[2383,2391,1392],[250,231,2043],[1230,2378,2086,2226,1391,2377,2114,1200,2389,2115,1220,1180,208,1410,2393,3347,1283,3346,103,1333,1360,189],[2807,2017,2378,2086,2226,56,64,1188,1408,253,228,198,1855,250,231,2042],[1391,2377,2115,2114,1220,1200,191,1295,2389,2113,2677,2379,2225,162,2542,1230,2378,2086,1185,2226,235,1858,297,3344,244,1409,3345,2017,2807,3349,3348,229,1411,192,1425,1188,201,253,228,1333,103,3346,1284,250,231,2042],[2377,2114,1200,264,2299,2389,2086,3301,1215,2226,225,1185,2395,128,131,1194,1188,1855,271,192,198,2072,2351,1408,2361],[2679,1391,2377,2115,2114,2113,1220,3350,3317,3351,2378,2299,2089,1245,1215,1230,2017,1200,191,1295,2389,2677,290,193,1360,2303,107,270,228,1483,1860,59,156,1180,1857,208,2393,1853,1408,231,198,1855],[3350,2299,1215,1391,2377,2114,1200,3317,264,2679,2115,2113,1220,3351,2746,3352,1516,229,2378,2089,1245,2226,1230,2389,2677,1855,1284,198,2391,1408,1859,2385,2393,228,1857,2303,107,201,1333],[3350,2299,2679,1391,2377,2115,2114,2113,1220,3317,3351,2378,2089,1215,1230,2017,1200,2389,1180,208,3353,231,1853,2385,2393,1857,107,1333,1360,189],[59,57,1483,2303,270],[2679,1391,2377,2115,2114,2113,1220,3350,3317,3351,2378,1230,2169,158,1200,264,2299,191,1295,2389,1215,2226,2089,225,1245,1409,3355,1180,3354,2273,2737,3336,240,1248,236,2361,1711,1860,1859,156,2391,1854,1731,260,2399,1247],[1391,2377,2114,1200,3350,3317,264,2115,1220,191,1295,2389,2113,2679,2677,3351,2378,158,2169,1230,3356,69,1711,3269,3355,1180,2273,1248,236,1227,228,2303,2246,201,1274,1333,2383,74,1402],[2377,2114,1200,2389,128,131,1859,1284,2391],[173,2377,3358,1185,2378,1230,2089,1181,1245,169,3355,1180],[3148,3146,3147,3145,2679,6,5,3156,15,341,3343,1391,440,441,434,2377,2114,745,746,744,2115,1200,2113,1220,191,1295,3350,2299,3317,264,3357,167,1227,225,227,3359,2086,2763,2378,1194,1230,271,69,3269],[3149,3146,3148,3147,3145,3315,3242,3150,5,3151,3159,6,3156,2706,3360,352,354,342,2194,1941,1172,440,441,437,927,736,974],[2389,2376,1200],[180,1184,1193,2377,270,1180,2073,59,183,1830],[3192,3362,1253,2391,2383,1945,2679,2319,2542,1219,2079,3363,2386,3191,1180,191,2377,1200,1389,2915],[3148,3147,3362,1216,1941,2679,2677,1815,734,2445,3364,2379,2286,1585,3191,2377,2114,2137,1180,2737,1200,190,3251,1238,1248,2378,236,2361,1185,1711,2072,2395,244,271,1194],[1185,2643,2378,1181],[2169,2378,1389,1522,2453],[3362,1253,2391,2383,2643,3366,1181,3251,2378,1200,1389,2377,2114],[3147,3145,3148,3146,3362,3360,1253,2391,2383,352,342,5,6,3156,2194,2679,2677,1216,3365,737,438,606,3367,3368,2379,109,1522,3317,1867,2378,2915,57,201,1181,1200,3191,2109,234,264,191,193,1238,2737,192,2377,1280,1188,1184,160,236,2394,1193,270,2073,2021,137],[2387,3362,1253,2391,1945,71,1859,68,2115,2086,2915,1200,2378,3364,2379,2286,69,3317,3191,1180,3269,264,191,190,137,1238,2338,1219,1516,192,184,1830],[3146,3145,3148,3147,3362,3360,1945,1941,2679,1815,6,5,3156,1253,2391,3369,2387,2374,71,1859,3370,2445,2130,2319,2643,1221,225,228,1194,2073,271],[3147,3145,3148,3146,3360,352,342,5,6,3156,2194,3371,736,605,438],[3148,3146,342,439,606,605,975],[3149,3148,3146,3147,3145,3315,3242,3150,5,3151,3159,6,3156,2706,3360,352,342,2194,3361,3373,3372,604,735,438]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk12 : checkLearnList db 3275 learnChunk12 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk13 : List (List Nat) := [[191,1475,3205,1216,3251,167,1890,1218,128],[3147,3148,3149,3145,3146,2706,3242,3315,3360,3362,3374,3198,3202,1200,191,3319,1475,2377,3205,192,3375,2374,1218,2166,52,1180],[3147,3148,3145,3146,3150,5,3151,6,3156,3159,3376],[3148,3149,3146,3147,3145,3377,1171,17,1174,3151,1996,3150,582,2019,23,777],[3147,3148,3145,3146,3149,3377,1171,17,1174,3151,1996,1176,1175,3150,3378,776,23,353,805,806,482,1087],[2677,244,2389,3263,129,1222,235,3288,1194],[1202,1201,237,3288,1239,1181,263,79,1217],[1202,3381,1222,2169,2378,79,1447,1217,266],[1202,2679,271,1201,2542,3380,3382,2262,2095,2115,2169,1181,2834,1222,226,54,167,1224,1180,181],[1217,266,1447,2378,2169,1181,1222,234,236,1352,1248,2377],[1539,1202,3383,2379,2299,3263,3384,2262,2095,87,2115,2169,1181,2834,1222,234,54,167,2137,1180,2006,181,226,1224],[2376,2397,2862,116,3300,2299,3263,3317,1217,266,2137,179,1541,227,1224,170,1184,2377,2114],[3147,3148,3149,3146,3145,3377,1171,17,1202,2679,271,1201,2677,244,1996,3379,484,494,18,23,2420,3386,3385,2387,2374,2102,69,1194,1222,3288],[2195,1215,79],[1202,1201,1542,1813,226,3388,2086,69,2378,1230],[3147,3149,3145,3148,3146,3377,1171,17,3389,1174,3151,1996,1175,3150,3387,778,775,779,1044,494,18,608],[3149,3146,3145,3377,3389,1174,3151,1176,1175,1171,800,806,807,1106,2420,483],[3149,3147,3145,3148,3146,3377,1171,17,3389,1174,3151,1996,1175,3150,3390,20,21,3391,779,611,808],[2677,2679,3392,3154,3155,270,180,201,1189],[3146,3149,3148,3147,3145,3377,1171,17,3389,1174,3151,1996,3150,3378,776],[3377,3389,1996,1176,1174,584,2019,1041,951],[3149,3147,3145,3148,3146,3394,3393,3377,1171,17,3389,1174,3151,1996,1175,3150,18,2415,3395,780,609,1043],[3148,3147,3149,3146,3145,3393,3377,1171,17,3389,3394,3396,566,505,2405],[3147,3148,3149,3145,3146,3393,3377,1171,17,3389,1174,3151,1996,3150,3397,778,775,779,1042,2415,18,567],[128,129,1585],[1202,1201,3288,3381,1181,1182,79],[1201,1539,3399,1222,237,236,1202,2319,3400,2389,2095,91,1366,1181,2380,89,234,1545,266,2006,2079,226,1455,54,167,192,1180,1224,1425,2377,1585,1776,119,1184,182,1384,1785,284],[1180,1214,1248,190],[1201,1539,3399,1202,1222,236,237,3401,2379,2286,1585,2377,1180,2079,3402,2095,1181,234,169,2006,2137,224,3130,1224],[2397,3300,1585,2377,2114],[3149,3148,3146,3404,1202,1201,1176,1175,1174,1171,1539,823,824,825,1107,612,3399,1222,3403,236,66,2086,69,68,2378,137,2115,3402,1366,1219,52,60,183,1538],[3149,3147,3145,3148,3146,3393,3377,1171,17,3389,1174,3151,1996,1175,3150,3398,20,21,2405,2415,1783,3405,778,775,611,1030],[3147,3145,3389,1996,775,777,776,2019],[1539,1202,1201,1222,2169,128,129,2095,79,2313,3384,1214,191,3224,1184,1186,114,125,2807],[3400,2379,2299,1217,2137,2834,1214,2373],[1201,237,3409,2262,2095,2115,1181,2834,234,54,2137,167,1180,2006,226,181,1224],[1202,1201,3410,3408,2376,2397,2862,3300,2299,3170,1217,3224,266,179,1541,1416,227,195,2807,2011,171],[1539,1201,236,3288,167,3402,1194,60,200,1538],[3148,3149,3146,3147,3145,3406,3154,3377,1539,243,3150,1174,3151,1171,17,3407,3155,3393,3389,1996,1201,451,455,18,2431,3395,780,3411,2387,2374,2086,2102,69,68,2378,1366,2115,2834,3412,1222,142,3335,1541],[3148,3149,3146,3147,3145,3150,3377,1174,3151,1171,17,3407,3406,3393,3389,1996,3413,20,21,450,543,2431,780,825],[3147,3148,3149,3145,3146,3377,3389,1996,1176,1174,1171,455,1044,1042,18,948],[1202,1201,2395,2169,129,2378,2095,79,1471,1217,2380,266,1447,3224,1186,2396,125,1427],[3404,3416,1222,1202,3400,2379,2286,2299,1585,1214,1217,2377,179,266,2115,1219,137,1185,1447,235],[2389,1202,2319,1366,89,2025,266,179,1545,1219,85,2115],[2095,2389,1202,54,3418,2379,1585,2377,2115,1180,2079,2006,266,179,1447,1219,137],[2389,1201,237,1202,2319,1366,89,2025,76,266,1182,1545,2079,85,236,2115,1180,1219,2386,183,1423,1188,171],[3404,1202,1201,3416,1222,237,3417,2389,2095,1181,234,3419,3420,2379,2286,1585,2377,2115,1180,2079,169,2006,266,1447,137,1219,183,3130,1188,236],[190,179,1180,1217,53],[1217,1182,263],[3147,3148,3149,3146,3145,3377,1171,17,3389,1174,3151,1996,1202,1201,3150,3393,3406,3407,3414,778,779,3415,20,21,450,2431,3404,3421,2387,2374,2086,2102,69,1222,2378,137,1366,237,2380,1239,3423,2388,65,1449],[3147,3145,3389,1996,582,807,787],[2542,2379,2031,2388,1201,2677,244,2679,1185,1471,227,2380,165,1227,179,262,1219,1322,138,139,1976],[2679,1202,1201,1930,1216,2376,2262,2115,2834,2113,54,131,1180,2079,2031,2542,2644,3426,2378,137,158,1181,1219,169,183,180,179,182,1274,1227,2025,2383,2391,89,1247,1436,1991,232,272,2385,1418],[1219,180,1202,183,2391,2383,271,2377,1180,2386,1196,1436,1519,270,308,272,287,1992,1418,156],[167,1202,1219,183,179,1188,236,3428,1352,1184,191],[1333,1360,189],[1253,2391,2383,167,3429,2373,2115,2377,1585,119,1423,191,1352,236,1188,118,192,1390,3430,103,1181,1238,234],[2834,1214,2373],[3432,3427,2679,2677,2319,2542,3431,2079],[2391,2383,2378,103,1470,3251,1185,1194,2395],[3432,1253,3427,1202,2679,271,1201,2677,244,3433,2379,2286,1585,3430,2377,1180,2737,3434,2115,2273,1238],[3432,167,2679,2319,2542,1219,2079,183,180,1188,236,1248,2377,2313,1184,1390,3430,182,103,1384,1181,270,248,1380],[3427,1202,1253,2383,2391,3432,167,3435,2397,2915,116,126,1247,3436,2379,1585,2377,2114],[2115,2113,2378,3434,1471,1975,165],[2379,2262,2115,2834,54,2376,2113,2389,1202,271,1219,183,180,179,182,1333,2025,107,89,195,1990,2009,91,300,3438,1991,2385,2393,1305,158,1274,2383,2391,1436,1519,272,287,1418],[1201,2677,244,2679,1202,3427,237,3437,2389,2376,2262,2115,2834,2113,54,1180,2079,2031,2542,2388,2379,3439,2802,137,138,2617,1471,201,2380,165,1466,1976,1978,197,139,279,1797,262,291,2025],[2374,1402,1227,74,262,1360],[1202,2086,137,2915,1253,3432,2383,3441,3429,167,2115,118,68,1188],[3442,2262,2115,1180,2834,54],[3147,3145,3389,1996,1202,1201,2677,2679,244,271,3425,786,785,3440,2387,69,1194,2542,226,2079,3443],[3146,3149,3148,3147,3145,3424,3377,1171,17,1174,3151,1176,3150,567,1035,12],[3146,3149,3148,3147,3145,3150,3377,1174,3151,1171,17,3424,1996,27,3444,3389,1176,3445,785,566,825,12],[3146,3149,3148,3147,3145,3424,3377,1996,1171,27,17,3389,1174,3151,3150,3446,787,786,582],[3148,3146,1175,1174,2677,2679,808,611,3154,3155,270,201,180,1189],[3146,3149,3145,3148,3147,3377,1171,3447,21,3424,1996,27,17,1174,3151,1176,3150,2019,3448,12,364,314,1038,2433],[3146,3149,3148,3147,3145,3377,1171,3447,21,3424,1996,27,17,3389,1174,3151,1176,3150,3449,785,825,807,12],[3149,1176,1175,1171,354,338,805,1086],[3148,3146,3147,3145,3149,3424,3377,1171,17,3389,1174,3151,1996,1176,1175,3150,27,3447,21,3450,787,786,583,3451,12,364,823,1089],[3149,3147,3145,3148,3146,3377,1171,20,18,3452,3424,17,1174,3151,1176,1175,3150,1033,663,12,446,609,607,809],[3145,3149,3147,3148,3146,3377,1171,20,18,17,3389,1996,1176,1175,1174,3150,1039,662,608,957,314],[1184,1352,191],[2319,3432,2137,3455,2377,1248,3402,234,2273,2386,62,1181,2378,79,56,1337,1425,287,201,1349,1193,2384,270,1251],[2927,3432,167,2137,1365,2679,271,2677,2319,2542,3456,2373,2394,2115,2377,1352,3251,191,1194,2395,226,1775,1185,1224,122,2378,118,180,1265,1425,1193,286,119,270,2299,2021,1457,2384],[1248,3402,234,57,1181,1425,56],[2927,3432,2137,2679,271,2677,3457,2379,2299,3458,2377,2313,1352,3455,3251,191,2394,1194,2395,1775,1185,122,2378,137,118,1265,1425,286,201,1457,1193,2384,270,2021],[1366,2380,112,1471,2004,162,2384,2400,1735],[1201,2677,244,1365,2927,1539,236,237,1202,3432,2137,167,3459,2397,2915,116,126,1248,1185,2377,99,2313,1184,1379,3430,103,1238,192,1425,1538,201,195,1336,2030,148,3460,2379,3317,227,182,1224],[226,181,1224],[1201,2677,244,2927,1539,236,237,1202,3461,2389,2376,2262,2095,1352,2115,2169,1181,2834,2113,1775,54,2137,167,154,1180,1435,158,286,1447,1185,192,1425,1538,201,195,1333,2030,93,3462,2031,2542,2388,227,2379,107,1224,1471,2380,165,1976,187,1759,2384,2392,1732],[3148,3146,2927,1539,236,1202,1201,1175,1174,2677,2679,446,244,271,609,3463,2387,2102,68,1194,1248,234],[3149,3147,3145,3148,3146,3452,3424,3377,1171,17,3389,1174,3151,1996,1176,1175,3150,18,20,3453,3454,788,3464,12,314,1032,609],[2397,146,1377],[1381,2914,2834,189,2913,2932,3466,3455,2377,1229,3402,2286],[3146,3149,3148,3147,3145,3465,3452,494,3377,1201,3424,2927,237,1171,17,1174,3151,1202,1176,3150,1033,12,1381,2914,2913,2834,1219,167,189,183,180,179,1188,2025,236,195,2012,201,3467,2389,2376,2262,2095,54,2113,3455,1433,1229,2185,154,2379,1195,1435,2299,182,158,1382,91,1986,1500,287,220,1337],[3148,3147,3149,3146,3145,3468,3465,3452,494,505,455,3424,3377,1171,17,3389,1996,1176,1174,1039,567,582,2406,953,1041],[3148,3147,3149,3146,3145,3465,3377,1201,3424,3452,2927,237,1171,17,3389,1174,3151,1996,1202,3150,455,505,494,3468,3469,788,1539,566,2406,3410,2086,2102,69,68,137,3432,1239,2115,3422,1219],[807,3448],[3149,3147,3145,3148,3146,3377,1171,3470,21,3465,3424,17,1174,3151,1176,1175,3150,3471,12,314,825,826,611],[806,3451],[2115,1253,2383,1202,2679,271,1201,2677,244,2927,2319,2542,1219,2079,183,1180,1188,3399,236,1231,1248,62,234,1365,1194,2387]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk13 : checkLearnList db 3375 learnChunk13 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk14 : List (List Nat) := [[2927,167,1202,2679,271,1201,2677,244,2556,2114,3474,2286,69,1180,2737,190,1238,2378,1447,3251,1185,1194,2395],[1585,2379,2391,2383,1778,1777,2380,2378,1366],[1253,1202,2679,271,1201,2677,244,2927,167,3475,2377,3476,99,1365,2387,2086,68,1194,2378,1188,234,192,1238],[1201,3477,1214,2386,2313,2286,1423,2377,171,3474],[2115,2679,1219,180,1466,197,2927,167,3478,2389,2376,1447,192,1188,236,54,1180,2079,2031,2095,2169,1185,227,2542,2379,1471,2380,1202,266,1201,2677,244,2102,1365,108,2388,1775,2556,154,1435,286,1181,234,271,237,1231,188,1980,2384,2400,1492,1491,187,270,1314,1977,250,2001,291,1782,242,300,1510,1357,272],[2383,2399,1441],[3478,2095,1201,2677,244,2169,1775,2556,154,3480,54,1180,2079,2542,2379,2031,2388,1202,1435,286,2927,167,2102,1181,234,2376,2389,2679,237,1447,1471,266,192,2380,1188,236,3479,2802,139,2020,1976,259,165,1261,1784,109,272,1543],[3478,54,1201,2677,244,2095,2169,1775,1202,2115,2556,1180,154,2079,1435,2031,2542,286,2388,3481,137,158,1219,1981,2384,2400,160,1492,1997,187,109,1266],[1201,2677,244,3478,2095,2169,1775,2102,1365,2389,2679,2927,237,54,3482,2377,99,1585,3476,2379,163,1266,2319,1366,122,1219,89,1184,180,179,187,182,210,1466,1779,197],[1201,2677,244,3478,2102,1365,2095,2169,1775,3483,1474,122,2376,2556,154,3480,1465,62,1180,2079,2542,2379,2031,2388,1181,169,1202,1435,286,2927,234,2389,2679,271,237,1447,1471,266,2380,1226,183,180,187,182,1188,1976,1423,236,165,219,1461,2005,291,1977,270,2020,259,1261,1784,109,272,1543],[1201,2677,244,3478,2095,2169,1775,3483,1474,122,2102,1365,2376,1202,2556,154,1435,3480,286,1465,62,1180,2079,2031,2388,3484,137,158,1219,1981,187,2384,2400,1492],[3148,3146,1175,1174,445,3473,610,611,3478,2095,3483,3485,2377,2553,1585,2079,2379,2542],[3149,3146,3148,3147,3145,3377,3389,1174,3151,1996,1176,1171,3150,17,3424,3452,3465,3470,21,3472,3486,12,364,314,2433,1036,823,788],[3149,479,491,490,578,579,1081],[2144,79,1180,3423,2094,181,1239,1189,193],[2115,2169,1218,167,2086,1185,1181,170,226,1475,1227,192,263,265,1376],[2115,1469,2399,2383,1202,1201,3489,2169,1275,1218,2470,171,1189,2094,2299,3490,158,2113,2397,3300],[1218,1283,131],[2679,270,1202,271,1201,2677,244,2190,228,1810,1974,273],[1652,2679,270,1201,2677,244,1202,271,1194,2542,2319,2115,1469,2399,2383,164,162,1527,1995,165,3493,1227,262,265,269,2002,1708,1810,278,250,255,280,1526],[2115,1469,2383,2542,3491,54,2376,2113,2378,2086,3492,1201,2677,244,1202,2679,271,1180,169,1194,170,1652,181,171,1189,270,2389,1998,103,86,1353,79,1416,195,89,1533,2385,2393,3494,3317,1305,2190,280,290,1227,265,2002,278,250,1342,1526,177],[2115,2542,3491,2376,2113,54,1469,2383,2378,2086,3492,3495,167],[2115,1469,2399,2383,2542,3491,2376,54,2113,1180,3496,2169,1275,2599,158,1181,2086],[2115,1469,2383,2378,2144,1354,1180,2114,2113,3492,2470,167,171,169,1189,1194,270,2190,170,1227,1652,262,265,280,2002,278,250,1342,1526,177],[1202,2679,271,1201,2677,244,2115,1469,2383,2399,3497,2379,69,2299,3263,3317,3498,2169,1275,1181,1218,2599,2470,167,171,1180,1189,2386,2313,54,270,1193,2114,1217,1284,189,2113,265,158,2002,1185,250],[3499,2178,2377,1354,2378,1181,1202,137,2262,2679,1201,2542,3400,226,1227,266,179,263,262,1416,1239,1485,195,193,197,2012,1189,3205,1469,2941,2383,2399,3300,1487,1284,1731,2385,2393,259,286,158,1999,1336,1484,204],[2262,2679,2299,1217,262,1485,197,179,3317,3263,2377,1354,2378,2169,2178,1469,1218,2383,2399,167,171,1487,1284,1189,2385,2393,259,270,265,2941,1999,2002,2397,278,1731,158,1336,1484,204],[1998,1201,2677,244,2679,1202,3499,2377,2178,2262,2313,1354,137,3500,2379,107,2299,3263,1217,266,179,262,1485,3501,116,1352,265,298,1189,1862,201,171,106,1313],[2834,3432,2115,2262],[3147,3145,3377,1171,1175,1176,1174,3151,3487,3488,491,490,3503,3389,1996,3150,561,580,956,343,3502,782],[3147,3145,3149,3487,479,491,490,3377,3389,1174,3151,1996,1176,1175,1171,3150,3488,3504,781,1074,343],[3149,578,579,1087],[3198,2115,2113,1202,2679,271,1201,2677,244,3503,2086,1354,2698,1216,2129,3375,2395,129,131,128,237,2144,79,1194,3317,1462,2737,227,154,1798,279,1319,2385,2393,1305],[2115,1202,2679,271,1201,2677,244,3503,3507,2378,2169,2129,1218,2387,2763,1194],[1354,2086,2115,3503,3508,54,1180,2273,2389,3198,2113,1202,2679,271,1201,2677,244,79,86,2535,1218,2395,129,131,128,1194,1282,3317,1462,227,237,154,1798,279,1319,2385,2393,1305],[3503,3508,54,1180,2086,3509,2169,1181,2599],[1202,2679,271,1201,2677,244,3503,3508,54,1180,3510,2378,2169,2599,1181,1194,2387],[3147,3145,3503,3487,3377,3389,1174,3151,1996,1176,1175,1171,3150,490,491,479,3505,342,3198,354,347,3506,956,580,789,3511,2377,2178,2262,2313,1354,1216,2109,2378,2129,3205,1475,1188,191,236,1352],[3149,3146,3145,2415,2431,447],[1201,2470,167,171,1425,2011,192,195,1416],[2169,128,2378,1354],[1539,3515,3503,1202,3514,1218,2115,3205,2178,2262,1425,1538,3409,193,195,1416,2025,266],[3146,3149,3148,3147,3145,3377,1176,1174,3151,3150,1171,3512,32,3487,3389,1996,578,560,579,3513,3516,783,951,515],[3148,3147,3149,3146,3145,3517,3377,1176,1174,3151,3150,1171,3512,32,3487,3389,1996,561,580,950,453,501,2405],[3416,2096],[1201,2115,1229,2379,69,2299,3519,2114,3170,1184,3222],[1354,2378,2169,1184,3519,1218,191,170,142,167,1541],[3148,3147,3149,3146,3145,3377,1176,1174,3151,3150,1171,3512,32,3503,3487,3389,1996,1202,3517,3518,781,515,452,500,2405,562,954,3520,2377,2178,1354,137,3521,2983,3205,2299,1186,1475,3222],[2115,1218,3124,171,1180,1425,2212],[3503,3377,3389,1996,1201,1176,1174,1539,660,560,579,3515,949,3523,2178,2262,3409,1216],[3524,3377,3389,1996,1176,1174,561,580,661,952],[3149,3147,3145,3148,3146,3487,3512,3522,3525,3524,3377,1176,1174,3151,3150,1171,32,1175,12,617,314],[2115,3487,3512,3522,3524,3198,3503,3377,3389,1996,1201,1176,1174,3526,370,1229,954,2379,2217,69,2644,1644,2129,3375,2378,1354],[2115,1218,1185,3124,170,1180,1475,2212],[2115,3198,3503,1354,3528,2395,2169,129,128,2144,1890,1180,3251,2273,2535,1644,1188,237,192,1282],[2115,3503,3529,2378,2169,2129,1181,54,2599,1180],[3146,3149,3145,3148,3147,3487,3522,3198,3377,1176,1174,3151,3150,1171,3512,32,3503,1996,1202,1201,2115,3527,562,12,364,314,1032,2436,3530,2374,2086,1218,137,3124,1223,1180,266,2166],[3487,3503,3522,3198,3531,2377,2178,2262,2313,1354,1216,2109,2378,2129,3205,1475,1188,191,236,1352],[3149,1106,1073,480],[3149,1176,1175,1171,3533,339,801,1079],[3147,3145,3149,3389,1996,1176,1175,1171,1539,3515,1218,3514,3534,581,803,783,1072,480],[3377,3389,1996,1176,1174,337,481,956],[3149,3377,1174,3151,1176,1175,1171,3533,3536,1071,1068,666],[2679,2677,3154,3155,270,201,180,1189],[3145,3149,3147,3148,3146,3538,3377,1171,22,1175,1174,3150,3537,615,348],[2677,2804,290,2679,262,2025,195,2054,272,189,1201,244,1218,167,171,2470,1227,1189,1811,228,2190,1890,2031,3317,2387,226,164,1181,1903,2144,176,1764],[3147,3149,3146,3145,3538,3377,1202,2679,271,1201,2677,244,3487,3389,1174,3151,1996,3150,782,781,799,2420,2804,189,262,2054,272,3540,2395,129,1194,3317,227,1227,167,2023,131,250,1973],[3148,3147,3149,3146,3145,3487,3532,3150,3377,1174,3151,1171,22,3535,3539,3538,3389,1176,1175,3541,493,480,1070,2420,799],[2115,1218,2096,2250,2114,3521],[3146,3149,3148,3147,3145,2115,3377,1171,3532,22,3487,3389,1174,3151,1996,3150,3535,3539,3542,804,782,3543,2374,3416,3521,2114],[3149,3148,3146,3538,1176,1175,1174,1171,3534,665,2019,1078,616,337],[3149,2679,1202,1201,1176,1175,1171,1539,3515,1218,171,1425,183,3545,581,803,809,1226,1072,262,2804],[183,1475,2386,182,1180,2031,181],[3147,3145,3389,1996,565,799,784],[3148,3149,3146,3147,3145,3538,2679,3377,1171,3532,22,3487,3389,1174,3151,1996,1202,1201,3150,2115,3544,2862,3546,3539,3547,1226,262,2804,3548,2420,804,782,2103,3416,1218,1222,171,237,1621,1189,265],[3147,3145,3149,3389,1996,1176,1175,1171,3545,581,803,809,783,1072,480],[3148,3149,3146,3147,3145,3538,3532,3150,3377,1174,3151,3487,1171,22,3550,1175,3539,3548,614,1202,2679,271,1201,2677,244,3389,1996,2420,3542,2804,480,3205,189,290,262,782,2054,2025,272,195,291,2012,2022,171],[2299,1345,2384,2392,1771],[2377,1354,2378,2169,1222,1188,236,1573,2383,2313,2178,1202,271,1189,1543,180,188,272,1313,1983,90,99,1772],[3146,3149,3148,3147,3145,3538,3532,3150,3377,1174,3151,3487,1171,22,3550,1175,3539,3548,614,3549,2377,1354,2378,2169,2178,1181,2599,1202,137,2313,1201,2677,244,2679,3389,1996,3551,804,782,1573,3521,2399,3205,116,1420,1475,1222,286,158,191,237,167,234,1478,1188,259,236,3552,2379,164,119,2542,3400,1366,1997,1672,226,2380,89,160,249,1545,266,1979,240,1899,2003,250,3553,270,284,2001,1772,189,90,1313],[3148,3147,3149,3146,3145,3377,1171,3532,22,3487,3389,1174,3151,1996,1201,1175,3150,2677,3538,3549,2377,2178,2313,1354,2378,2169,1181,2599,3550,3539,3548,614,3554,2553,1214,782,85,804,1455,2420,234,2804,1225,290,171,1621],[3149,3377,3389,1174,3151,1996,1176,1175,1171,949,665,2019,1105],[178,256,1823],[1202,2144,79,1764,1350,222,176,104,2016],[2804,189,195,1201,2115,1218,171,167,1202,2114,2251,136,1223,262,1741,282,285,3558,1181,2599,1180,2386,54,60,1366,2379,2299,1186,1350,3224,63,1644,290,1643,106,303,1323,1877,2383,1284,1649,176,1256,2071,158,250,1185],[3559,2313,1354,1180,2378,2599,1181],[3146,3149,3145,3148,3147,3487,3532,3555,3377,1176,1174,3151,3150,1171,33,3556,1539,3515,22,3389,1996,1202,1201,2115,1218,167,171,3514,1425,2303,783,951,192,183,228,541,2011,2435,2804,189,3557,3560,2387,2086,69,52,2763,2378,137,1366,1180,1764,2380,190,214,176,1449,1653,2388,3224],[3146,3149,3145,3148,3147,3377,1202,3487,3561,2377,1354,137,3532,3555,1176,1174,3151,3150,1171,33,3556,1539,3515,22,3389,1996,1201,1218,1184,167,171,3514,191,170,1425,2303,783,951,192,183,78,541,3557,2011,2435,195,2804,2014,216,1823,100,1350,262,1223,1217,2376],[3146,3145,3148,3147,3149,3487,3532,3555,3377,1176,1174,3151,3150,1171,33,3556,1996,1175,3562,3205,116,1475,1425,191,193,119,1644,2437,1077,311],[3148,3146,3149,1176,1175,1174,1171,664,665,616,1080,448],[3149,3148,3146,1078,616,311],[1201,1394,259,162,1257,2383,2399,164,1527],[228,2804,2862,3515,1202,1201,2378,2144,79,1354,1180,1214,136,2599,2118,86,1223,1182,262,263,1741,1329,1350,282,285,155,104,1752,1394,1819,243,259,200,1764,3558,222,176,291,89,1984,3566,1471,165,1887,1257,269,2399,1529,1281,286],[2804,290,2217,2379,2862,1643,106,303,1472,2383,1284,1649,250,176,2071],[200,202,1969],[1201,1218,171,2804,2862,1202,1181,2599,1180,2386,2313,60,2251,136,1366,1223,2379,2217,266,262,2299,1186,1741,1350,3224,282,285,63,1644,290,3569,1643,3568,106,303,1185,1472,1877,2383,158,1649,1256,176],[3515,1218,2804,2862,1202,1201,3567,3570,2387,2086,69,52,2763,137,1366,1214,1223,89,2389,76,266,262,265,1182,1741,263,285,1653,1545,258,290,1590],[2862,1223,1472,1535,269,286,1529],[233,1201,237,2862,1202,2378,2144,79,1354,1185,1214,136,235,2118,86,1223,1644,1182,262,263,1329,1350,1545,155,104,89,1394,259,162,3572,2383,2399,164,1527],[2599,234,1455]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk14 : checkLearnList db 3475 learnChunk14 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk15 : List (List Nat) := [[228,3515,1218,2804,3571,236,3573,3574,1181,52,66,1214],[2862,1539,3515,1202,1201,1218,171,1425,2303,183,2011,3557,3575,2377,2178,78,2313,1354,1214,2378,137,85,2118,1181,1223,1182,2599,263,1455],[3146,3145,3149,3148,3147,3532,3377,1176,1174,3151,3150,1171,3555,33,22,3487,1996,1202,1175,3556,3564,3563,2862,3565,541,2435,2437,3576,2373,2115,3205,1214,85,2118,1505,2319,266,1223],[3147,3146,3145,3149,3377,3389,1174,3151,1996,1176,1175,1171,3150,783,828,2415,2431,1104,449],[3515,2862,1222,237,236,1621,171,3110,1218,1214,2394,2115,2095,2553],[1539,3515,1201,3543,2377,2178,1354,3521,2378,3205,116,1181,1475,1425,1222,193,171,119,2137,234,2973,2006,1224,226],[3148,3147,3149,3146,3145,3532,3377,1176,1174,3151,3150,1171,3555,33,22,3487,3389,1201,1539,3577,581,3578,3579,3580,2415,2431,448],[2862,237,239,1644,1528,162],[178,256,2040],[1201,1218,171,1202,183,1189,228,3155,200,3583,168,1532,2862,237,236,3574,1194,2387,170,235,1181,1184,3582,1644,3573,2379,1548,1394,155],[2862,1202,2144,79,1214,2118,89,1533],[2118,89,1366],[1218,3583,1201,171,2862,3154,1202,183,1189,228,270,3584,1227,1531,266,265,2385,2401,1416,3585,3586,1214,1248,1487,2386,2313,263,2383,2391,136,1472,269,1534,83,1350,1429,63,2380,60,1468],[2862,1202,2386,170,1214,1180,1185,2599,2378,137,1181,3586,1223,66,1416,266],[2862,3155,3154,1202,1201,1218,171,168,1532,3588,1475,1184,183,3587,1189,1890,270,2251,136,1329,1223,155,266,1708,237,235,1644,3582,2379,1394],[2862,1202,1201,3589,2169,129,3515,2144,79,1214,1180,2389,2118,86,1644,2319,1182,237,1223,181,1225,1708,171,265,1189],[2862,1202,2377,2178,2313,1354,1214,2378,137,85,2169,3586,1181,1223,3574,266,1416],[3591,2115,3590],[1202,2144,79,3402,2118,89,1533],[3592,2470,1201,171,1189,167,3155,189,1202,3583,228,1531,1227,2385,266,265,1416,195,3593,3586,3402,1487,2039,2386,2391,305,1536],[3592,1218,2470,1201,171,1189,167,3594,1890,170,1475,1184,192,2251,1708],[3592,1201,1218,171,2470,1189,3595,2376,2397,3300,1248,2299,265,1217],[237,235,1644],[1890,171,2470,170,1189,1475,2251,192,1708],[3592,1202,1201,3596,2374,2169,129,3515,2378,2144,79,1471,1890,1354,2380,2114,3597,3598,1188,192,183,1708,1416,2251,195,1426,125,227,1186],[3155,3592,189,3154,1202,1201,3599,2377,2178,1354,1184,2378,137,2169,1218,167,171,2470,168,170,1189,1532,1890,78,270,257,3583,228,1329,1530,1227,159,2385,2401,266,1554,1320,1416,2217,177,255,195,2039,1487,305,109,1537],[1181,1201,237,167,234,1644,1188,2379,236,3400,1366,1545,89],[3145,3149,3147,3148,3146,3377,1171,22,3389,1996,1202,1176,1175,1174,3150,615,950,654,948,952,3592,3600,2115,3205,116,2377,2178,1475,1354,191,2378,137,1223,266,3601,1416,195,2012,193,119,1644],[3149,3146,3147,3145,3487,3377,3389,1174,3151,1996,3150,542,2068,2405,782,1030],[1201,3579,1890,2862,1202,2103,3416,1218,1222,171,170,237,1475,1621,183,1226,1189,265],[3604,2373,2394,2115,1214,2553,2095],[3147,3145,3487,3377,3389,1174,3151,1996,3150,3603,781,3605],[3149,3146,3147,3145,3487,3377,3389,1174,3151,1996,3150,2415,2431,542,448,781],[2115,3543,2374,3519,3521,2114],[3552,1186,278],[3149,3147,3145,3148,3146,3377,1171,3532,22,3487,3389,1174,3151,1996,1202,1201,1176,1175,3150,3555,33,3581,3602,3607,3603,3606,781,784,614,3154,3155,189,3608,2377,2178,1354,3521,2378,137,3205,116,2169,1181,1475,1222,234,191,237,167,1188,243,236,1532,239,2039,2013,3609,2379,1366,89,2025,1545,266],[3149,3145,3147,3148,3146,3610,3377,1171,3532,22,3487,1174,3151,1996,1176,1175,3150,33,12,364,314,2435,656,657,614],[3149,1176,1175,1171,659,660,656,1085],[1226,1189,1621,265],[3613,171,3110,1218,1214,129,2389,1644],[3198,1202,1201,2115,3547,1226,266,3614,237,1225,2844,171,2118,1189,2542,265,263,1708,1282,1455,3515,2599],[3198,1202,3615,2377,2178,2313,1354,1214,2378,137,85,2118,2169,1181,1223,2542,2599,263,1455],[2115,3528,1218,137,3124,1223,1180,266,2166],[1202,1201,3617,2374,2395,2169,129,1194,2144,3597,1180,1216,190,86,1282],[3198,1223,179,2169,1181,2599,2129,1218,2118,167,171,2542,1930,226,259,1672,2400,249,1232,178,1688,1547,269],[1201,237,167,234,1188,1238,236,3586,1545],[3147,3145,3148,3146,3149,3487,3377,1174,3151,1202,1201,1176,1175,1171,3150,3532,22,3610,3198,3611,2677,2679,3538,354,338,347,244,271,3612,615,614,661,657,1083,3616,3618,2377,2178,2313,1354,2378,137,2169,1181,1223,2599,266,179,262,1940,197,3619,3205,1475,191,3620,1930,1216,1322,259,85,2118,3586,76,122,2542,1265,1266,263,286,2383,1545,1323,193,90,269,303,1575],[2115,3196,1180,1202,1201,1218,2599,171,1423,170,1185,2378,137,1181,1219,69,182,166,1366,1449,2380],[1202,1201,2115,3196,1180,2079,3622,2374,2395,2169,129,3399,2378,79,1471,1890,2380,1427,125,227,1186],[3623,2377,1354,1585,1451,2378,2379,2380,1366],[3377,3487,3621,3624],[3147,3145,3148,3146,3149,3377,3624,1176,1174,3151,3150,1171,32,3625,3389,1175,2430,3564,597,449,1094],[3145,3147,3149,3148,3146,3377,3624,1176,1174,3151,3150,1171,32,3625,1175,3626,815,1053,1096,310,664,627],[3145,3147,3148,3146,3149,3377,3624,1176,1174,3151,3150,1171,32,3625,1175,3627,656,659,660,1143,627,1063,449],[3148,3147,3149,3146,3145,3377,3624,1176,1174,3151,3150,1171,32,3625,3389,1175,1052,1095,2413,448],[3148,3147,3149,3377,3624,1174,3151,1996,1176,1175,1171,3628,827,828,814,3629,656,659,2437,1088,312],[3148,3147,3146,3145,3149,3377,3624,1176,1174,3151,3150,1171,32,3625,3389,1175,2416,1092,1091,454],[3149,3630,3625,3377,1174,3151,1176,1175,1171,3631,656,659,660,1103],[3148,3146,3147,3145,3149,3632,3630,3377,3624,1176,1174,3151,3150,1171,32,3625,3389,1996,1175,2432,2416,822,571,783,1072,448],[3515,2115,1229,3523,1218,69,2644,2217,171,1621,1216,236],[1202,1201,1425,1290,183,2644,3613],[3205,2983,1475,2299,2973,1213],[3146,3148,3147,3145,3149,3377,3624,1176,1174,3151,3150,1171,32,1539,3515,3625,1201,1175,3630,3632,3633,656,660,12,1099,3634,2377,2178,2313,1354,2378,1181,2599,3636,1218,171,1290,3635,2217,2129],[3149,3146,3145,2430,2413,447],[3148,3147,3146,3145,3149,3637,3377,3624,1176,1174,3151,3150,1171,32,3625,3389,1175,3638,536,568,2408,500,569,501,1097],[2115,3523,3165,1220],[2129,1220],[3148,3149,3146,3147,3145,3377,1539,3515,3624,1174,3151,1202,1201,1176,1171,3150,32,3637,3639,3640,2377,2178,2262,2313,1354,1216,2378,2915,1181,3641,234,3205,3636,1238,1425,12,266,119,1217,2299],[3148,3149,3146,3145,3538,3389,1175,1174,3150,597,2422,803],[3148,3146,3149,3624,1176,1175,1174,1171,627,2019,664,1096],[3149,3642,3538,3377,3624,3625,1174,3151,1176,1175,1171,3150,3643,3644,803,809,571,1101,1049,481],[3148,3146,3149,3538,3624,1175,1174,1171,639,716,664,2661],[3147,3148,3146,3145,3149,3642,3538,3377,3624,3625,3389,1174,3151,1176,1175,1171,3150,3645,19,3646,803,809,2421,480,481,1095],[3145,3147,3148,3146,3149,3642,3538,3377,3624,3625,1174,3151,1176,1175,1171,3150,3647,656,2510,659,660,1062,627,481,803,1101],[3149,1176,1175,1171,1056,1054,2019],[3149,3625,3377,1174,3151,1176,1175,1171,3642,3648,490,491,479,3649,659,660,1064],[3145,3147,3148,3146,3149,3377,3624,1176,1174,3151,3150,1171,32,3650,3625,1175,653,626,655,3631,310,1053,666,813,1077],[290,1201,237,189,1202,183,200,1226,1969,266,291,1416],[189,1621,290,3652,2012,1505,202,289,1969],[1201,237,189,1202,2374,2395,2169,129,3515,2378,79,1471,1890,1188,2380,235,183,200,1226,1969,266,224,291,1427,1545,263],[3149,3148,3146,3147,3145,3651,3377,3624,1176,1174,3151,3150,1171,32,3650,3625,3389,1996,1202,1201,1175,2430,2413,652,2804,448,3154,3155,288,189,782,3653,171,201,1225,3654,1218,3205,119,1475,1505,2973,266,1226],[1229,2379,2299,1573,2399,2383,1202,1201,1189,1226,1213,3613,266,265,2144,237,87,1222,1376,2397],[1201,171,1202,1229,2379,2299,3656,183,1475,170,3222,1185,1186,137],[1202,1201,1218,171,3657,2377,2178,2313,1354,1184,2378,137,1181,2599,1290,2379,2299,1186,3222],[1202,2374,2169,3416,2378,2144,2095,79,1354,1217,1213,141,3130],[2373,3636],[3660,3659,3658],[3660,1573,2096,2383,2399,2376,2397,3300,3170,2299,3222,1217,1184,266,179,2377,141,1213,1376,2144],[3662,2169,2144,2095,79,1213,1217,179],[3148,3147,3149,3146,3145,3377,3624,1176,1174,3151,3150,1171,32,3650,3625,3389,1996,1202,784,782,538,2416,3661,3663],[3148,3147,3146,3145,3149,3377,3624,1176,1174,3151,3150,1171,32,3625,3389,1175,3651,3655,3664,821,816,2416,1090,538,448,1049],[3148,3146,3149,3624,1176,1175,1174,1171,653,626,655,313,309,661,1058],[1201,237,1202,266,2378,2144,79,2086,1180,2644,2599,1182,1282,263],[1181,1194,2387],[1218,168,1201,171,1202,1189,1226,3613,265,270,266,237,1505,200,3667,3668,2599,2763,1180,2644,1216,2313,2319,76,1329,1350,155,63,1232,2384,2400,1697],[1218,1202,1201,3669,183,166,1475,2386,170,182,1180,1185,2599,2378,137,1181,1449,69,2380,1366],[1202,2915,137,1223,266,2378,2377,2313,1201,171,1189,3613,78,265,270,237,1350,1329,1216,100,159,2389,3586,1994,177,1344,2384,2392,1271],[1202,1218,3670,2377,2178,1354,1184,2915,137,170,1223,1890,3671,3130,85,236,1216],[2115,3205,2377,2178,1354,2378,2915,137,1181,1223,266,1505,85,1216,1238,234],[1226,1189,3613,265,237,1708]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk15 : checkLearnList db 3575 learnChunk15 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk16 : List (List Nat) := [[129,126,3597],[1202,1201,3673,3672,2374,2169,3515,1890,3675,1225,1216,171,170,86,1475,3674,183],[1354,3528,2377],[3677,2915,1202,137,1223,179,266,3617,2178,2377,2378,1201,1218,171,167,3124,1184,1216,1189,191,85,3586,76,270,1994,1350,177,100,1344,2384,2392,1271],[1202,3677,2378,2915,137,3617,1548,1223,2377,2178,159,266,179,3678,123,2313,3205,1475,191,3601,1216,85,2217,3586,76,1182,1344,263,2384,2392,1545,1271,193,100,1189,1350,270],[3147,3145,3148,3146,3149,3150,3377,1174,3151,3625,3650,3624,1176,1171,32,3665,3666,1201,1175,12,595,652,312,3154,3155,661,657,1061,3676,189,3679,2374,2395,2169,3515,2378,2144,1890,1354,3675,2377,1216,1180,86,190,1282],[3660,1218,2378,2144,79,1185,1213,170,183,1475],[1202,3681,1201,3660,1218,171,1229,69,2644,1181,3613,2599,183,1180,1475,2386],[3660,1202,1201,1218,171,3681,3682,2377,2178,2313,1354,1181,2915,137,2599,1223,1290,266,2217,1238,1216,234],[1202,1201,3683,2169,3515,2144,79,1890,1213,3675,183,1225,1475,170],[3660,3677,1218,3681,2915,137,3124,3617,1223,2178,179,2129,1213,76],[3148,3147,3624,1996,1202,1201,1171,657,538,2437,3684,3685,2374,2169,3515,2378,1890,1354,3675,2377,1216,1229,2217],[3149,1176,1175,1171,1082,1101,658],[3149,3148,3146,3147,3145,3377,3624,1176,1174,3151,3150,1171,32,3650,3625,3389,1996,1175,3665,3666,3680,3686,625,313,309,3687,454,821,789],[1220,2397,3300,3170,2299,3222,1184,3223],[3660,1202,1201,1218,3681,171,2470,1189,3000,3081,1229,1213,69,2386,54,1181,1475,1217,2599,192,265,1574,1376,263],[3148,3149,3146,3147,3145,3377,3389,3625,3624,1176,1174,3151,3150,1171,32,3688,3638,3660,3650,1996,1202,1469,537,2383,2399,2408,2416,500,782,3689,3690,2169,3515,2144,79,1213,183,2470,1188],[3148,3147,3149,3146,3145,3688,3377,3624,1176,1174,3151,3150,1171,32,3650,3625,3389,1996,3691,781,452,500,2408],[3146,3149,3145,3148,3147,3692,3377,657,661,3688,3624,1176,1174,3151,3150,1171,32,3650,3389,1996,12,952,1047,1031,544,2436],[3148,3147,3692,3688,3650,3377,3624,3389,1996,1202,1201,1176,1174,1171,661,657,3693,3660,570,537,3165,955,1220,361,2436,3685,2374,2169,129,3515,2378,1890,1354,3251,2377,1644,1229,2644],[3165,1220],[1202,2377,2178,2262,1354,1216,2378,3400,1181,2379,234,2299,1238,1217,266],[2115,1202,1201,3677,1218,2378,171,167,2470,3124,1189,1180,2599,2166,1181,266,2387,1227,1890,228],[170,2212,1475],[2385,2393,1305],[1189,1669,136,227,1186],[3147,3145,3148,3146,3149,3694,3692,3688,3377,3624,1176,1174,3151,3150,1171,32,3650,3625,3389,1996,1202,1201,1175,12,598,3155,447,452,453,1064,950,3696,2115,3165,3695,189,3697,2374,2395,2169,129,3515,2378,2144,1471,1890,1354,1180,2380,3251,2273,3698,1188,192,1282,237,3699,1321,1428,251,2401,208,1544,1616,201,133,3700,183],[3147,3145,3660,3695,3165,3389,1996,1201,3696,816,1229,789,69,3519],[3660,1201,1218,3697,171,2470,3000,1189],[1202,3703,2169,3515,2144,79,1213,183,2470,1188],[3147,3148,3149,3146,3145,3650,3377,3624,3625,3389,1174,3151,1996,1176,1175,1171,3150,32,3688,3692,3694,3701,3660,3695,3704,789,452,500,628,2409,3702],[3147,3148,3149,3145,3146,3377,1996,1171,802,31],[3148,3146,3145,3149,3377,3624,3705,3538,3650,3150,1175,1174,3625,638,595,3389,3151,1176,1171,3706,2421,1090,481],[3148,3146,3149,3705,3538,3650,3377,3624,3625,1174,3151,1176,1175,1171,3150,595,637,3707,493,480,715,1052],[3148,3146,3147,3145,3149,3705,3538,3650,3377,3624,3625,3389,1174,3151,1996,1176,1175,1171,3150,3708,19,626,799,782,493,480,1052],[3147,3145,3148,3146,3149,3705,3538,3650,3377,3624,3625,1174,3151,1176,1175,1171,3150,3709,3119,19,351,626,625,799,657,1099,1057,481],[3149,3146,3145,3705,3710,479,491,490,3538,3625,3377,3389,1174,3151,1176,1175,1171,1056,1055,804,799,2421],[2115,3677,1218,2378,3124,3668,1180,2599],[3148,3149,3146,3145,2704,479,1202,2679,271,1201,2677,244,3538,3624,3389,1175,1174,3150,598,599,2419,3696,2115,3547,3165,1469,3695,2383,2399,3712,2374,2395,2169,129,3515,1194,2378,2144,79,3263,3317,1471,1951,1354,1180,227,2380,154,2273,3698,1427,1798,1188,1301,2396,279,192,210,1318,1282,1652,132,251,237,280,1490,1234,197,133,1347,1898,287,215,1353,1431,189,262,1313,1217,90],[3149,3625,3377,1174,3151,1176,1175,1171,3650,3705,3710,490,491,479,3711,3713,351,1060,1059,570],[189,1202,1425,1621,183,290,2011,3569],[1225,3130,224,1224],[3149,3145,3148,3146,3389,1202,1201,1175,1174,3150,2413,2430,3154,3155,2804,450,288,189,646,647,645,3715,171,201,3716,1226,183,1538,1505,202,289,1969],[3149,3145,3148,3146,3389,1175,1174,3150,2416,810,811,623],[3147,3148,3145,3146,3149,3150,3377,1174,3151,3714,1171,17,3407,3625,1176,1175,3717,18,3718,450,456,1051,1052,540,812,1092],[3149,3146,3145,2413,2430,451],[3147,3148,3149,3146,3145,3377,1171,3714,17,3625,3389,1174,3151,3150,3407,3719,3720,18,455,505,2408],[3148,3146,1175,1174,585,589,591,824],[3148,3146,3149,1176,1175,1174,1171,651,1063,825],[3149,3148,3146,3147,3145,3150,3377,3625,3714,1171,17,3722,312,3389,1174,3151,1996,26,3723,824,826,786],[3148,3146,1175,1174,646,645,662],[3149,1176,1175,1171,825,824,662,1065],[1202,1185,2378,137,1186,1449,2379,2380,1366],[2374,126,3416],[1201,171,1423,3613,170,182,166,3727],[2927,3728,1201,237,2378,2095,2086,1185,3400,3251,2379,1447,1585,1471,2397,144,141,1545],[2927,2387,3251,1181,234,1238,2376,1447,137,1219,2115,118,85,1505],[2927,3728,1201,237,1202,1226,3613,266,3730,3731,1185,137,1219,2115,119,2377,1585],[2095,79,1217],[1180,2313,62,154,1231,3480],[1181,234,2377,99,1585,2379,3300,1366,3400,2380,89,1776,1378,300],[2115,3734],[1202,3733,2927,3728,1775,183,1188,236,1201,237,2387,3251,1181,1365,234,2006,2396,2079,3736,2377,99,3735,2313,1585,3476,2915,2379,119,163,1301,1366,3400,1184,210,187,2380,89,182,1780,1776,1785,252,242,188,1953],[1775,2927,1181,1365,234,3736,2006,2079],[2102,1217,2388,65,3727],[2927,3728,1201,237,1202,3729,3732,183,1188,243,236,3130,1505,1621,3733,3737,3739,1181,3738,234,2377,2006,1585,226,3727,119,182,1184],[1202,3730,3733,266],[179,1202,266,2927,167,2387,3251,1181,234,1238,2376,54,1447,1433,137,1219,2115,118,122,2377,1188,1301,243,3476,1365,99],[2927,167,1202,179,3742,1185,2915,137,1433,1219,2373,2115,118,122,2377,1188,243,68,1365,1301,99,3476],[2927,3728,3741,3743,167,1201,237,2387,3251,1181,234,2006,2396,1219,2373,2115,116,2377,1433,1585,122,2379,1301,1366,3400,3476,89,85,99,1545,1365,192,243,1188],[2927,3728,3741,3743,167,1202,3744,1185,3739,2915,137,1433,1219,122,2373,2115,118,1301,2377,1188,3476,243,99,1365],[2927,3728,1775,3741,1201,237,2387,3251,1181,1365,3738,234,2377,2006,1585,2396,2379,3300,163,1432,1366,3400,1452,89,159,1545,3735],[3149,3147,3145,3148,3146,3721,3377,1171,3714,17,3625,1174,3151,1202,1201,1176,1175,3150,12,3722,3154,3155,312,3724,2927,237,3725,456,3726,651,650,3728,3740,189,167,3741,3743,3745,183,180,1188,243,236,1775,3746,1185,3739,2915,137,3738,1432,2377,159,1585,2379,163,1452],[3148,3146,1175,1174,810,313,811,623],[3149,3148,3146,3748,1176,1175,1174,1171,819,662,1058,624,450],[3148,3146,3149,3748,1176,1175,1174,1171,3749,623,309,456,1058,1100,663],[1202,183,1201,237,3130,236,265,1188,171,3729,2617,129,1186],[1201,171,3729,1423,129,182,1186],[2384,2400,2007],[2927,2804,233,2086,1365,1201,1202,2914,2913,1219,183,1188,3399,1185,1629,258,254,1775,236,1229,2379,2286,108,1585,1471,1186,2185,154,2380,227,1427,234,3753,2008,188,1231,2383,2399,1518],[2804,1202,2914,2913,1219,183,2927,1201,237,3752,1188,236,1505,289,233,3399,1629,258,1621,1775,3751,2378,2095,79,2086,1185,1630,1365,3251,285,3754,2377,99,2313,1585,1184,3476,2379,163,182,1301,187,210,1927,2392,105,1781,1780,1997,242,300,291,164,1969,201,308,1357],[2927,2804,233,1629,258,1775,237,2914,2913,1219,1229,2379,2286,69,2299,1585,1365,154,108,3480,1231,188,2008,3753,2389,2376,1982,91,1338,1382,180],[1202,183,1384,3176,1201,1188,3399,2380,1449,2927,236,237,2376,89,1785,1780,1776,188,252,242,1953],[2379,2399,164,1806],[2927,2804,233,2010,1202,2914,2913,1219,183,1201,237,3751,3752,1188,3399,236,1775,1629,1505,254,258,289,3755,3668,1760,234,285,3756,2377,68,2313,1585,1184,1365,2379,163,182,99,1366,1384,3476,2380,3176,3081,1301,1449,187,210,3251,3757,1927,2384,2392,1781,300,1378,2915,3758,1231,1639,188,222,1786],[1201,2927,2804,233,1202,2914,2913,1219,183,3759,167,1188,3399,1629,258,1775,236,2010,195,179,237,2377,68,2313,1585,1184,1181,1365,2379,163,191,182,234,99,1366,1384,1545,3476,3081,289,1301,1760,187,210,285,1780,3757,2392,1927],[1202,2914,2913,1219,183,2927,3759,167,1188,2804,233,1201,3399,1629,254,236,2010,195,237,3760,1229,2286,1180,190,3756,285,1760,289,1545,1238,2389],[1545,1447,2397],[3148,3147,3149,3146,3145,3721,3377,1171,3714,17,3625,3389,1174,3151,1996,1202,1201,3150,3747,18,29,2914,2913,2927,1219,237,183,3748,3750,818,820,788,540,2010,2409,2804,233,3759,167,179,195,1188,3399,236,1775,1629,258,3761,2378,2095,79,2086,1185,1365,3251,3762,289,1630,285,3754,2377,99,2313,1585,1184,3476,2379,163,182,1301,187,210,1927,1780,2392],[2377,2262,1585,3400,2379],[2914,2913,1219,3689,179,1201,237,1181,234,2006,3764,1229,2185,2286],[3149,3146,3145,2914,2913,1219,3389,2927,455,505,2409,3741,3728,3689,179,3765,2387,3739],[1201,258,2915,2086,2397,2376,2804,1202,2914,2913,1219,183,1238,266,289,2025,1760,144,285,1471,2379,1229,2377,2313,2161,1184,254,170,182,1635,1384,270,3081,1987,1182,287,2079,1358,1290,2383,1301,3758,219],[1202,79,2914,1220,2913,1219,183,1505,3130,1603,289,2025,2386,182,291,144,1186,1969,2379,1229,1182,2377,2079,1378,1290,102,201,1338],[2804,233,1201,237,2913,2914,1202,1220,2915,126,2086,1185,1787,3251,3767,3768,236,141,2161],[2915,3767,1185],[2025,89,91,1991,1985,2385],[2914,2804,3769,189,1413,1202,2913,1219,183,1201,237,179,2025,195,2012,218,186,167,1188,236,3399,233,1787,1181,234,3770,3455,2377,1229,2379,2286,2299,1186,1338,2185,3222,1294,2009,3176,3771,1238,300,1986,1985,287,2385,1519,1319,2391,187,1301],[69,68,1229],[2378,2914,2313,3455,1338,144,102,1378]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk16 : checkLearnList db 3675 learnChunk16 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk17 : List (List Nat) := [[3147,3145,1201,237,2804,1202,2914,2913,1219,183,3389,1996,785,786,3769,167,179,189,1188,2025,236,195,3773,3772,79,3774,2377,1229,2379,2286,1186,1338,3222,102,2009],[3147,3145,3389,1996,572,819,787],[2376,2915,1216,2086],[3777,1220,2470,179,1188,1227,3773,228,1216,2262,54,1229,2185,2379,1294,2299],[3149,3146,3145,3148,3147,3763,3721,3377,1171,3714,17,3625,3389,1174,3151,1996,1202,1201,3150,18,2914,2913,1219,183,3766,3776,785,786,817,3778,539,2434,3775],[3149,3146,3145,455,505,2402],[3148,3146,3147,3145,3389,1996,1175,1174,593,786,826],[1539,236,1201,3399,1202,3764,2115,1220,2376,2397,2915,3300,1185,2299,1585,1217,2213,3716,170],[1539,3782,2086,68,2915,2115,1220],[1201,237,1181,234,2006,2079,1180,2286,60,1366],[3764,2115,1201,237,1202,195,3784,2378,79,1185,1217,3251,54,86,1180,1545,2273],[1539,1202,1538,183,1224,1414,228],[1201,1539,3399,1202,237,236,3783,167,2137,3786,3785,2086,69,68,66,137,2115,1239,1219,3422],[2262,68,1216],[183,179,1425,2006,193],[3777,1539,3788,2115,1220,1201,3399,2804,1202,1216,54,1180,2079,2273,3789,1219,2375,2319,2802,137,2379,2644,2303,1471,2006,171,2380,262,1224,1434,1571,139,230,1258],[3147,3145,3389,1996,1202,1201,312,3781,1539,825,787,3787,3777,3788,2115,1220,3790,2086,69,2378,137,1366,1219,183,1425,171,3786,60,1180,2079,2273,3789],[1201,237,1202,3764,2115,1220,2376,2397,2915,126,3300,1185,2299,1585,1471,3251,1217,141,144,266,1545],[1201,237,2387,2374,69,66,1239,3423,2388,65,3727],[3793,2286,54,3400],[1202,1201,237,3793,3764,3792,2115,189,3794,1180,2079,2273,2006,266,179,224,1219,2375,2319,2802,134,137,2379,1189,1471,201,2380,1427,2395,1185,3251,3699,1544,1321,251],[2262,3788,1386,2024,101],[2401,208,1340],[3795,3796,2115,3777,1220,1216,54,1180,2273,2079,189,1202,1201,183,2470,179,180,1188,1227,2006,3399,243,228,193,2644,1322,2617,2012,2319,1182,1186,1384,195,202,79,163,154,3480,3797,1584,1540,2385,204,1340],[3795,3777,3796,2115,1220,189,1202,1201,1216,2389,54,1180,2079,2273,3798,1219,2319,2802,137,2379,2644,1189,2006,201,266,1544,1282,3699,2395,1321,1185,251],[3147,3145,3389,1996,1202,1201,785,786,3795,3777,3796,2115,1220,3799,2086,69,137,1219,179,1227,65,1217,1182,54,2079,1180],[3148,3149,3146,3147,3145,3721,3377,1171,3714,17,1176,1174,3151,3150,3779,12,3763,3625,3389,1996,3780,3791,2402,3154,3155,3800,825,545,787],[3148,3146,3147,3145,648,1046,1045,788],[1220,1184,3170,182],[1539,236,3793,2377,2262,3400,2379,2299,1217,224,1224,3803,2973,115,1603,1186,3224],[1201,2927,237,1202,2376,2397,2915,3300,3170,1471,2299,3224,144,1217,3762,266],[1539,236,1201,237,1621,1220,171,2115,3804],[2377,2262,3455,1217,119,2299],[3148,3146,3389,1996,1202,1201,1175,1174,2927,237,3793,3802,1539,662,236,649,3805,3806,167,2137,3733,1181,234,2006,3462,226,1224,183,1425,3807,1180,57,54,3400],[3147,3145,3148,3146,785,786,648,1048],[1220,1184,2915,126,170,1185],[3793,1202,1201,2377,2262,3804,3400,171,2379,1425,183,2011,3810,120,118,1471],[1202,2376,2397,2915,3300,3170,1471,2299,3224,144,1217,1545,266],[1201,237,1539,236,3812,3811,1220,2115],[3793,3400,1217,2379,2299],[1539,1201,237,3793,236,3813,167,2137,3786,195,3814,2389,2262,54,2115,1180,2273,2006,1545,3462,86,1181],[3146,3145,3149,3148,3147,3150,3377,1174,1175,1996,3151,3389,3625,3714,1171,17,3721,3763,3779,1176,12,3801,3808,3809,2019,951,1031,546,2442],[1223,2217,2319],[3148,3146,3147,3145,3389,1996,1175,1174,649,787,828],[3777,2115,1220,54,1180,2273,2217,3817,266,76,1282,2166,1182,3462],[3146,3145,3149,3148,3147,3377,1171,3714,17,3625,3389,1174,3151,1996,1202,1201,1176,1175,3150,3721,3763,3779,12,3801,3808,3809,1539,3815,3777,3788,2115,1220,3818,3816,1047,2742,3154,3155,243,189,3819,1548,1216,2374,2086,69,1322,2378,137,159,1223,1452,266,163,1238,2299,3423],[3147,3148,3149,3145,3146,3377,1171,3150,1174,1175,3820,3538,3714,3625,2770,17,3151,1996,798,29,3750],[3148,3146,3538,1175,1174,589,591,806],[3145,3147,3148,3146,3149,3820,3538,3377,1171,3714,17,3625,1174,3151,1176,1175,3150,2770,3822,798,3821,624,623,3407,2019,805,483,1079],[3148,3146,3149,3147,3145,3823,3820,3377,1171,3714,17,3625,3389,1174,3151,1996,1176,1175,3150,18,798,351,482,494,1060,3776,817,786],[3148,3147,3149,3146,3145,3823,3820,3538,3377,1171,3714,17,3625,3389,1174,3151,1175,3150,2768,482,494,2419,3781],[3149,3146,3145,3538,3389,482,800,2419],[1226,1621,1220,119,120,115,1471,2021,160],[2804,262,1226,236,2377,68,1787,254,1635,270,3827,2915,126,1185,3251,252,1603,2026,182],[1539,236,2677,2804,290,2679,262,1201,244,1202,1621,1226,171,183,3786,1279,1280,3828,2115,1220,2915,126,2086,1185,3251,1603,3272,182,2031],[1202,2303,3455,119,120,1471,137,118,2021,1280,160],[167,1279,3786,1539,236,2804,262,2377,68,1787,254,1635,270,3830,2915,116,126,1185,1184,3251,252,2026,182,227,1224],[3786,222,1202,1181,1760,234,249,214,285,2028,1425,3462,1180,57,60,1366],[2542,1970,181,60,1180],[1202,79,2378,222,2115,2677,2804,290,2679,262,183,186,1425,1280,105,3833,2379,57,3317,1471,1180,227,2380,2273,181,1427,2028,249],[2804,3829,189,2679,1201,2677,244,290,3831,2115,1413,167,3786,195,1279,1539,236,262,1202,271,1787,258,3832,2378,1185,3251,252,3834,1224,228,227,2026],[2387,69,66,75,1194,234,249,1517],[2677,2804,290,1539,1202,2679,271,1201,244,236,3829,167,1279,3831,2115,3836,3835,128,126,3455],[1202,1181,1760,249,3462,285,2028],[3837,3777,1539,3788,2115,2765,1413,1220,2677,2804,290,2679,262,1202,271,1201,244,1216,1787,54,258,176,1180,3786,1279,2273,195,222,3838,2378,86,1282,2395,3462,1185,2031,3834,227,1224],[3147,3148,3149,3146,3145,3823,3377,1202,3820,2679,271,1201,2677,244,3538,1171,3714,17,3625,3389,1175,1174,3150,3824,3825,1539,3826,2742,587,803,2419,3837,3788,3839,2387,2086,69,1194,2378,2542,1366,2763,3462,3786,1180,60],[3147,3148,3149,3145,3146,3377,3389,1174,3151,1171,3150,3625,3714,17,3820,3538,3823,3840,3407,484,494,2418,18],[3147,3145,3150,3377,1174,1176,3151,3841,3153,10],[1199,2388,1198,2379,2983,3222,1229,1184,2377],[3147,3148,3146,3145,3149,3842,3843,1168,1169,6,5,3156,1419,1170,1166,3150,589,591,590,791,2414,2404,727,728,1742,1099],[3147,3145,3842,1169,1168,3150,425,426,735],[3148,3149,3146,3147,3145,3842,3843,1168,1169,6,5,3156,1419,3150,3845,2406,793,1037,738],[1198,2379,1199,2225,1230,2378,2086,1185,2226],[3145,3147,3148,3146,3844,3842,3847,3843,1168,1169,6,5,3156,3150,611,610,3846],[2804,233,1787,2386,2388,1474,1455,187,234,1181,56,3176,1505,2018,1319,86,280,2385,2393,64,1253,2017,2383,176,1932],[1587,2377,1199,2388,1198,2379,1182,2079,1180,2386,1423,1476,58,1254,201,1193,2804,288,2319,2115,1219,2074,3849,167,2137,54,2017,1248,64,234,1356,1181,283,187,56,1699,3176,276,2018],[1587,2377,1199,2388,1198,2379,1182,2079,1180,2386,1423,1476,58,1254,201,1193,2804,288,290,2319,2115,1219,2074,233,3850,2086,66,52,2378,1248,2017,234,263,64,3668,1356,289,283,187,2072,1950,183,276,3176,2018],[54,2845,1225,1227,166],[3147,3145,3842,1587,2377,1199,2388,1198,2379,1182,2079,1180,2386,1423,1476,58,1254,201,1193,2319,2115,1219,2074,3847,1169,1168,3150,2804,425,426,288,736,737,3851,3852,1216,52,1225,2807,228,3176,1708,192],[3148,3147,3146,3145,3149,3842,2074,1587,2377,1199,2388,1198,2379,1182,2079,1180,2386,1423,1476,58,1254,201,1193,270,2115,3847,3843,2319,1168,1169,6,5,3156,1419,1170,1166,3844,2114,3848,3853,2406,791,792,2094,54,2845,1223,1089,2927,2095,2102,1181,234,1455,288,1461,1432,162,155,1394],[3147,3148,3149,3146,3145,3842,3847,3843,1168,1169,6,5,3156,1419,15,2413],[3148,3147,3149,3146,3145,3855,3842,3847,3843,1199,2388,1198,2379,1182,1168,1169,6,5,3156,1419,1587,2074,2079,2377,1180,3854,424,2402,2406,3503,2094,54],[3146,3145,3148,3147,3842,1742,3847,3843,1168,5,1419,1170,1029,429,959],[2313,2066,2378,1199,2388,1198,2379,1182,2319,2169,1221,226,1181,224,66,1214,1238,167,190,1279,1188,75,118,1457,1184,231,182,1929,1793,276],[1198,2379,2066,2378,1199,2388,1182,2319,2169,1221,226,1181,227,1738,70,1254,2915,2377,2313,68,1711,244,3668,289,3858,1930,1708,1282,2127,231,85,1457,1253,1214,2384,75,2383,1279,1520,171,166,199,294,1425,1793,118,276,1401,1931,2398],[1199,2388,1198,2379,1182,181,2804,1254,290,201,2071,186,218,1926],[2804,1198,2379,1254,290,1199,2388,1182,1214,1226,2386,52,181,1279,75,1457,278,3860,1425,1621,200,288,1193],[2804,1198,2379,1199,2388,1182,226,1181,70,1254,290,1767,233,224,238,66,3668,289,1238,3861,189,167,190,1279,1180,75,2386,1457,1193,278,231,288,2071,1251,228,1929,276,1793,187,3860,186,2034,1928,221],[1225,166,1226,3613,2127,171,266,3269],[1198,2379,2319,2066,2378,2169,1221,231,1199,2388,1182,2870,54,1180,1343,181],[189,70,1199,2388,1198,2379,1182,226,227,52,166,172,1180,2166,2212,289,1425,2558,1194,228,225,243,1273],[2355,266,192,2073,1425,2558,228],[3149,3146,3145,3148,3147,3856,3842,1168,1169,6,5,3156,3150,3843,606,604,605,585,3855,3847,1199,2388,1198,2379,1182,2319,1419,1166,2406,2804,1742,3857,2449,2066,2378,2169,1221,227,226,1738,1181,70,1254,290,3859,3862,1930,3863,3865,1279,75,3864,3866],[3145,3146,3148,3147,3856,3855,3842,3843,1168,1169,6,5,3156,1419,1166,3150,585,605,604,606,3867,364,1037,794,2446],[3147,3149,3145,3148,3146,3868,3856,3855,3842,3847,3843,1168,1169,6,5,3156,1419,3150,2414,2402,587,588,1031],[3147,3145,3869,3868,3855,3842,3847,1169,1168,3150,427,428,736,737,1028],[3149,3148,3146,3147,3145,3868,3855,3842,3847,3843,1168,1169,6,5,3156,1419,3870,2406,3869,1035,3856,3150,608,738,1039],[3149,3146,3145,3148,3147,3842,3847,3843,1168,1169,6,5,3156,1419,3870,2406,3868,3869,3503,3856,3855,1199,2388,1198,2379,1182,2319,1170,1034,1035,3871,584,966,2066,2378,2915,2169,1221,227,226,3866,1738,1181,1217,70,2262,66,2115,1930,2113,261,162,158,1765],[3149,3148,3146,3147,3145,3842,3847,3843,1168,1169,6,5,3156,1419,3150,3855,3856,3868,3869,3870,2406,3872,607,609,796,1032,739],[3251,3176,2386,1199,2388,1198,2379,1182,1944,64,1319,283,187,279,1503,1699,252,276,1847]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk17 : checkLearnList db 3775 learnChunk17 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk18 : List (List Nat) := [[1198,2379,1587,2377,1199,2388,1182,2079,1180,2386,1476,58,1254,2804,290,1423,2319,2115,1219,186,218,1926],[2385,64,1304],[3146,3145,3148,3147,3149,1587,2377,1228,2378,2086,1311,2391,2383,1199,2388,1198,2379,1182,2079,1180,2386,1423,1476,58,1254,201,1193,3250,1185,2319,2115,1219,2074,56,3176,1168,1169,6,1170,1166,2804,426,1742,360,288,1099,3874,54,179,194,2470,1216,2054,1188,233,276,1787,254,3875,1908,2400,3876,1319,283,187,1699],[3148,3147,3146,3145,3149,3842,1587,2377,1228,2378,2086,1311,2391,2383,1198,2379,1199,2388,1182,2079,1180,2386,1476,58,1254,56,2115,3847,3843,1168,1169,6,5,3156,1419,1170,1166,3877,2412,790,793,1061,2095,1467,3423,62,1239,1383,290],[3145,3147,3148,3146,3149,3873,3842,3843,1168,1169,6,5,3156,1170,1166,3150,3878,636,711,713,1063,1742,360,1102],[3146,3145,3148,3147,3149,1168,1169,6,1170,1166,426,1742,360,1098],[3147,3148,3146,3145,3149,3873,3842,1587,2377,1228,2378,2086,3250,1185,3847,3843,1199,2388,1198,2379,1168,1169,6,5,3156,1419,1170,1166,3150,3251,3879,635,3880,2412,791,792,1063,2927,2095,1217,3423,1239,3300,237,1447,3269,266],[3148,3147,3149,3146,3145,3842,1587,2377,1199,2388,1198,2379,1182,2079,1180,2386,1476,58,3847,3843,1168,1169,6,5,3156,1419,3881,2411,2417,1749],[1587,2377,2114,1199,2388,1198,2379,1182,2079,1180,2386,1476,2319,2115,1219,2074,1272,1223,194,2851],[3146,3145,3148,3147,3149,3842,1587,2377,1228,2378,2086,3250,1185,3251,3883,368,357,2066,3847,3843,1168,1169,6,5,1419,1170,1166,555,1086,963,713],[3147,3148,3145,3146,3149,3873,3842,3847,1168,1169,6,5,3156,1170,1166,1587,2377,1228,2378,2086,3250,1185,3882,15,357,2114,1459,368,3251,154,3883,3884,1082,2927,1775,1433,233],[3146,3145,3148,3147,1168,1169,6,5,3156,1419,1166,711,709,2449,2446,1742],[2376,54,2095,1212,2169,167,1222],[1199,2388,3224,1198,2379,3887,1217,3423,2137,1239,3300,1222,193,2169,1425,2378,192,1447],[1199,2388,1198,2379,1182,1217,1226,2376,2095,181,182,2169,1228,1222,2377,85,2313,1184,1325,119,183,1621,3269,237],[2378,2095,1447,1239,266,237,3269],[1198,2379,1199,2388,3224,3888,3889,1182,263,3300,3890,1228,2377,2313,1181,1212,169,1325,2804,233,2169,1629,176,1239,3288,2361,1711,3269,254,183,266,1793,1447,276,118,1906,1184,2400,3258,1588,172,238,1268],[1198,1199,2388,2379,1182,3888,3889,263,3300,1795,3224,224,3890,1228,1181,2377,2313,1212,169,3891,93,85,1326,268,1773,276,1793,182,3130,1184,3269,119,237,1621],[1199,2388,3224,1198,2379,1182,3888,3889,263,3300,3892,1222,2169,129,2378,3269,1447,266],[3149,3146,3145,3148,3147,3885,3873,3842,3847,3843,1199,2388,1198,2379,1168,1169,6,5,3156,1419,1166,3150,631,629,630,3886,2411,2417,1742,1749,794,2449,3893,2387,2374,2102,70,3423,1239,1588,3300,237,1222],[3146,3145,3148,3147,3149,3847,1168,1169,6,5,3156,15,1769,2391,2383,368,357,1199,2388,1198,2379,1182,2319,1419,1170,1166,2446,2066,710,2378,2915,1083,2169,1228,1223,1221,2377,264,227,226,224,2313,1272,1181,68,1737,265,85,1214,179,194,1189,1267,119],[2927,1199,2388,1198,2379,1182,2319,2066,2378,2169,1228,1221,2377,226,2313,1181,2102,68,1214,167,1188,1235,192,190,1238],[3145,3146,3148,3147,3894,3873,3842,3847,1168,1169,6,5,3156,15,368,357,3885,3843,1419,1170,1166,3150,3886,642,3895,3896,2447,961,1040],[3146,3145,3148,3147,3149,1168,1169,6,5,3156,1419,1170,1166,2446,1085,797],[2137,167,1223,1212,2313,2377,2114],[1214,2313,2377,1228,1248,56,236,1425,2558],[3462,169],[1199,2388,1198,2379,1182,2319,3899,2862,1223,263,3900,2095,1228,1181,2553,3901],[3147,3145,3148,3146,3873,3842,3847,3843,1199,2388,1198,2379,1182,2319,1168,1169,6,5,3156,1419,1170,3150,3885,3894,15,357,368,3897,641,643,3898,2927,712,3896,959,3902,2086,2102,2915,1223,263,2137,3900],[3148,3147,3149,3146,3145,2386,2377,2115,3842,3847,3843,1199,2388,1168,1169,6,5,3156,1419,2411,2412,2213,179,54,1217],[3147,3148,3145,3146,3149,3903,3873,3842,3847,3843,1199,2388,1198,2379,1182,2319,1168,1169,6,5,3156,1419,1170,1166,1587,2079,424,2377,2115,1228,1180,1219,2378,56,2386,2086,2066,1476,1423,3250,58,1185,1254,201,1193,3904,15,3503,554,1459,2114,368,179,154,1223,963,582,2558,1087,243,1775],[3146,3145,3148,3147,3842,3847,3843,1168,5,1419,1170,427,1742,360,958,959,713],[179,193,1189],[1199,2388,3224,1198,2379,2378,2915,1228,2377,2262,2313,1352,1217,3423,1239,265,3907,1220,2394,118,1325],[3146,3145,3148,3147,1168,1169,6,5,3156,1419,1166,1045,1047,2448],[1198,2379,2319,1199,2388,1217,1223,2376],[2137,179,3866,1216,1224,2262,54,1228,1180,86,2166],[3149,3145,3146,3148,3147,3905,3903,3873,3842,3847,3843,1199,2388,1198,2379,1182,1168,1169,6,5,3156,1419,1166,3150,3906,2412,3224,3908,2086,2066,3909,633,711,2448,3910,263,3300,3911,1220,2115,2377,2262,1352,1239,1216,2361],[2804,189,1199,2388,1198,2379,1216,167,1212,2386,2373,2313,1412,2377,3250,1228,2378,56,1185,1425,227,193,218,1883,1224,252,186,2035,58,194,1926],[2378,167,1188,192,118,1238,234,2273,1235],[1425,2558],[2804,189,1935,1199,2388,1198,2379,1182,3913,2387,2374,2086,74,2378,2915,1228,2377,68,3914,1227,226,3915,192,118,1238,1413,1184,2273,191,182,1235,1880,176,212,1258,1936,163,2385,2401,1584],[3916,2262,54,1228,1180,2378,86,2166,2086,1212],[2115,1228,1220,1184,2378,126,2213,1185],[1199,182,1198,2379,2319,1216,3918,2377,2313,1184,1212,119,114,166,1425,2034,118,183,172,1740],[2086,2378,2915,1228,1220,68,118,3915],[3919,2376,2262,1220,2115],[3917,1226,3920,3921],[263,3911,2086,2378,1228,2262,68,1238,3915,192],[2115,1228,3918,1220,2378,3258,126,1185],[3920,224,1224,3924,2377,3810,119,3613,143,2361,1352],[1199,2388,1198,2379,1182,264,3923,3920,3921,3925,3777,1216,1220,2262,2115],[3146,3145,3148,3147,3842,3926,3847,3843,1168,5,1419,1170,427,1742,360,3922,959],[3147,3148,3146,3145,3149,3905,3903,3873,3842,3847,3843,1199,2388,1168,1169,6,5,3156,1419,1170,1166,3150,3912,632,634,3926,3927,2412,3908,796,795,1217,2086,1064,3887,3889],[1199,2388,1198,2379,1182,1217,2376,2262,2115,1228,1220,2378,86,54,2086,1180,1212,3901,181,167,1310,1227,228,1189,193,171,1885],[3929,179,2137,2804,189,1198,1199,2388,2379,1182,263,3300,3224,1239,193,3907,1425,265,192,1352,2995,2377,3250,2018,1224,2115,1228,276,1413,2378,56,176,214,1180,3901,1968,2401,208,1750,1843,2383,177,1648],[193,171,1885],[1199,2388,1198,2379,1182,3901,3929,263,3300,1185,227,2018,276,1968,2401,208,1750,1843,2383,177,1638],[3929,179,2137,2804,189,1198,1199,2388,2379,1182,263,3300,3224,3930,2262,54,2115,1228,1180,1212,1413,2378,86,176,3931,1425,1189,214,265,3932,1352,3250],[1198,1199,2388,2379,1182,3929,263,3300,3224,3933,2086,2378,1228,2377,2262,1352,1239,265,3907],[3148,3149,3146,3147,3145,3903,3873,3842,3847,3843,1199,2388,1198,2379,1182,1168,1169,6,5,3156,1419,3150,3928,2411,2417,427,428,3224,756,757,755,3929,263,3300,3934,1220,2115,119,2377,1352,265,2073,2303],[3146,3145,3148,3147,368,3842,3847,3843,1168,5,1419,1170,556,960,710,432,962],[3146,3148,3147,3145,3873,3903,3905,3935,3842,3847,1168,1169,6,5,3156,15,3936,368,3843,1419,1170,3150,960,958,961,759,1040],[2378,2915,1228,1736,2377,158,2313,2113,2394,118,1325],[3146,3148,609],[3146,3148,636],[3146,3148,586],[3147,3148,2448],[3145,3147,740],[3145,3147,741],[3149,1159],[3149,1076],[3149,1077],[3149,1050],[3149,1052],[3149,1053],[3149,1061],[3149,1062],[3149,1063],[3149,1093],[3149,1094],[3149,1095],[3146,3148,604],[3146,3148,585],[3146,3148,629],[3146,3148,606],[3146,3148,631],[3146,3148,589],[3146,3148,611],[3146,3148,642],[3146,3148,605],[3146,3148,630],[3146,3148,641],[3146,3148,591],[3146,3148,640],[3146,3148,615],[3146,3148,614],[3145,3146,3149,2414],[3145,3146,3149,2406],[3145,3146,3149,2402]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk18 : checkLearnList db 3875 learnChunk18 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk19 : List (List Nat) := [[3145,3146,3149,2411],[3145,3146,3149,2412],[3146,3145,3148,3147,5],[3146,3145,3148,3147,6],[3147,3148,8],[3145,3147,765],[3145,3147,762],[3145,3147,742],[3146,3148,637],[3146,3148,596],[3146,3148,616],[3149,1081],[3149,1054],[3149,1055],[3149,1056],[3145,3147,760],[3149,1082],[3149,1083],[3149,1084],[3149,1085],[3149,1066],[3149,1067],[3149,1069],[3149,1070],[3149,1072],[3149,1074],[3149,1075],[3149,1098],[3149,1099],[3149,1057],[3149,1059],[3149,1090],[3145,3146,3149,2417],[3146,3145,3148,3147,15],[3145,3146,3149,2429],[3145,3146,3149,2426],[3145,3146,3149,2428],[3146,3148,595],[3146,3148,597],[3145,3146,3149,2424],[3148,3149,3146,3118],[1223,3899,3777],[3842,3847,3843,1199,2388,1198,2379,1182,2319,1168,1169,3978,3977,3156,1419,1170,1166,3873,3903,3905,3935,4008,3503,357,368,3938,2086,2066,3937,3923,4016,3942,959,712],[4017,3842,3847,3843,1168,1169,3978,3977,3156,1419,1170,1166,3976,422,423,4003,4002,708],[3842,3843,1168,1169,3978,3977,3156,3150,708,3983,3969,793],[3091,1228,2221,86,2166],[3091,167,1311,1216,2383,54,4020,2377,1354,2378,2169,1323,90,1309,1317,168],[2086,2178,2378,1228],[2115,1228,1472,2687,303,90,1239],[1199,2388,3224,360,4022,2069,1198,2379,1182,1168,1169,3978,1170,1166,704,1311,3953,3951,2383,3910,263,3300,1272,4021,4023,2377,2313,1354,2378,2169,1181,2599,1325,3205,1472,1184,303,182,1239,3613,88,90,1254,1317,201],[1199,2388,1198,2379,1182,1587,2079,2377,2221],[3842,4017,4025,3843,1168,1169,3978,3977,3156,3150,4018,3983,4019,4024],[368,3842,4025,3847,3843,1168,3977,1419,1170,701,553,960],[3198,1199,1198,2379,2319,1223,264,1272,4022,3091,167,2470,194,1216,54,4020,1734,2377,1354,2378,2169,1181,2599,1325,3205,192,1184,3931,3258,210,1739,178,1531,2385,2401,1460,1584,2384,2392,163,1328,1686,168,90,1317],[2115,2379,2319,1232,1332,2384,2400,162,1695],[4028,3198,1199,1198,2379,2319,1223,264,1272,2388,1182,263,4022,1456,3091,2115,1228,2221,2378,2144,2687,181,169,1354,1214,90,3250,86,1185,1282,3258,227,250,238,4029,178,2061,237,3614],[368,357,3198,4022,1199,2388,1198,2379,1182,2319,1168,1169,3978,1170,1166,705,3993,3991,1223,263,4028,4030,2377,2313,1354,1214,2378,85,2169,1181,1455,2599],[4017,3842,3847,3843,1168,1169,3978,3977,1419,1170,1166,4025,4026,357,368,4027,4031,3994,961,3896],[4017,3842,3847,3843,1168,1169,3978,3977,3156,1419,1170,3150,3973,421,422,423,3943,958,963,577],[1199,2388,1198,2379,1182,1587,2079,2377,2115,1180,3196],[4017,2704,4032,707,706,703,3842,1168,1169,3978,1170,1166,4018,3952,360],[4017,3842,1168,1169,3978,1170,1166,2704,4032,703,706,707,4035,357,368,3994],[1217,1216,2137],[1354,3528,2453],[2115,1199,2388,1198,2379,1182,4038,2378,2169,1218,3523,3124,1180,3901,3698,1181,1588,70],[1239,1595,303,2383,1472],[1198,1354,2453,1185,170,1475,2804,1226,262,2069,1199,2388,303,269,90,3613,1605,171,200,3269,1744,285],[2804,1749,4039,1795,292,2115,1199,2388,3224,2069,1198,2379,1182,2378,2144,1354,1180,2453,3901,181,1218,1185,1226,1793,170,263,262,276,280,3300,1571,4040,93,86,1282,4041,1472,1794,164,236,1867,1711,171],[2115,4042,2169,1218,1749,4039,1795,2804,1199,2388,3224,1198,2379,1182,2319,2599,226,1180,2386,58,1475,2034,171,2175,3269,1226,1793,266,263,262,280,1238,1571,93,285,1255,1760,2398,200,1327,1193,269,288,1794],[1749,2069,1199,2388,1198,2379,1182,2115,4039,4042,2169,1218,4043,1181,2387,2086,52,70,2915,1180,1588,181,171,1867,3613,164,303,237,1323],[1199,280,1184,182,1354,2915,2378,1749,2388,3224,1198,2379,2319,1933,1267,2382,1482,2383,110,1904,1905,282,272,1571],[2382,2390,1934],[1199,280,1184,182,1354,2378,2169,1218,170,4046,2915,1749,2388,3224,4045,1482,172,2383,110,1588,1904,1905,171,272,1189,1571,282],[2384,2392,1270],[4044,2377,4046,1199,2388,3224,1354,2915,1749,2178,4037,88,85,4048,1244,2383,2378,2169,1184,1218,182,167,1793,1323,4047,90],[3205,119,1425],[4036,3842,4017,4034,2069,3847,3843,1199,2388,1198,2379,1182,1168,1169,3978,3977,3156,1419,3150,3972,3974,4012,4013,3984,3224,1749,4044,2377,2178,1354,2915,4046,4050,1184,4049,182,1226,1793,263,276,4040,88,85,4048,4047,1244,90,2383,1472],[2178,2115,1218,171,52,1180,166,167,193,190,1930,231,1345,1342,2384,75,177,1521,1763,2383,219,1266],[4017,4051,3198,4036,3842,4034,3847,3843,1199,2388,1198,2379,1182,2319,1168,1169,3978,3977,3156,3150,3970,3971,4033,1037,2068,3944,2066,2378,2169,1221,2190,227,226,1738,1181,2178,70,2115,1254,1218,166,52,1189,171,201,4052,1474,1226,219,263,224,1930,231,1345,1342,2384,75,177,1521,1763,2383,2399,290,1275,1461,158],[4050,4038,2378,2169,1181,2129,2599,54,1180],[2804,189,1753,1198,4050,3198,2379,1199,4054,2377,2313,1354,1184,1764,2378,191,182,2169,2129,1880,1218,90,212,167,170,176,1761,1258,2385,2401,163,1584],[2804,1198,4050,4055,2387,2374,2178,1218,3523,52,167,3269,1588,1180,3865,2166,1227,266],[1199,2388,1198,2379,1182,1216,1214,233,2386,2313,2144,3110,1475,2453,1181,2599,226,3574,234,288,236,2361,1238,1193,1711,289,171,3613,2034,183,180,58,172,1477],[2804,4056,4057,1198,4050,1199,2388,2379,1182,2378,2144,86,1354,1180,2453,3901,181,1218,1880,1226,208,263,1282,233,1787,176,1764,204,2070,2385,2393,1755],[2386,1475,1218,1198,2379,2319,183,2175,1740,2034,172],[1180,2386,2804,1226,263,1455,288,265,1752,1193,1189,168,171,1787,1711,254],[4056,2804,1198,4050,1199,2388,2379,1182,4058,2169,1181,1218,2599,226,1180,2386,1475,4060,183,2175,3269,2034,58,172,1254,290,244,1621,288,1193,200,180,1477],[4056,2804,1198,4050,1199,2388,2379,1182,4057,4061,85,2377,1354,1184,2378,182,2169,1181,1226,2599,263,1455],[3842,1198,4017,4053,4050,4051,4036,4034,3847,3843,1199,2388,2379,1182,1168,1169,3978,3977,3156,1419,1170,3150,3973,2804,421,423,959,733,3985,4056,4062,2387,2374,2086,2178,1218,2378,52,2763,1180,1214,181,66,1226,263,1282,289,266,1760,1194,3269,168,171,1764,1425,214],[3198,1266,1315,2383,90,1323],[1329,1548,262],[201,219,4064],[262,290,1350,1924,100,216,1823],[2378,2379,162,158,1398],[2377,1354,2378,2169,1184,3198,4064,210,1328,244,4067,1586,303,90,269,1924,1482,216,2383,1823,1822,1566,100,272,1350],[1198,4050,3910,179,1199,2388,2379,1182,3866,1224,3124,3224,3198,1272,194,2137,2319,4065,2069,4037,4054,88,2377,1254,1354,4046,1184,1933,2378,159,170,2398,2169,1452,1890,163,3557,4066,1425,192,4068,4069,168,189,1322],[3198,4070,2374,2178,3523,3617,3269],[1461,290,1199,2388,1198,2379,1182,263,2319,1472,1566,269,308,1534,276,280,1546],[1440,1438,177],[2382,2390,1746]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk19 : checkLearnList db 3975 learnChunk19 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk20 : List (List Nat) := [[2378,4074,1199,2388,1198,2379,1182,3910,263,4071,2144,1214,86,1354,2377,1180,3901,1282,2319,3198,4065,155,1394,162,2453,1185,227,181,3224,1272,88,1254,4050,1218,171,201,1711,1461,3557,236,290,4072,2383,2399,164,4073,1546,280],[3198,1261,1364,2383,90,1472],[3198,2378,1354,1199,2388,1198,2379,1182,2144,2377,1180,181,4075,1189,2251,4074,3910,263,4071,1214,86,3901,1282,2319,4065,155,1394,162,2453,1185,227,3224,1272,88,1254,4050,1218,1461,290,233,4076,259,1711,3557,4072,2383,2399,164,4073,1546,280],[4071,1199,2388,1198,2379,1182,3910,263,3224,4050,3198,2378,2144,1354,1214,2377,2453,1180,1218,1185,181,170,1475,4075,1189,2251,4077,168,200,4076,1549,250,104,1350,270,262,2001],[4071,1474,1198,2379,2319,3198,3910,4065,1199,2388,1182,263,3224,1272,4050,4078,2169,1181,2599,1455,265,2073,2303,266,219,1238,1452,85,88,159,1180,1254,1354,2386,201,155,1193,1394,288,162,1461],[3842,1199,2388,3224,1198,4050,3198,4034,3847,3843,2379,1182,2319,1168,3977,1419,1170,732,733,581,966,3910,1272,263,4065,4071,4079,2374,2086,2178,1218,2378,159,52,2763,1452,1214,163,66,88,1282,1254,266,3269,244,3668,1322,289],[2096,4037,2169,2095],[2144,2095,1214],[4036,3842,4017,4034,3847,3843,1199,2388,1198,2379,1182,1168,1169,3978,3977,3156,3150,4051,3198,4053,4050,4063,4080,3985,796,794,3982,2927,2103,4081,4082,2169,1181,1218,2599,226,3574,2553,236,2361,1180,1711,2386,2313,171,2034,3613,58,4059,1254,244,1775,154,1435,158,1478,259,1672,2400,249,1479,2382,2398,1255],[3842,3847,3843,1168,1169,3978,3977,3156,1419,4036,4017,4083,420,3973,3974,431,430,4034,1170,3150,965,1035,1033,3943],[1199,2388,1198,4037,4054,2262],[3842,4017,4034,3847,3843,1198,2379,2319,1168,1169,3978,3977,3156,1419,1199,1170,4036,4083,430,431,420,3974,3973,3198,3503,4084,4050,579,2113,966,162,4085,2387,2374,2178,1890,3640,1218,1394,3269,1588,2470,167,3124,2763,255,172,1180,2273,2166,2212,266,1425,1227,193,2190,3865,1763,1267,163,155,1322,1432,225],[1323,1967,2399,2401,1968],[3091,167,2470,4022,2804,2069,1199,2388,1198,2379,2378,2687,1354,2377,3250,2221,1185,169,190,3258,227,1310,3300,1475,1227,2493,192,262,3931,1571,1189,282,1910,214,4087,303,90,1239],[2399,164,1914],[303,90,1239],[4022,3091,2804,2069,1199,2388,1198,2379,1182,189,167,1848,4088,2169,1228,1181,2377,2599,226,249,2313,1325,1227,1317,192,263,3931,3300,4090,2685,1323,161,4089],[4022,3091,2069,1199,2388,1198,2379,1182,2377,3250,2115,2221,2696,181,169,161,1226,1310,263,2493,3300,4023,2383,2399,164,1836,1638,255],[3300,2169,4022,1181,2599,1325,3205,1228,2685,161,2804,2379,1239,290,303,1590,1472,2383,2399,164,1911,215,1747,1748,218],[3842,3847,3843,1199,2388,1198,2379,1182,1168,1169,3978,3977,3156,1419,1170,1166,4017,2069,4086,4008,3975,3855,4007,420,422,423,3091,4022,3224,1749,3955,3954,3956,4091,1944,4092,2313,1354,2378,2169,1228,1181,2599,226,1325,3205,1184,182,212,1226,263,3300,4093,88,85,4048,1344,177,1320,2385,1755,1745,204,90,1317],[4094,3842,3843,1168,1169,3978,3977,3156,3150,691,670,3962],[4095,4094,3842,3847,3843,1168,1169,3978,3977,3156,1419,1170,1166,3150,4014,4004,669,414,3959],[4094,3842,3843,1168,1169,3978,3977,3156,3150,316,406,3958],[4094,3842,3843,1168,1169,3978,3977,3156,1170,1166,3150,4097,4096,3966,414,415,4005],[4094,3842,3847,3843,1168,1169,3978,3977,3156,1419,1170,1166,416,417,418,407,413,4005,958,4014,669],[4094,3842,3847,3843,1168,1169,3978,3977,3156,1419,1170,1166,3150,4099,4098,410,412,4034,4015,958],[179,2470,193,1188,192,183,2072],[2378,56,2086,3176,1319],[4094,326,2901,3842,3843,1199,2388,1198,2379,1182,2319,1168,1169,3978,3977,3156,3150,691,3957,3963,1587,2074,2079,2377,2115,1180,1219,2386,1476,1423,58,1254,244,201,1193,243,4101,1474,1944,187,64,4102,2799,226,1190,1319,183,52,1188],[4094,3842,1168,1169,3978,1170,1166,414,415,3992],[1198,2379,2319,1199,182,179,1184,1223,2114],[2378,2086,4105,1224,167,1216,54,1180,2535],[227,182,170,1224],[4106,1184,2377],[4094,3842,1199,1198,2378,2086,2790,227,3251,4107,4108,116,119,1272,2034,194],[4105,1180,1224,54,52,167,1216],[3842,1198,2379,2319,4094,1199,2388,1182,4109,2799,226,3901,4110,2377,1184,4107,2790,2915,1223,182,191,1272,194,1267,265,263,1224,167,2901,168,1793,280,276,1767,210,2313,2065,244,3269,266,1925,196,301,1546,164,308,1660,162,158,1993,1420,278,1343,2384,1232,178,216,1924],[3842,1199,2388,1198,2379,1182,4094,4109,2799,3901,226,2169,2319,4110,2377,2313,1184,191,182,4107,1793,1224,2790,280,167,2915,1223,1272,194,1267,265,4111,1254,88,1253,2109,2383,68,1737],[4094,3842,1198,2379,2319,1199,4112,116,119,1223,1425,264,118,1272,2790,194,4107,2034],[1199,2388,1198,2379,1182,2319,1225,1224,238,181,1740,1455,183,236,3915],[1180,1193,56,243,3915],[1425,3915,171,3269,266,1282,1505,236],[4113,2862,3842,1199,1198,2379,2319,1223,264,1272,2388,1182,263,1795,4094,2065,2901,2378,2086,2790,227,4107,1184,2377,2453,4114,168,4115,3901,181,1793,276,280,4116,56,1214,86,88,93,1282,1254,233,244,1711,243,236,2001,250,278,1261,1260,1343,2383,2398,2384,2392,1232,178,216,1269,2060,246,301,2067,1546,308],[3842,1199,2388,1198,2379,1182,263,4094,2901,2799,3901,1455,265,2073,2303,266,1238,85,88,1180,1254,2386,244,201,1711,1193,243],[4094,4100,322,326,3842,3847,3843,1199,2388,1198,2379,1182,2319,1168,1169,3978,3977,3156,1419,1170,3150,4103,4104,3957,3960,689,959,4113,2862,1223,264,263,1272,4118,4117,2373,2394,2115,1214,1455,85],[4094,4100,322,326,3842,3843,1168,1169,3978,3977,3156,1170,1166,3150,4119,3965,414,415,3991],[3503,4094,3842,1198,2379,1199,2086,2790,227,3251,4107,1883,1184,252,2377,2114,2035,2113,194,162,2032,2384,2400,1695],[1883,249,1672,1180,1695,54,75,1216,167,234,1224,1248,4101,236],[3503,4094,3842,1199,2388,1198,2379,1182,4121,2378,2915,2799,2113,226,3901,162,1883,249,1672,4122,2377,1184,182,1224,167,171,3788,1711],[4094,4100,326,3842,3847,3843,1168,1169,3978,3977,3156,1419,1199,1198,1170,3150,4120,416,418,413,3503,958,959,691,3939,4123,2373,2115,116,119,2377,2262,1425,192,118,2086,2790,1216,2109,227,3251,2137,1224,1352,183,2330,2072],[4094,3842,1168,1169,3978,1170,1166,4100,322,4124,409,411,412,3991,3992,688],[4094,4125,328,335,3842,3843,1168,1169,3978,3977,3156,3150,3958,3962,3968,791],[4125,4094,3842,1199,2388,1198,2379,1182,2378,2086,2790,4037,227,54,86,1180,181,2166,1224],[4125,4094,3842,1199,2388,1198,2379,1182,4127,2799,226,3901,1180,54,1217,4037,179,52,1224],[4094,4125,328,3842,3843,1168,1169,3978,3977,3156,3150,335,4126,413,3941,1199,2388,3224,1198,2379,4128,2377,2262,1217,3423,1239,3300,3907,1352,265],[2397,3300],[3842,1198,4125,4130,1199,2388,3224,4094,328,335,3843,1168,1169,3978,3977,3156,3150,4126,413,3941,4129,1220,2115,119,2377,2262,1352,1217,265,2073,2303],[4094,3842,3843,1168,1169,3978,3977,3156,3150,4125,335,328,4131,409,4034,4012,3984,686],[4132,4094,3842,3847,3843,1168,1169,3978,3977,3156,1419,1170,1166,4011,4009,1742,406,408,4006,958,959,675],[4132,4094,3842,1168,1169,3978,1170,1166,414,415,3995],[4133,4094,315,4132,3842,1168,1169,3978,1170,1166,3998,3995,676],[1190,1885,266],[4094,1228,2378,2790,252,2086,1212,56,3842,2065,3258,2034,217,2115,1184,3250,1198,2379,1919,1743,2399,249,2033,105,1695,162,259,1250],[63,207,1921],[4094,3842,1198,162,259,1284,1250,2383],[54,1199,2388,1198,2379,1182,263,2319,1232,4138,189,262,1922],[1228,2378,2086,4094,2790,3258,3842,2115,1184,2114,1199,1198,2379,2319,1223,264,1272,194,2034,193,2065,217,2064,304,268,2388,1182,263,3250,227,4105,2901,1212,54,56,1248,1188,243,236,1848,246,4136,244,4137,4139,2058,161,4140,2384,2400,1695],[4094,3842,1198,2379,2319,1199,2115,1228,2378,2086,2790,227,3258,1184,2114,1223,264,1272,194,2034,193,4141,167,171,4136],[3842,1199,182,4094,1198,2379,2319,2384,75,1232,1669,216,212,2062],[3842,1199,4142,2377,1184,182,191,2313,1768,2391,4094,3152,2901,2388,1212,68,2723,1188,1917,192,196,4143,1343,278,2063,2393,212,1920],[3842,1199,4142,2377,1184,182,2313,4094,2065,2901,4144,168,167,170,1917,1848,1227,1689,2790,217,246,249,169,2378,1189,1325,1918,265,192,243,1708],[4094,3842,1199,2388,1198,2379,1182,227,226,1689],[2373,1212,2086,68,118,1188],[4146,4094,2901,3842,1199,2388,1198,2379,1182,2319,4142,4145,2377,2373,2394,116,119,1768,1919,1223,2383,2391,276,264,179,1847,1272,1189,246,194,265,2034,4147,168,167,114,170,1737,1689,243,249,1918],[2378,2086,4146,3842,1198,2379,2319,1225,1212,238,56,1740,1188,266,236,1505],[4146,3842,1198,2379,2319,238,236,1740,1505,266],[1248,1505,86],[4146,3842,1199,2388,2391,280,1598],[1567,1923,250],[2383,2399,2057],[2064,3842,1198,2379,2319,4148,2862,1223,268,1228,2378,2086,1944,64,4152,4094,2790,3258,1184,1199,2388,1182,263,56,4151,2251,2901,264,1272,3250,4149,168,4146,2065,243,1193,181,169,208,4150,1189,171,4136,301,302,4154,4153,162,2059,156,1531,178,1232,2384,2400,1695],[4094,2901,4148,3842,1198,2379,2319,2862,1223,1199,264,1272,1228,2378,2086,2790,3258,1184,3250,4149,168,2388,1182,263,4146,56,4151,4155,1310,169,1919,1193,276,288,1847,1461,252,249,162,1695,1672,2384,105,171,1299,2033,178,172,2061],[4148,2862,3842,1199,1198,2379,2319,1223,264,1272,4146,4094,2065,2901,2388,1182,1228,2378,2086,2790,3258,1184,3250,4149,168,4156,1214,1180,1917,88,181,217,1254,3613,2034,244,290,172,1461,2061,162,178,1694,1232,2384],[4148,2862,3842,1199,1198,2379,2319,1223,264,1272,1944,4146,4094,2065,3152,2901,2388,4157,2377,2313,1184,1768,1214,182,212,2391,85,88,1254,244,1190,266,1505,200,1917,217,3613,301,2062,2063,216,278,1232,1343,2384],[4133,4094,315,4134,4132,3842,3843,1199,2388,1198,2379,1182,2319,1168,1169,3978,3977,3156,1170,1166,3150,3964,3967,4135,419,3997,4148,2862,1223,263,4158,2373,2394,2115,1214,1455,85],[4133,4094,315,4132,3842,1168,1169,3978,1170,1166,677,4135,3997,419],[4133,4132,4094,3842,1168,1169,3978,1170,1166,315,4159,4160,3999,3996,675],[2313,54,2377,1248],[3901,208,1968],[3842,1199,4146,2018,280,2388,1198,2379,1182,276,4094,2901,2804,233,1227,263,264,3152,289,189,2807,3931,179,1425,1880,1189,265,1708,243,4162,1764,176,214,4163,1193,4107,212,1415],[3842,1198,2453,2377,4146,4094,2901,2804,233,1227,2065,1425,3915,171,243,4136,1752,301,254,1879],[4094,2901,168,2862,3842,1199,2388,1198,2379,1182,4146,2804,233,1227,263,2386,2313,4165,56,2799,3901,1455,1193,288],[4094,2901,168,1764,176,3842,1199,2388,1198,2379,1182,4146,2018,276,2804,233,1227,263,3152,289,2115,3063,1180,1184,4163,4165,214],[4146,4132,4094,3152,2901,3842,3847,3843,1199,2388,1198,2379,1182,1168,1169,3978,3977,3156,1419,1170,3150,4133,4161,4010,2804,1742,406,408,233,289,959,3965,3957,3960,1227,2018,263,276,4164,2862,1944,1225,168,4166,1214,1764,176,4167,85,1455,1505,4163,214],[4168,3842,3843,1168,1169,3978,3977,3156,3150,3959,3940,793],[4168,3842,3843,1168,1169,3978,3977,3156,3150,4169,792,796,3961],[4170,4168,4132,3842,3843,1168,1169,3978,3977,3156,1170,1166,3150,3949,3950,790,795,3959],[4168,4094,3842,3843,1168,1169,3978,3977,3156,3150,4171,317,406,3958],[4168,4094,4172,327,3842,3843,1168,1169,3978,3977,3156,3150,3957,3963,793],[4168,4094,4172,327,3842,3843,1168,1169,3978,3977,3156,3150,4173,792,796,3960]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk20 : checkLearnList db 4075 learnChunk20 = true := by decide +kernel

set_option maxRecDepth 4000 in
def learnChunk21 : List (List Nat) := [[4174,4168,4094,4172,327,4132,3842,3847,3843,1168,1169,3978,3977,3156,3150,3957,3980,414],[4132,4094,3842,1168,1169,3978,1170,414,415,791,3945],[1199,2388,1198,2379,1182,2313,54,2377,2094,1217,3423,1239,3907],[4146,4094,3842,1199,2388,1198,2379,1182,2115,1180,3901,181,1689,1224,4107,167,1184,1222,2453],[119,1425,192,118,1447],[3842,1198,4130,1199,2388,3224,4146,4094,4177,4178,2377,4179,1184,182,4107,1224,1689,167,2395,1222],[3842,1199,2388,1198,2379,1182,181,4094,2901,4130,2313,2453,1222,233,2377,2373,2386,4180,3152,2319,1217,2095,2799,234,1455,236,3915,2723,183,1193,1461,2073,270,162,1432,1394,155],[3842,1198,4130,2313,2453,1222,4180,1199,2388,2379,1182,181,4181,263,1455,265,236,2073,3915,183],[4180,3842,1198,4130,1199,2388,3224,4146,4094,2065,2901,2379,1182,2313,2453,1222,233,1512,301,4182,1226,1224,3613,263,3890,171,2799,1711,3901,236,1455],[4132,4094,3842,3847,3843,1199,2388,1198,2379,1182,1168,1169,3978,3977,3156,3150,4168,4172,323,327,4174,4175,4176,3960,794,3981,4180,4183,1214,2095,2799,3901,2553,1180],[4094,3842,413,407,418,417,416,4132,3847,3843,1168,1169,3978,3977,3156,1419,1170,1166,4001,4000,958,4011,584],[1198,4130,1199,2388,3224,2385,2393,1754],[3842,1199,2388,3224,4094,2901,243,255,1589],[4146,4094,2901,3842,1199,2388,1198,2379,2386,2313,54,2377,1217,3423,1228,1239,2378,56,193,3907,2086,2790,2034,265,194,58,1254,244,290,1190,266,4186,1320,251,4187,1188,1708,167],[4185,4132,4094,3842,417,1170,418,1168,1169,3978,1166,407,327,3987,4188,1198,4130,1199,2388,3224,4146,2065,2901,2379,1182,2319,2115,1228,1180,2378,181,2086,2790,1212,3258,168,167,1184,1917,1848,1227,3250,217,252,2034,194,172,2032,1740,2384,266,1344,4186,177,1320],[3842,1198,4185,4130,1199,2388,3224,2379,4189,2377,2262,1352,1217,3423,1239,265,3907],[4185,3842,1199,2388,1198,4130,4190,1220,2115,2262,1217,4094,2065,2379,3423,1239,301,3224,2377,1352,2394,2901,4147,168,119,265,1189,182,1193,288,1615,268,2373,1289,2034,172,4132,417,1170,418,1168,1169,3978,1166,407,327,3987,4146,1190,1588,183,2387,1325,103,1519,2391,280,1308,1847,177,246,1617],[3842,1198,4184,4185,4130,1199,2388,3224,4094,413,407,418,417,416,4132,2065,2901,3847,3843,2379,1168,1169,3978,3977,1419,1170,1166,3150,964,965,3990,327,3987,4190,1944,1220,124,2394,2115,119,4147,114,2377,2262,168,1352,1217,3423,1239,265,301,1189,182,1193,288,4191,237,1848,246,1617,123,177,1611],[3842,1199,4192,4146,4094,4184,418,417,4132,1170,1168,1169,3978,1166,407,4185,796,3986,2018,280,3988,3503,4177,1198,4130,2901,2388,2379,1182,2115,1180,2113,3901,181,162,1689,2799,1224,1394,2387,4107,2378,168,167,1333,1227,103,1519,192,3931,1189,2034,265,194,1708,4186,255,1320],[4192,3842,1198,4184,4185,4130,1199,2388,3224,4094,407,418,417,4132,2379,1168,1169,3978,1170,1166,796,3988,3503,4193,2377,2262,1352,1217,3423,1239,265,3907],[4132,4094,3842,3847,1168,1169,3978,1170,1166,3150,4184,416,417,418,407,4185,4194,3981,3989,327],[3842,1166,1168,1169,1170,1419,3977,3978,3843,3847,4094,4132,4195,409,410,411,412,4034,405,3946,3948,3947,3995,581,2068,965],[4196,1162],[4196,4197,3979]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem learnOk21 : checkLearnList db 4175 learnChunk21 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem refute_min (T : Finset (Finset (Fin 7))) (G : SimpleGraph (Fin 21))
    (L : Fin 21 → Finset (Fin 7))
    (hT3 : ∀ t ∈ T, t.card = 3)
    (hdeg : ∀ a : Fin 7, (Pset.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5)
    (htri : G.CliqueFree 3)
    (hapart : ∀ i j, G.Adj i j → Disjoint (L i) (L j))
    (hhall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)
    (hcover : ∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image (fun a => ({a} : Finset (Fin 7)))) ∪ Pset ∪ T), ∃ i, L i = r)
    (hmin : ∀ g : Fin 12, codeT T ≤ codeT (mapT g T)) : False := by
  have h0 := all_ax_sound T G L hT3 hdeg htri hapart hhall hcover hmin
  have h1 := checkLearnList_sound (evalVar T G L hcover) db learnChunk0 2075 h0 learnOk0
  have h2 := checkLearnList_sound (evalVar T G L hcover) db learnChunk1 2175 h1 learnOk1
  have h3 := checkLearnList_sound (evalVar T G L hcover) db learnChunk2 2275 h2 learnOk2
  have h4 := checkLearnList_sound (evalVar T G L hcover) db learnChunk3 2375 h3 learnOk3
  have h5 := checkLearnList_sound (evalVar T G L hcover) db learnChunk4 2475 h4 learnOk4
  have h6 := checkLearnList_sound (evalVar T G L hcover) db learnChunk5 2575 h5 learnOk5
  have h7 := checkLearnList_sound (evalVar T G L hcover) db learnChunk6 2675 h6 learnOk6
  have h8 := checkLearnList_sound (evalVar T G L hcover) db learnChunk7 2775 h7 learnOk7
  have h9 := checkLearnList_sound (evalVar T G L hcover) db learnChunk8 2875 h8 learnOk8
  have h10 := checkLearnList_sound (evalVar T G L hcover) db learnChunk9 2975 h9 learnOk9
  have h11 := checkLearnList_sound (evalVar T G L hcover) db learnChunk10 3075 h10 learnOk10
  have h12 := checkLearnList_sound (evalVar T G L hcover) db learnChunk11 3175 h11 learnOk11
  have h13 := checkLearnList_sound (evalVar T G L hcover) db learnChunk12 3275 h12 learnOk12
  have h14 := checkLearnList_sound (evalVar T G L hcover) db learnChunk13 3375 h13 learnOk13
  have h15 := checkLearnList_sound (evalVar T G L hcover) db learnChunk14 3475 h14 learnOk14
  have h16 := checkLearnList_sound (evalVar T G L hcover) db learnChunk15 3575 h15 learnOk15
  have h17 := checkLearnList_sound (evalVar T G L hcover) db learnChunk16 3675 h16 learnOk16
  have h18 := checkLearnList_sound (evalVar T G L hcover) db learnChunk17 3775 h17 learnOk17
  have h19 := checkLearnList_sound (evalVar T G L hcover) db learnChunk18 3875 h18 learnOk18
  have h20 := checkLearnList_sound (evalVar T G L hcover) db learnChunk19 3975 h19 learnOk19
  have h21 := checkLearnList_sound (evalVar T G L hcover) db learnChunk20 4075 h20 learnOk20
  have h22 := checkLearnList_sound (evalVar T G L hcover) db learnChunk21 4175 h21 learnOk21
  have hempty := h22 4198 (by decide)
  rw [last_empty] at hempty
  obtain ⟨_, hl, _⟩ := hempty
  cases hl

end R38H4H3H4H2

theorem OMA.solution :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  unfold OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2
  intro T
  dsimp only
  intro hTcard hT3 hdeg hex
  obtain ⟨G, L, htri, hapart, hhall, hcover⟩ := hex
  obtain ⟨g0, _, hg0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 12))
    (fun g => R38H4H3H4H2.codeT (R38H4H3H4H2.mapT g T)) Finset.univ_nonempty
  have htr := R38H4H3H4H2.transport_H2 g0 T hTcard hT3 hdeg G L htri hapart hhall hcover
  rcases htr with ⟨_, hT3', hdeg', htri', hapart', hhall', hcover'⟩
  refine R38H4H3H4H2.refute_min (R38H4H3H4H2.mapT g0 T) G (fun i => (L i).map (R38H4H3H4H2.aut7Perm g0).toEmbedding)
    hT3' hdeg' htri' hapart' hhall' hcover' ?_
  intro g
  obtain ⟨g3, hg3⟩ := R38H4H3H4H2.mapT_comp_mem g g0 T
  rw [hg3]
  exact hg0_min g3 (Finset.mem_univ g3)
