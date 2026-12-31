import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H3_R1
import Mathlib

/-!
# Eighteen distinct pair supports in R(3, 8)

Eliminates the case of 21 vertices on 7 labels where 18 vertices have distinct
2-element supports and total support sum lies in [45, 49].

1. On every ground 4-set S, pair-pair edges induce a matching in U(S), giving
   2 * |U(S)| <= 8 + |M(S)|. Summing over all 35 four-sets yields
   80 + 2*Q <= E2, while triangle-free pair neighborhoods give E2 + D <= 90,
   hence 2*Q + D <= 10.
2. Label-star saturation (|Star(v)| <= 7) eliminates every non-pair size
   profile except (4, 4, 5).
3. For (4, 4, 5), all 7 stars are saturated, E2 = 84 forces equality on every
   4-set, and summing over the 20 four-sets through each of the two labels
   outside the quintet forces both quartets to contain those two labels and
   forces exact degrees on all incident pairs.
4. Relabeling reduces (4, 4, 5) to 5 canonical orbits of missing pairs, each
   refuted by a kernel-checked linear-cardinality PTree certificate.
-/
open Finset SimpleGraph

namespace Ramsey38H2

section Verifier

structure T1 (α : Type) where
  a : α
  b : α
  c : α
  d : α
structure T2 (α : Type) where
  a : T1 α
  b : T1 α
  c : T1 α
  d : T1 α
structure T3 (α : Type) where
  a : T2 α
  b : T2 α
  c : T2 α
  d : T2 α
structure T4 (α : Type) where
  a : T3 α
  b : T3 α
  c : T3 α
  d : T3 α

def const1 {α : Type} (v : α) : T1 α := ⟨v, v, v, v⟩
def const2 {α : Type} (v : α) : T2 α := ⟨const1 v, const1 v, const1 v, const1 v⟩
def const3 {α : Type} (v : α) : T3 α := ⟨const2 v, const2 v, const2 v, const2 v⟩
def const4 {α : Type} (v : α) : T4 α := ⟨const3 v, const3 v, const3 v, const3 v⟩

def get1 {α : Type} (t : T1 α) (i : Nat) : α :=
  match i % 4 with
  | 0 => t.a | 1 => t.b | 2 => t.c | _ => t.d
def get2 {α : Type} (t : T2 α) (i : Nat) : α :=
  match (i / 4) % 4 with
  | 0 => get1 t.a i | 1 => get1 t.b i | 2 => get1 t.c i | _ => get1 t.d i
def get3 {α : Type} (t : T3 α) (i : Nat) : α :=
  match (i / 16) % 4 with
  | 0 => get2 t.a i | 1 => get2 t.b i | 2 => get2 t.c i | _ => get2 t.d i
def get4 {α : Type} (t : T4 α) (i : Nat) : α :=
  match (i / 64) % 4 with
  | 0 => get3 t.a i | 1 => get3 t.b i | 2 => get3 t.c i | _ => get3 t.d i

def set1 {α : Type} (t : T1 α) (i : Nat) (v : α) : T1 α :=
  match i % 4 with
  | 0 => ⟨v, t.b, t.c, t.d⟩
  | 1 => ⟨t.a, v, t.c, t.d⟩
  | 2 => ⟨t.a, t.b, v, t.d⟩
  | _ => ⟨t.a, t.b, t.c, v⟩
def set2 {α : Type} (t : T2 α) (i : Nat) (v : α) : T2 α :=
  match (i / 4) % 4 with
  | 0 => ⟨set1 t.a i v, t.b, t.c, t.d⟩
  | 1 => ⟨t.a, set1 t.b i v, t.c, t.d⟩
  | 2 => ⟨t.a, t.b, set1 t.c i v, t.d⟩
  | _ => ⟨t.a, t.b, t.c, set1 t.d i v⟩
def set3 {α : Type} (t : T3 α) (i : Nat) (v : α) : T3 α :=
  match (i / 16) % 4 with
  | 0 => ⟨set2 t.a i v, t.b, t.c, t.d⟩
  | 1 => ⟨t.a, set2 t.b i v, t.c, t.d⟩
  | 2 => ⟨t.a, t.b, set2 t.c i v, t.d⟩
  | _ => ⟨t.a, t.b, t.c, set2 t.d i v⟩
def set4 {α : Type} (t : T4 α) (i : Nat) (v : α) : T4 α :=
  match (i / 64) % 4 with
  | 0 => ⟨set3 t.a i v, t.b, t.c, t.d⟩
  | 1 => ⟨t.a, set3 t.b i v, t.c, t.d⟩
  | 2 => ⟨t.a, t.b, set3 t.c i v, t.d⟩
  | _ => ⟨t.a, t.b, t.c, set3 t.d i v⟩

lemma get1_const1 {α : Type} (v : α) (i : Nat) : get1 (const1 v) i = v := by
  unfold get1 const1
  have h : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h]

lemma get2_const2 {α : Type} (v : α) (i : Nat) : get2 (const2 v) i = v := by
  unfold get2 const2
  have h : (i / 4) % 4 = 0 ∨ (i / 4) % 4 = 1 ∨ (i / 4) % 4 = 2 ∨ (i / 4) % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h, get1_const1]

lemma get3_const3 {α : Type} (v : α) (i : Nat) : get3 (const3 v) i = v := by
  unfold get3 const3
  have h : (i / 16) % 4 = 0 ∨ (i / 16) % 4 = 1 ∨ (i / 16) % 4 = 2 ∨ (i / 16) % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h, get2_const2]

lemma get4_const4 {α : Type} (v : α) (i : Nat) : get4 (const4 v) i = v := by
  unfold get4 const4
  have h : (i / 64) % 4 = 0 ∨ (i / 64) % 4 = 1 ∨ (i / 64) % 4 = 2 ∨ (i / 64) % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h, get3_const3]

lemma get1_set1 {α : Type} (t : T1 α) (i j : Nat) (v : α) :
    get1 (set1 t i v) j = if j % 4 = i % 4 then v else get1 t j := by
  unfold get1 set1
  have hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  have hj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;> simp [hi, hj]

lemma get2_set2 {α : Type} (t : T2 α) (i j : Nat) (v : α) :
    get2 (set2 t i v) j = if j % 16 = i % 16 then v else get2 t j := by
  unfold get2 set2
  have hi : (i / 4) % 4 = 0 ∨ (i / 4) % 4 = 1 ∨ (i / 4) % 4 = 2 ∨ (i / 4) % 4 = 3 := by omega
  have hj : (j / 4) % 4 = 0 ∨ (j / 4) % 4 = 1 ∨ (j / 4) % 4 = 2 ∨ (j / 4) % 4 = 3 := by omega
  have hmod : j % 16 = i % 16 ↔ (j / 4) % 4 = (i / 4) % 4 ∧ j % 4 = i % 4 := by omega
  rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
    simp [hi, hj, get1_set1, hmod]

lemma get3_set3 {α : Type} (t : T3 α) (i j : Nat) (v : α) :
    get3 (set3 t i v) j = if j % 64 = i % 64 then v else get3 t j := by
  unfold get3 set3
  have hi : (i / 16) % 4 = 0 ∨ (i / 16) % 4 = 1 ∨ (i / 16) % 4 = 2 ∨ (i / 16) % 4 = 3 := by omega
  have hj : (j / 16) % 4 = 0 ∨ (j / 16) % 4 = 1 ∨ (j / 16) % 4 = 2 ∨ (j / 16) % 4 = 3 := by omega
  have hmod : j % 64 = i % 64 ↔ (j / 16) % 4 = (i / 16) % 4 ∧ j % 16 = i % 16 := by omega
  rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
    simp [hi, hj, get2_set2, hmod]

lemma get4_set4 {α : Type} (t : T4 α) (i j : Nat) (v : α) :
    get4 (set4 t i v) j = if j % 256 = i % 256 then v else get4 t j := by
  unfold get4 set4
  have hi : (i / 64) % 4 = 0 ∨ (i / 64) % 4 = 1 ∨ (i / 64) % 4 = 2 ∨ (i / 64) % 4 = 3 := by omega
  have hj : (j / 64) % 4 = 0 ∨ (j / 64) % 4 = 1 ∨ (j / 64) % 4 = 2 ∨ (j / 64) % 4 = 3 := by omega
  have hmod : j % 256 = i % 256 ↔ (j / 64) % 4 = (i / 64) % 4 ∧ j % 64 = i % 64 := by omega
  rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
    simp [hi, hj, get3_set3, hmod]

abbrev Constraint := List (Nat × Bool) × Nat

def ofListAux {α : Type} (idx : Nat) (acc : T4 α) : List α → T4 α
  | [] => acc
  | c :: rest => ofListAux (idx + 1) (set4 acc idx c) rest

def ofList (cs : List Constraint) : T4 Constraint :=
  ofListAux 0 (const4 ([], 0)) cs

def countSat (x : Nat → Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (e, b) :: rest => (if x (e % 256) == b then 1 else 0) + countSat x rest

def satConstraint (x : Nat → Bool) (c : Constraint) : Prop :=
  countSat x c.1 ≤ c.2

lemma ofListAux_sat (x : Nat → Bool) (idx : Nat) (acc : T4 Constraint) (cs : List Constraint)
    (hacc : ∀ i, satConstraint x (get4 acc i))
    (hcs : ∀ c ∈ cs, satConstraint x c) :
    ∀ i, satConstraint x (get4 (ofListAux idx acc cs) i) := by
  induction cs generalizing idx acc with
  | nil => exact hacc
  | cons c rest ih =>
    apply ih
    · intro i
      rw [get4_set4]
      split_ifs
      · exact hcs c List.mem_cons_self
      · exact hacc i
    · intro c' hc'
      exact hcs c' (List.mem_cons_of_mem c hc')

lemma ofList_sat (x : Nat → Bool) (cs : List Constraint)
    (hcs : ∀ c ∈ cs, satConstraint x c) :
    ∀ i, satConstraint x (get4 (ofList cs) i) := by
  apply ofListAux_sat x 0 (const4 ([], 0)) cs _ hcs
  intro i
  rw [get4_const4]
  simp [satConstraint, countSat]

def countForced (st : T4 (Option Bool)) : List (Nat × Bool) → Nat
  | [] => 0
  | (e, b) :: rest =>
    (match get4 st e with
     | some v => if v == b then 1 else 0
     | none => 0) + countForced st rest

def isClash (c : Constraint) (st : T4 (Option Bool)) : Bool :=
  c.2 < countForced st c.1

def Consistent (x : Nat → Bool) (st : T4 (Option Bool)) : Prop :=
  ∀ e : Nat, ∀ v : Bool, get4 st e = some v → x (e % 256) = v

lemma consistent_const4 (x : Nat → Bool) : Consistent x (const4 none) := by
  intro e v h
  rw [get4_const4] at h
  cases h

lemma consistent_set4 {x : Nat → Bool} {st : T4 (Option Bool)} {e : Nat} {b : Bool}
    (h : Consistent x st) (hb : x (e % 256) = b) :
    Consistent x (set4 st e (some b)) := by
  intro j v hj
  rw [get4_set4] at hj
  split_ifs at hj with heq
  · injection hj with hj'
    rw [heq, hb, hj']
  · exact h j v hj

lemma countForced_le_countSat {x : Nat → Bool} {st : T4 (Option Bool)}
    (h : Consistent x st) (lits : List (Nat × Bool)) :
    countForced st lits ≤ countSat x lits := by
  induction lits with
  | nil => simp [countForced, countSat]
  | cons p rest ih =>
    rcases p with ⟨e, b⟩
    simp only [countForced, countSat]
    cases hget : get4 st e with
    | none => simp only [zero_add]; omega
    | some v =>
      have hv : x (e % 256) = v := h e v hget
      simp only [hv]
      omega

lemma isClash_false {x : Nat → Bool} {st : T4 (Option Bool)} {c : Constraint}
    (h : Consistent x st) (hsat : satConstraint x c) (hcl : isClash c st = true) : False := by
  have hlt : c.2 < countForced st c.1 := by simpa [isClash] using hcl
  have hle : countForced st c.1 ≤ countSat x c.1 := countForced_le_countSat h c.1
  have hsat' : countSat x c.1 ≤ c.2 := hsat
  omega

inductive PTree where
  | c : Nat → PTree
  | u : List Nat → PTree → PTree
  | b : Nat → PTree → PTree → PTree

def applyUnits (cs : T4 Constraint) (st : T4 (Option Bool)) : List Nat → Option (T4 (Option Bool))
  | [] => some st
  | v :: rest =>
    let ci := v / 256
    let eb := v % 256
    let e := eb / 2
    let b := (eb % 2 == 1)
    if isClash (get4 cs ci) (set4 st e (some (!b))) then
      applyUnits cs (set4 st e (some b)) rest
    else none

def checkPTree (cs : T4 Constraint) (st : T4 (Option Bool)) : PTree → Bool
  | .c ci => isClash (get4 cs ci) st
  | .u steps next =>
    match applyUnits cs st steps with
    | some st' => checkPTree cs st' next
    | none => false
  | .b e t1 t0 =>
    checkPTree cs (set4 st e (some true)) t1 && checkPTree cs (set4 st e (some false)) t0

lemma applyUnits_sound {x : Nat → Bool} {cs : T4 Constraint}
    (hcs : ∀ i, satConstraint x (get4 cs i)) :
    ∀ {steps : List Nat} {st st' : T4 (Option Bool)},
      Consistent x st → applyUnits cs st steps = some st' → Consistent x st'
  | [], st, st', hst, hres => by
    simp only [applyUnits, Option.some.injEq] at hres
    exact hres ▸ hst
  | v :: rest, st, st', hst, hres => by
    simp only [applyUnits] at hres
    split_ifs at hres with hcl
    · set ci := v / 256
      set eb := v % 256
      set e := eb / 2
      set b := (eb % 2 == 1)
      have hxb : x (e % 256) = b := by
        by_contra hne
        have hnot : x (e % 256) = !b := by
          cases hx : x (e % 256) <;> cases hb : b <;> simp_all
        exact isClash_false (consistent_set4 hst hnot) (hcs ci) hcl
      exact applyUnits_sound hcs (consistent_set4 hst hxb) hres

lemma checkPTree_sound {x : Nat → Bool} {cs : T4 Constraint}
    (hcs : ∀ i, satConstraint x (get4 cs i)) :
    ∀ {t : PTree} {st : T4 (Option Bool)},
      Consistent x st → checkPTree cs st t = true → False
  | .c ci, st, hst, hchk =>
    isClash_false hst (hcs ci) hchk
  | .u steps next, st, hst, hchk => by
    simp only [checkPTree] at hchk
    cases hu : applyUnits cs st steps with
    | none => simp [hu] at hchk
    | some st' =>
      simp only [hu] at hchk
      exact checkPTree_sound hcs (applyUnits_sound hcs hst hu) hchk
  | .b e t1 t0, st, hst, hchk => by
    simp only [checkPTree, Bool.and_eq_true] at hchk
    cases hx : x (e % 256) with
    | true => exact checkPTree_sound hcs (consistent_set4 hst hx) hchk.1
    | false => exact checkPTree_sound hcs (consistent_set4 hst hx) hchk.2

end Verifier


section Comb

variable {G : SimpleGraph (Fin 21)} (P : Fin 21 → Finset (Fin 7))

def V2 : Finset (Fin 21) := univ.filter (fun i => (P i).card = 2)
def Vplus : Finset (Fin 21) := univ.filter (fun i => (P i).card ≠ 2)
def Star (v : Fin 7) : Finset (Fin 21) := univ.filter (fun i => v ∈ P i)
def dV2 (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] (P : Fin 21 → Finset (Fin 7)) (i : Fin 21) : ℕ :=
  ((V2 P).filter (fun j => G.Adj i j)).card
def dVp (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] (P : Fin 21 → Finset (Fin 7)) (i : Fin 21) : ℕ :=
  ((Vplus P).filter (fun j => G.Adj i j)).card
def U4 (S : Finset (Fin 7)) : Finset (Fin 21) := univ.filter (fun i => P i ⊆ S)
def M4 (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] (P : Fin 21 → Finset (Fin 7)) (S : Finset (Fin 7)) :
    Finset (Fin 21) :=
  (U4 P S).filter (fun i => ∃ j ∈ U4 P S, G.Adj i j)
def fourSets : Finset (Finset (Fin 7)) := (univ : Finset (Fin 7)).powersetCard 4

lemma card_Vplus (hV2 : (V2 P).card = 18) : (Vplus P).card = 3 := by
  have hd : Disjoint (V2 P) (Vplus P) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [V2, Vplus, mem_filter, mem_univ, true_and] at hi1 hi2
    exact hi2 hi1
  have hu : V2 P ∪ Vplus P = univ := by
    ext i; simp only [V2, Vplus, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact em _
  have hc := card_union_of_disjoint hd
  rw [hu, card_univ, Fintype.card_fin, hV2] at hc
  omega

lemma star_isClique (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j)) (v : Fin 7) :
    Gᶜ.IsClique (Star P v) := by
  intro i hi j hj ne
  refine ⟨ne, fun hadj => ?_⟩
  have h1 : v ∈ P i := (mem_filter.mp hi).2
  have h2 : v ∈ P j := (mem_filter.mp hj).2
  exact Finset.disjoint_left.mp (hDisj i j hadj) h1 h2

lemma star_card_le_seven (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) (v : Fin 7) :
    (Star P v).card ≤ 7 := by
  have h1 := hHall (Star P v) (star_isClique P hDisj v)
  have h2 : ((Star P v).biUnion P).card ≤ (univ : Finset (Fin 7)).card :=
    card_le_card (subset_univ _)
  rw [card_univ, Fintype.card_fin] at h2
  omega

lemma sum_star_eq_sum_card : ∑ v : Fin 7, (Star P v).card = ∑ i : Fin 21, (P i).card := by
  simp only [Star, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1
  ext v
  simp

lemma saturated_star_has_nbr (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (v : Fin 7) (hsat : (Star P v).card = 7) (x : Fin 21) (hx : v ∉ P x) :
    ∃ w ∈ Star P v, G.Adj x w := by
  by_contra hno
  push Not at hno
  have hxnot : x ∉ Star P v := by simp [Star, hx]
  let Sx : Finset (Fin 21) := insert x (Star P v)
  have hcl : Gᶜ.IsClique (Sx : Set (Fin 21)) := by
    intro i hi j hj ne
    have hi' : i ∈ Sx := hi
    have hj' : j ∈ Sx := hj
    rcases mem_insert.mp hi' with rfl | hi1 <;> rcases mem_insert.mp hj' with rfl | hj1
    · exact absurd rfl ne
    · exact ⟨ne, hno j hj1⟩
    · exact ⟨ne, fun h => hno i hi1 h.symm⟩
    · exact star_isClique P hDisj v hi1 hj1 ne
  have h1 := hHall Sx hcl
  have h2 : (Sx.biUnion P).card ≤ 7 := by
    simpa [card_univ, Fintype.card_fin] using
      card_le_card (subset_univ (Sx.biUnion P))
  dsimp only [Sx] at h1 h2
  rw [card_insert_of_notMem hxnot, hsat] at h1
  omega

lemma two_outside_six_star (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (v : Fin 7) (hsix : (Star P v).card = 6) (x y : Fin 21) (hxy : x ≠ y)
    (hx : v ∉ P x) (hy : v ∉ P y) (hnadj : ¬ G.Adj x y) :
    (∃ w ∈ Star P v, G.Adj x w) ∨ (∃ w ∈ Star P v, G.Adj y w) := by
  by_contra hno
  push Not at hno
  rcases hno with ⟨hnox, hnoy⟩
  have hxnot : x ∉ Star P v := by simp [Star, hx]
  have hynot : y ∉ Star P v := by simp [Star, hy]
  have hxnot2 : x ∉ insert y (Star P v) := by simp [hxy, hxnot]
  let Sxy : Finset (Fin 21) := insert x (insert y (Star P v))
  have hcl : Gᶜ.IsClique (Sxy : Set (Fin 21)) := by
    intro i hi j hj ne
    have hi' : i ∈ Sxy := hi
    have hj' : j ∈ Sxy := hj
    rcases mem_insert.mp hi' with rfl | hi1
    · rcases mem_insert.mp hj' with rfl | hj1
      · exact absurd rfl ne
      · rcases mem_insert.mp hj1 with rfl | hj2
        · exact ⟨ne, hnadj⟩
        · exact ⟨ne, hnox j hj2⟩
    · rcases mem_insert.mp hi1 with rfl | hi2
      · rcases mem_insert.mp hj' with rfl | hj1
        · exact ⟨ne, fun h => hnadj h.symm⟩
        · rcases mem_insert.mp hj1 with rfl | hj2
          · exact absurd rfl ne
          · exact ⟨ne, hnoy j hj2⟩
      · rcases mem_insert.mp hj' with rfl | hj1
        · exact ⟨ne, fun h => hnox i hi2 h.symm⟩
        · rcases mem_insert.mp hj1 with rfl | hj2
          · exact ⟨ne, fun h => hnoy i hi2 h.symm⟩
          · exact star_isClique P hDisj v hi2 hj2 ne
  have h1 := hHall Sxy hcl
  have h2 : (Sxy.biUnion P).card ≤ 7 := by
    simpa [card_univ, Fintype.card_fin] using
      card_le_card (subset_univ (Sxy.biUnion P))
  dsimp only [Sxy] at h1 h2
  rw [card_insert_of_notMem hxnot2, card_insert_of_notMem hynot, hsix] at h1
  omega

lemma isolated_miss_le_six (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (x : Fin 21) (hiso : ∀ w, ¬ G.Adj x w) (v : Fin 7) (hx : v ∉ P x) :
    (Star P v).card ≤ 6 := by
  have hle := star_card_le_seven P hDisj hHall v
  by_contra hgt
  have hsat : (Star P v).card = 7 := by omega
  obtain ⟨w, _, hadj⟩ := saturated_star_has_nbr P hDisj hHall v hsat x hx
  exact hiso w hadj

lemma deg_pair_le_five [DecidableRel G.Adj] (hTri : G.CliqueFree 3)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (i : Fin 21) (hi : i ∈ V2 P) :
    dV2 G P i + dVp G P i ≤ 5 := by
  have hpi : (P i).card = 2 := (mem_filter.mp hi).2
  let N := univ.filter (fun j => G.Adj i j)
  have hsplit : dV2 G P i + dVp G P i = N.card := by
    have hd : Disjoint ((V2 P).filter (fun j => G.Adj i j)) ((Vplus P).filter (fun j => G.Adj i j)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [V2, Vplus, mem_filter, mem_univ, true_and] at hj1 hj2
      exact hj2.1 hj1.1
    have hu : (V2 P).filter (fun j => G.Adj i j) ∪ (Vplus P).filter (fun j => G.Adj i j) = N := by
      ext j; simp only [V2, Vplus, N, mem_union, mem_filter, mem_univ, true_and]
      by_cases h : (P j).card = 2 <;> simp [h]
    rw [dV2, dVp, ← card_union_of_disjoint hd, hu]
  rw [hsplit]
  have hcl : Gᶜ.IsClique N := by
    intro a ha b hb ne
    refine ⟨ne, fun hab => ?_⟩
    have ha' : G.Adj i a := (mem_filter.mp ha).2
    have hb' : G.Adj i b := (mem_filter.mp hb).2
    exact hTri {i, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha', hb', hab⟩)
  have hsub : N.biUnion P ⊆ univ \ P i := by
    intro c hc
    obtain ⟨j, hj, hcj⟩ := mem_biUnion.mp hc
    have hadj : G.Adj i j := (mem_filter.mp hj).2
    exact mem_sdiff.mpr ⟨mem_univ c, fun hci => Finset.disjoint_left.mp (hDisj i j hadj) hci hcj⟩
  have h1 := (hHall N hcl).trans (card_le_card hsub)
  have h2 : (univ \ P i).card + (P i).card = 7 := by
    have hu := sdiff_union_of_subset (subset_univ (P i))
    have hc := card_union_of_disjoint (sdiff_disjoint (s := P i) (t := univ))
    rw [hu, card_univ, Fintype.card_fin] at hc
    exact hc.symm
  omega

lemma sum_deg_pair_le_90 [DecidableRel G.Adj] (hTri : G.CliqueFree 3)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (hV2 : (V2 P).card = 18) :
    (∑ i ∈ V2 P, dV2 G P i) + (∑ i ∈ V2 P, dVp G P i) ≤ 90 := by
  calc
    (∑ i ∈ V2 P, dV2 G P i) + (∑ i ∈ V2 P, dVp G P i)
      = ∑ i ∈ V2 P, (dV2 G P i + dVp G P i) := (sum_add_distrib).symm
    _ ≤ ∑ _i ∈ V2 P, 5 := sum_le_sum fun i hi => deg_pair_le_five P hTri hDisj hHall i hi
    _ = 90 := by rw [sum_const, hV2]; rfl

lemma adj_in_fourSet (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    {S : Finset (Fin 7)} (hS : S.card = 4)
    {i j : Fin 21} (hi : P i ⊆ S) (hj : P j ⊆ S) (hadj : G.Adj i j) :
    (P i).card = 2 ∧ (P j).card = 2 ∧ P i ∪ P j = S ∧ P j = S \ P i := by
  have hd := hDisj i j hadj
  have hu : P i ∪ P j ⊆ S := union_subset hi hj
  have hle := card_le_card hu
  rw [card_union_of_disjoint hd, hS] at hle
  have hci := hCard i
  have hcj := hCard j
  have hi2 : (P i).card = 2 := by omega
  have hj2 : (P j).card = 2 := by omega
  have heq : P i ∪ P j = S := eq_of_subset_of_card_le hu (by rw [card_union_of_disjoint hd, hi2, hj2, hS])
  have hsdiff : P j = S \ P i := by
    rw [← heq]
    ext a
    simp only [mem_sdiff, mem_union]
    constructor
    · intro ha; exact ⟨Or.inr ha, fun hi' => Finset.disjoint_left.mp hd hi' ha⟩
    · rintro ⟨ha | ha, hna⟩
      · exact absurd ha hna
      · exact ha
  exact ⟨hi2, hj2, heq, hsdiff⟩

lemma unique_partner_in_fourSet (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hInj : Set.InjOn P {i | (P i).card = 2})
    {S : Finset (Fin 7)} (hS : S.card = 4)
    {i j₁ j₂ : Fin 21} (hi : P i ⊆ S) (hj₁ : P j₁ ⊆ S) (hj₂ : P j₂ ⊆ S)
    (ha₁ : G.Adj i j₁) (ha₂ : G.Adj i j₂) : j₁ = j₂ := by
  have h1 := adj_in_fourSet P hCard hDisj hS hi hj₁ ha₁
  have h2 := adj_in_fourSet P hCard hDisj hS hi hj₂ ha₂
  exact hInj h1.2.1 h2.2.1 (h1.2.2.2.trans h2.2.2.2.symm)

lemma two_U4_le_eight_add_M4 [DecidableRel G.Adj] (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (hInj : Set.InjOn P {i | (P i).card = 2})
    {S : Finset (Fin 7)} (hS : S.card = 4) :
    2 * (U4 P S).card ≤ 8 + (M4 G P S).card := by
  let Mlo := (M4 G P S).filter (fun i => ∃ j ∈ U4 P S, G.Adj i j ∧ i < j)
  let Mhi := (M4 G P S).filter (fun i => ∃ j ∈ U4 P S, G.Adj i j ∧ j < i)
  let ES := ((U4 P S) ×ˢ (U4 P S)).filter (fun p => G.Adj p.1 p.2 ∧ p.1 < p.2)
  have hdisjM : Disjoint Mlo Mhi := by
    rw [Finset.disjoint_left]; intro i h1 h2
    obtain ⟨hiM, j₁, hj₁, ha₁, hlt₁⟩ := mem_filter.mp h1
    obtain ⟨_, j₂, hj₂, ha₂, hlt₂⟩ := mem_filter.mp h2
    have hiU : P i ⊆ S := (mem_filter.mp (mem_filter.mp hiM).1).2
    have heq := unique_partner_in_fourSet P hCard hDisj hInj hS hiU
      (mem_filter.mp hj₁).2 (mem_filter.mp hj₂).2 ha₁ ha₂
    subst heq
    exact lt_asymm hlt₁ hlt₂
  have hunionM : Mlo ∪ Mhi = M4 G P S := by
    ext i
    simp only [Mlo, Mhi, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hi
      obtain ⟨_, j, hj, hadj⟩ := mem_filter.mp hi
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      · exact Or.inl ⟨hi, j, hj, hadj, hlt⟩
      · exact Or.inr ⟨hi, j, hj, hadj, hgt⟩
  have hcard_lo : ES.card = Mlo.card := by
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      obtain ⟨hpU, hadj, hlt⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpU
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp1, p.2, hp2, hadj⟩, p.2, hp2, hadj, hlt⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hpU1, ha1, _⟩ := mem_filter.mp hp₁
      obtain ⟨hpU2, ha2, _⟩ := mem_filter.mp hp₂
      obtain ⟨p11, p12⟩ := mem_product.mp hpU1
      obtain ⟨p21, p22⟩ := mem_product.mp hpU2
      have hfst : p₁.1 = p₂.1 := heq
      have hsnd : p₁.2 = p₂.2 :=
        unique_partner_in_fourSet P hCard hDisj hInj hS (mem_filter.mp p11).2
          (mem_filter.mp p12).2 (mem_filter.mp p22).2 ha1 (hfst ▸ ha2)
      exact Prod.ext hfst hsnd
    · intro i hi
      obtain ⟨hiM, j, hj, hadj, hlt⟩ := mem_filter.mp hi
      exact ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hiM).1, hj⟩, hadj, hlt⟩, rfl⟩
  have hcard_hi : ES.card = Mhi.card := by
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      obtain ⟨hpU, hadj, hlt⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpU
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp2, p.1, hp1, hadj.symm⟩, p.1, hp1, hadj.symm, hlt⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hpU1, ha1, _⟩ := mem_filter.mp hp₁
      obtain ⟨hpU2, ha2, _⟩ := mem_filter.mp hp₂
      obtain ⟨p11, p12⟩ := mem_product.mp hpU1
      obtain ⟨p21, p22⟩ := mem_product.mp hpU2
      have hsnd : p₁.2 = p₂.2 := heq
      have hfst : p₁.1 = p₂.1 :=
        unique_partner_in_fourSet P hCard hDisj hInj hS (mem_filter.mp p12).2
          (mem_filter.mp p11).2 (mem_filter.mp p21).2 ha1.symm (hsnd ▸ ha2.symm)
      exact Prod.ext hfst hsnd
    · intro i hi
      obtain ⟨hiM, j, hj, hadj, hlt⟩ := mem_filter.mp hi
      exact ⟨(j, i), mem_filter.mpr ⟨mem_product.mpr ⟨hj, (mem_filter.mp hiM).1⟩, hadj.symm, hlt⟩, rfl⟩
  have hM2 : (M4 G P S).card = 2 * Mhi.card := by
    rw [← hunionM, card_union_of_disjoint hdisjM, ← hcard_lo, hcard_hi]; omega
  let I := U4 P S \ Mhi
  have hcl : Gᶜ.IsClique I := by
    intro a ha b hb ne
    refine ⟨ne, fun hab => ?_⟩
    have haU : a ∈ U4 P S := (mem_sdiff.mp ha).1
    have hbU : b ∈ U4 P S := (mem_sdiff.mp hb).1
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · exact (mem_sdiff.mp hb).2
        (mem_filter.mpr ⟨mem_filter.mpr ⟨hbU, a, haU, hab.symm⟩, a, haU, hab.symm, hlt⟩)
    · exact (mem_sdiff.mp ha).2
        (mem_filter.mpr ⟨mem_filter.mpr ⟨haU, b, hbU, hab⟩, b, hbU, hab, hgt⟩)
  have hIsub : I.biUnion P ⊆ S := by
    intro c hc
    obtain ⟨i, hi, hci⟩ := mem_biUnion.mp hc
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2 hci
  have hI4 : I.card ≤ 4 := (hHall I hcl).trans ((card_le_card hIsub).trans hS.le)
  have hMhi_sub : Mhi ⊆ U4 P S := (filter_subset _ _).trans (filter_subset _ _)
  have hUeq : I.card + Mhi.card = (U4 P S).card := by
    have hu := sdiff_union_of_subset hMhi_sub
    have hc := card_union_of_disjoint (sdiff_disjoint (s := Mhi) (t := U4 P S))
    rw [hu] at hc
    exact hc.symm
  omega

lemma M4_card_eq_sum [DecidableRel G.Adj] (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hInj : Set.InjOn P {i | (P i).card = 2})
    {S : Finset (Fin 7)} (hS : S.card = 4) :
    (M4 G P S).card = ∑ i ∈ V2 P, ((V2 P).filter (fun j => G.Adj i j ∧ P i ∪ P j = S)).card := by
  have hsub : M4 G P S ⊆ V2 P := by
    intro i hi
    obtain ⟨hiU, j, hjU, hadj⟩ := mem_filter.mp hi
    have h := adj_in_fourSet P hCard hDisj hS (mem_filter.mp hiU).2 (mem_filter.mp hjU).2 hadj
    exact mem_filter.mpr ⟨mem_univ i, h.1⟩
  have hcardM : (M4 G P S).card = ∑ i ∈ V2 P, if i ∈ M4 G P S then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1; ext i; rw [mem_filter]
    exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
  rw [hcardM]
  apply sum_congr rfl
  intro i _hi
  by_cases hiM : i ∈ M4 G P S
  · rw [if_pos hiM]
    obtain ⟨hiU, j₀, hj₀U, hadj₀⟩ := mem_filter.mp hiM
    have h0 := adj_in_fourSet P hCard hDisj hS (mem_filter.mp hiU).2 (mem_filter.mp hj₀U).2 hadj₀
    have hfilt : (V2 P).filter (fun j => G.Adj i j ∧ P i ∪ P j = S) = {j₀} := by
      ext j
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, hadj, hun⟩
        have hjU : P j ⊆ S := subset_union_right.trans hun.le
        exact unique_partner_in_fourSet P hCard hDisj hInj hS (mem_filter.mp hiU).2 hjU
          (mem_filter.mp hj₀U).2 hadj hadj₀
      · rintro rfl
        exact ⟨mem_filter.mpr ⟨mem_univ _, h0.2.1⟩, hadj₀, h0.2.2.1⟩
    rw [hfilt, card_singleton]
  · rw [if_neg hiM]
    have hfilt : (V2 P).filter (fun j => G.Adj i j ∧ P i ∪ P j = S) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨_, hadj, hun⟩ := mem_filter.mp hj
      have hiU : i ∈ U4 P S := mem_filter.mpr ⟨mem_univ i, subset_union_left.trans hun.le⟩
      have hjU : j ∈ U4 P S := mem_filter.mpr ⟨mem_univ j, subset_union_right.trans hun.le⟩
      exact hiM (mem_filter.mpr ⟨hiU, j, hjU, hadj⟩)
    rw [hfilt, card_empty]

lemma sum_M4_eq_E2 [DecidableRel G.Adj] (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hInj : Set.InjOn P {i | (P i).card = 2}) :
    ∑ S ∈ fourSets, (M4 G P S).card = ∑ i ∈ V2 P, dV2 G P i := by
  calc
    ∑ S ∈ fourSets, (M4 G P S).card
      = ∑ S ∈ fourSets, ∑ i ∈ V2 P, ((V2 P).filter (fun j => G.Adj i j ∧ P i ∪ P j = S)).card := by
        apply sum_congr rfl; intro S hS
        exact M4_card_eq_sum P hCard hDisj hInj (mem_powersetCard.mp hS).2
    _ = ∑ i ∈ V2 P, ∑ S ∈ fourSets, ((V2 P).filter (fun j => G.Adj i j ∧ P i ∪ P j = S)).card :=
        sum_comm
    _ = ∑ i ∈ V2 P, dV2 G P i := by
        apply sum_congr rfl; intro i hi
        simp only [dV2, card_filter]
        rw [sum_comm]
        apply sum_congr rfl; intro j hj
        by_cases hadj : G.Adj i j
        · have hmem : P i ∪ P j ∈ fourSets := by
            rw [fourSets, mem_powersetCard]
            refine ⟨subset_univ _, ?_⟩
            rw [card_union_of_disjoint (hDisj i j hadj), (mem_filter.mp hi).2, (mem_filter.mp hj).2]
          simp [hadj, hmem]
        · simp [hadj]

lemma card_fourSets_superset (A : Finset (Fin 7)) :
    (fourSets.filter (fun S => A ⊆ S)).card =
      if A.card ≤ 4 then (7 - A.card).choose (4 - A.card) else 0 := by
  by_cases h4 : A.card ≤ 4
  · rw [if_pos h4]
    have hbij : (fourSets.filter (fun S => A ⊆ S)).card =
        ((univ \ A).powersetCard (4 - A.card)).card := by
      apply Finset.card_bij (fun S _ => S \ A)
      · intro S hS
        obtain ⟨hS4, hAS⟩ := mem_filter.mp hS
        have hSc : S.card = 4 := (mem_powersetCard.mp hS4).2
        rw [mem_powersetCard]
        refine ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩, ?_⟩
        have hu := sdiff_union_of_subset hAS
        have hc := card_union_of_disjoint (sdiff_disjoint (s := A) (t := S))
        rw [hu, hSc] at hc; omega
      · intro S₁ h₁ S₂ h₂ heq
        have h1 : A ⊆ S₁ := (mem_filter.mp h₁).2
        have h2 : A ⊆ S₂ := (mem_filter.mp h₂).2
        rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
      · intro T hT
        obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
        have hd : Disjoint T A := by
          rw [Finset.disjoint_left]; intro x hx; exact (mem_sdiff.mp (hTsub hx)).2
        refine ⟨T ∪ A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩, ?_⟩
        · rw [card_union_of_disjoint hd, hTcard]; omega
        · ext x; simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨hx | hx, hna⟩; exact hx; exact absurd hx hna
          · intro hx; exact ⟨Or.inl hx, fun ha => Finset.disjoint_left.mp hd hx ha⟩
    rw [hbij, card_powersetCard]
    have hsd : (univ \ A).card + A.card = 7 := by
      have hu := sdiff_union_of_subset (subset_univ A)
      have hc := card_union_of_disjoint (sdiff_disjoint (s := A) (t := univ))
      rw [hu, card_univ, Fintype.card_fin] at hc; exact hc.symm
    have hsd' : (univ \ A).card = 7 - A.card := by omega
    rw [hsd']
  · rw [if_neg h4]
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hS4, hAS⟩ := mem_filter.mp hS
    have hle := card_le_card hAS
    rw [(mem_powersetCard.mp hS4).2] at hle
    omega

def qWeight (k : ℕ) : ℕ :=
  if k = 3 then 4 else if k = 4 then 1 else 0

lemma choose_vals : (7 - 2).choose (4 - 2) = 10 ∧ (7 - 3).choose (4 - 3) = 4 ∧ (7 - 4).choose (4 - 4) = 1 := by
  decide

lemma sum_U4_eq (hCard : ∀ i, 2 ≤ (P i).card) (hV2 : (V2 P).card = 18) :
    ∑ S ∈ fourSets, (U4 P S).card = 180 + ∑ i ∈ Vplus P, qWeight (P i).card := by
  have h1 : ∑ S ∈ fourSets, (U4 P S).card =
      ∑ i : Fin 21, (fourSets.filter (fun S => P i ⊆ S)).card := by
    calc
      ∑ S ∈ fourSets, (U4 P S).card
        = ∑ S ∈ fourSets, ∑ i : Fin 21, if P i ⊆ S then 1 else 0 := by
          refine sum_congr rfl fun S _ => ?_
          rw [U4, card_filter]
      _ = ∑ i : Fin 21, ∑ S ∈ fourSets, if P i ⊆ S then 1 else 0 := sum_comm
      _ = ∑ i : Fin 21, (fourSets.filter (fun S => P i ⊆ S)).card := by
          refine sum_congr rfl fun i _ => ?_
          rw [card_filter]
  rw [h1]
  have hd : Disjoint (V2 P) (Vplus P) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hu : V2 P ∪ Vplus P = univ := by
    ext i; simp only [V2, Vplus, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
  rw [← hu, sum_union hd]
  have hleft : ∑ i ∈ V2 P, (fourSets.filter (fun S => P i ⊆ S)).card = 180 := by
    calc
      ∑ i ∈ V2 P, (fourSets.filter (fun S => P i ⊆ S)).card
        = ∑ _i ∈ V2 P, 10 := by
          refine sum_congr rfl fun i hi => ?_
          have h2 : (P i).card = 2 := (mem_filter.mp hi).2
          rw [card_fourSets_superset, h2, if_pos (by omega), choose_vals.1]
      _ = 180 := by rw [sum_const, hV2, smul_eq_mul]
  have hright : ∑ i ∈ Vplus P, (fourSets.filter (fun S => P i ⊆ S)).card =
      ∑ i ∈ Vplus P, qWeight (P i).card := by
    refine sum_congr rfl fun i hi => ?_
    have hge := hCard i
    have hne : (P i).card ≠ 2 := (mem_filter.mp hi).2
    rw [card_fourSets_superset, qWeight]
    by_cases h3 : (P i).card = 3
    · rw [h3, if_pos (by omega), if_pos rfl, choose_vals.2.1]
    · by_cases h4 : (P i).card = 4
      · rw [h4, if_pos (by omega), if_neg (by omega), if_pos rfl, choose_vals.2.2]
      · have hgt : ¬ (P i).card ≤ 4 := by omega
        rw [if_neg hgt, if_neg h3, if_neg h4]
  rw [hleft, hright]

lemma sum_dVp_eq_sum_Vplus [DecidableRel G.Adj] :
    ∑ i ∈ V2 P, dVp G P i = ∑ x ∈ Vplus P, ((V2 P).filter (fun i => G.Adj x i)).card := by
  simp only [dVp, card_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro i _
  by_cases h : G.Adj i x
  · simp [h, h.symm]
  · have h' : ¬ G.Adj x i := fun h1 => h h1.symm
    simp [h, h']

lemma main_budget [DecidableRel G.Adj] (hTri : G.CliqueFree 3) (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (hV2 : (V2 P).card = 18) (hInj : Set.InjOn P {i | (P i).card = 2}) :
    80 + 2 * (∑ i ∈ Vplus P, qWeight (P i).card) ≤ ∑ i ∈ V2 P, dV2 G P i ∧
    2 * (∑ i ∈ Vplus P, qWeight (P i).card) + (∑ i ∈ V2 P, dVp G P i) ≤ 10 := by
  have hsum : ∑ S ∈ fourSets, (2 * (U4 P S).card) ≤ ∑ S ∈ fourSets, (8 + (M4 G P S).card) :=
    sum_le_sum fun S hS => two_U4_le_eight_add_M4 P hCard hDisj hHall hInj (mem_powersetCard.mp hS).2
  rw [← mul_sum, sum_U4_eq P hCard hV2, sum_add_distrib, sum_const, sum_M4_eq_E2 P hCard hDisj hInj] at hsum
  have h4c : fourSets.card = 35 := by
    rw [fourSets, card_powersetCard, card_univ, Fintype.card_fin]; rfl
  rw [h4c] at hsum
  have h90 := sum_deg_pair_le_90 P hTri hDisj hHall hV2
  have hE : 80 + 2 * ∑ i ∈ Vplus P, qWeight (P i).card ≤ ∑ i ∈ V2 P, dV2 G P i := by
    simp only [smul_eq_mul] at hsum; omega
  exact ⟨hE, by omega⟩

lemma no_adj_if_sum_gt_7 (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    {i j : Fin 21} (h : 8 ≤ (P i).card + (P j).card) : ¬ G.Adj i j := by
  intro hadj
  have hu := card_le_card (subset_univ (P i ∪ P j))
  rw [card_union_of_disjoint (hDisj i j hadj), card_univ, Fintype.card_fin] at hu
  omega

lemma card_V2_sum (hV2 : (V2 P).card = 18) :
    ∑ i ∈ V2 P, (P i).card = 36 := by
  calc
    ∑ i ∈ V2 P, (P i).card = ∑ _i ∈ V2 P, 2 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
    _ = 36 := by rw [sum_const, hV2]; rfl

lemma sum_P_split (hV2 : (V2 P).card = 18) :
    ∑ i : Fin 21, (P i).card = 36 + ∑ i ∈ Vplus P, (P i).card := by
  have hd : Disjoint (V2 P) (Vplus P) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hu : V2 P ∪ Vplus P = univ := by
    ext i; simp only [V2, Vplus, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
  rw [← hu, sum_union hd, card_V2_sum P hV2]

lemma ordered_Vplus (hV2 : (V2 P).card = 18) :
    ∃ x y z : Fin 21, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Vplus P = {x, y, z} ∧
      (P x).card ≤ (P y).card ∧ (P y).card ≤ (P z).card := by
  obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Finset.card_eq_three.mp (card_Vplus P hV2)
  have sort3 : ∀ u v w : Fin 21, u ≠ v → u ≠ w → v ≠ w → {u, v, w} = Vplus P →
      ∃ x y z : Fin 21, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Vplus P = {x, y, z} ∧
        (P x).card ≤ (P y).card ∧ (P y).card ≤ (P z).card := by
    intro u v w huv huw hvw hset
    by_cases h1 : (P u).card ≤ (P v).card
    · by_cases h2 : (P v).card ≤ (P w).card
      · exact ⟨u, v, w, huv, huw, hvw, hset.symm, h1, h2⟩
      · by_cases h3 : (P u).card ≤ (P w).card
        · refine ⟨u, w, v, huw, huv, hvw.symm, ?_, h3, by omega⟩
          rw [← hset]; ext t; simp; tauto
        · refine ⟨w, u, v, huw.symm, hvw.symm, huv, ?_, by omega, h1⟩
          rw [← hset]; ext t; simp; tauto
    · by_cases h2 : (P u).card ≤ (P w).card
      · refine ⟨v, u, w, huv.symm, hvw, huw, ?_, by omega, h2⟩
        rw [← hset]; ext t; simp; tauto
      · by_cases h3 : (P v).card ≤ (P w).card
        · refine ⟨v, w, u, hvw, huv.symm, huw.symm, ?_, h3, by omega⟩
          rw [← hset]; ext t; simp; tauto
        · refine ⟨w, v, u, hvw.symm, huw.symm, huv.symm, ?_, by omega, by omega⟩
          rw [← hset]; ext t; simp; tauto
  exact sort3 a b c hab hac hbc heq.symm

lemma nbrs_cover_card
    (N : Finset (Fin 21)) (hN : ∀ w ∈ N, w ∈ V2 P) :
    (N.biUnion P).card ≤ 2 * N.card := by
  calc
    (N.biUnion P).card ≤ ∑ w ∈ N, (P w).card := card_biUnion_le
    _ = ∑ _w ∈ N, 2 := sum_congr rfl fun w hw => (mem_filter.mp (hN w hw)).2
    _ = 2 * N.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma quartet_deg_ge_two_of_all_sat [DecidableRel G.Adj]
    (q : Fin 21) (hq4 : (P q).card = 4)
    (hnoVp : ∀ w ∈ Vplus P, ¬ G.Adj q w)
    (hcover : ∀ v : Fin 7, v ∉ P q → ∃ w ∈ Star P v, G.Adj q w) :
    2 ≤ ((V2 P).filter (fun i => G.Adj q i)).card := by
  let N := (V2 P).filter (fun i => G.Adj q i)
  have hmiss : univ \ P q ⊆ N.biUnion P := by
    intro v hv
    have hvnot : v ∉ P q := (mem_sdiff.mp hv).2
    obtain ⟨w, hwS, hadj⟩ := hcover v hvnot
    have hwV2 : w ∈ V2 P := by
      by_contra hnot
      have hwVp : w ∈ Vplus P := by
        simp only [V2, Vplus, mem_filter, mem_univ, true_and] at hnot ⊢; exact hnot
      exact hnoVp w hwVp hadj
    exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨hwV2, hadj⟩, (mem_filter.mp hwS).2⟩
  have h1 := card_le_card hmiss
  have h2 := nbrs_cover_card P N (fun w hw => (mem_filter.mp hw).1)
  have hsd : (univ \ P q).card + (P q).card = 7 := by
    have hu := sdiff_union_of_subset (subset_univ (P q))
    have hc := card_union_of_disjoint (sdiff_disjoint (s := P q) (t := univ))
    rw [hu, card_univ, Fintype.card_fin] at hc; exact hc.symm
  change 2 ≤ N.card
  omega

lemma profile_cases (a b c : ℕ) (h1 : 3 ≤ a) (h2 : a ≤ b) (h3 : b ≤ c) (h4 : c ≤ 7)
    (hlo : 9 ≤ a + b + c) (hhi : a + b + c ≤ 13)
    (hq : qWeight a + qWeight b + qWeight c ≤ 5) :
    (a = 3 ∧ b = 4 ∧ c = 5) ∨
    (a = 3 ∧ b = 4 ∧ c = 6) ∨
    (a = 3 ∧ b = 5 ∧ c = 5) ∨
    (a = 4 ∧ b = 4 ∧ c = 4) ∨
    (a = 4 ∧ b = 4 ∧ c = 5) := by
  simp only [qWeight] at hq
  split_ifs at hq <;> omega

/-- Eliminate every non-(4,4,5) profile! -/
lemma must_be_445 [DecidableRel G.Adj] (hTri : G.CliqueFree 3) (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (hV2 : (V2 P).card = 18) (hInj : Set.InjOn P {i | (P i).card = 2})
    (hSumLo : 45 ≤ ∑ i, (P i).card) (hSumHi : ∑ i, (P i).card ≤ 49) :
    ∃ x y z : Fin 21, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Vplus P = {x, y, z} ∧
      (P x).card = 4 ∧ (P y).card = 4 ∧ (P z).card = 5 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hVp, hle1, hle2⟩ := ordered_Vplus P hV2
  have hx3 : 3 ≤ (P x).card := by
    have hxVp : x ∈ Vplus P := by rw [hVp]; simp
    have := hCard x; have := (mem_filter.mp hxVp).2; omega
  have hz7 : (P z).card ≤ 7 := by
    simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (P z))
  have hsumVp : ∑ i ∈ Vplus P, (P i).card = (P x).card + (P y).card + (P z).card := by
    rw [hVp, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]; omega
  have hsum_eq := sum_P_split P hV2
  rw [hsumVp] at hsum_eq
  have hQeq : ∑ i ∈ Vplus P, qWeight (P i).card =
      qWeight (P x).card + qWeight (P y).card + qWeight (P z).card := by
    rw [hVp, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]; omega
  have ⟨_, hbud⟩ := main_budget P hTri hCard hDisj hHall hV2 hInj
  rw [hQeq] at hbud
  have hDsum : ∑ i ∈ V2 P, dVp G P i =
      ((V2 P).filter (fun i => G.Adj x i)).card +
      ((V2 P).filter (fun i => G.Adj y i)).card +
      ((V2 P).filter (fun i => G.Adj z i)).card := by
    rw [sum_dVp_eq_sum_Vplus, hVp, sum_insert (by simp [hxy, hxz]),
      sum_insert (by simp [hyz]), sum_singleton]; omega
  -- Helper: total star sum = sum |P i|
  have hstar_sum : ∑ v : Fin 7, (Star P v).card = 36 + ((P x).card + (P y).card + (P z).card) := by
    rw [sum_star_eq_sum_card, hsum_eq]
  -- Case split on exact values of (|Px|, |Py|, |Pz|)
  have hcases := profile_cases (P x).card (P y).card (P z).card hx3 hle1 hle2 hz7
    (by omega) (by omega) (by omega)
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · -- (3, 4, 5): Q = 5 -> D = 0 -> z isolated -> 2 missed labels have Star <= 6 -> sum <= 47 != 48
    exfalso
    have hD0 : ∑ i ∈ V2 P, dVp G P i = 0 := by
      have hq3 : qWeight 3 = 4 := rfl
      have hq4 : qWeight 4 = 1 := rfl
      have hq5 : qWeight 5 = 0 := rfl
      rw [ha, hb, hc, hq3, hq4, hq5] at hbud; omega
    have hzIso : ∀ w, ¬ G.Adj z w := by
      intro w hadj
      by_cases hw : w ∈ V2 P
      · have hpos : 0 < ((V2 P).filter (fun i => G.Adj z i)).card :=
          card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hadj⟩⟩
        omega
      · have hwVp : w ∈ Vplus P := by
          simp only [V2, Vplus, mem_filter, mem_univ, true_and] at hw ⊢; exact hw
        rw [hVp] at hwVp
        rcases mem_insert.mp hwVp with rfl | hw1
        · exact no_adj_if_sum_gt_7 P hDisj (by omega) hadj
        · rcases mem_insert.mp hw1 with rfl | hw2
          · exact no_adj_if_sum_gt_7 P hDisj (by omega) hadj
          · rw [mem_singleton.mp hw2] at hadj; exact G.loopless.irrefl z hadj
    have hsd : (univ \ P z).card = 2 := by
      have hu := sdiff_union_of_subset (subset_univ (P z))
      have hcu := card_union_of_disjoint (sdiff_disjoint (s := P z) (t := univ))
      rw [hu, card_univ, Fintype.card_fin, hc] at hcu; omega
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hsd
    have hu_not : u ∉ P z := (mem_sdiff.mp (by rw [huv_eq]; simp)).2
    have hv_not : v ∉ P z := (mem_sdiff.mp (by rw [huv_eq]; simp)).2
    have hu6 : (Star P u).card ≤ 6 := isolated_miss_le_six P hDisj hHall z hzIso u hu_not
    have hv6 : (Star P v).card ≤ 6 := isolated_miss_le_six P hDisj hHall z hzIso v hv_not
    have hle47 : ∑ t : Fin 7, (Star P t).card ≤ 47 := by
      have hsub : ∑ t : Fin 7, (Star P t).card ≤
          ∑ t : Fin 7, (if t = u ∨ t = v then 6 else 7) := by
        apply sum_le_sum; intro t _
        split_ifs with ht
        · rcases ht with rfl | rfl; exact hu6; exact hv6
        · exact star_card_le_seven P hDisj hHall t
      have hcalc : ∑ t : Fin 7, (if t = u ∨ t = v then 6 else 7) = 47 := by
        have h7 : ∑ _t : Fin 7, 7 = 49 := by simp
        have hdiff : ∑ t : Fin 7, (if t = u ∨ t = v then 6 else 7) +
            ∑ t : Fin 7, (if t = u ∨ t = v then 1 else 0) = 49 := by
          rw [← sum_add_distrib]
          calc ∑ t : Fin 7, ((if t = u ∨ t = v then 6 else 7) + (if t = u ∨ t = v then 1 else 0))
              = ∑ _t : Fin 7, 7 := sum_congr rfl fun t _ => by split_ifs <;> omega
            _ = 49 := by simp
        have h2 : ∑ t : Fin 7, (if t = u ∨ t = v then 1 else 0) = 2 := by
          rw [← card_filter]
          have : univ.filter (fun t : Fin 7 => t = u ∨ t = v) = {u, v} := by ext t; simp
          rw [this, card_pair huv]
        omega
      omega
    omega
  · -- (3, 4, 6): Q = 5 -> D = 0 -> z isolated -> 1 missed label has Star <= 6 -> sum <= 48 != 49
    exfalso
    have hzIso : ∀ w, ¬ G.Adj z w := fun w hadj =>
      no_adj_if_sum_gt_7 P hDisj (by have := hCard w; omega) hadj
    have hsd : (univ \ P z).card = 1 := by
      have hu := sdiff_union_of_subset (subset_univ (P z))
      have hcu := card_union_of_disjoint (sdiff_disjoint (s := P z) (t := univ))
      rw [hu, card_univ, Fintype.card_fin, hc] at hcu; omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsd
    have hu_not : u ∉ P z := (mem_sdiff.mp (by rw [hu_eq]; simp)).2
    have hu6 : (Star P u).card ≤ 6 := isolated_miss_le_six P hDisj hHall z hzIso u hu_not
    have hle48 : ∑ t : Fin 7, (Star P t).card ≤ 48 := by
      have hsub : ∑ t : Fin 7, (Star P t).card ≤ ∑ t : Fin 7, (if t = u then 6 else 7) := by
        apply sum_le_sum; intro t _
        split_ifs with ht
        · subst ht; exact hu6
        · exact star_card_le_seven P hDisj hHall t
      have hcalc : ∑ t : Fin 7, (if t = u then 6 else 7) = 48 := by
        have hdiff : ∑ t : Fin 7, (if t = u then 6 else 7) + ∑ t : Fin 7, (if t = u then 1 else 0) = 49 := by
          rw [← sum_add_distrib]
          calc ∑ t : Fin 7, ((if t = u then 6 else 7) + (if t = u then 1 else 0))
              = ∑ _t : Fin 7, 7 := sum_congr rfl fun t _ => by split_ifs <;> omega
            _ = 49 := by simp
        have h1 : ∑ t : Fin 7, (if t = u then 1 else 0) = 1 := by simp
        omega
      omega
    omega
  · -- (3, 5, 5): Q = 4 -> D <= 2, sum = 49 -> all stars sat, none of x,y,z adj -> each has >=1 V2-nbr -> D >= 3
    exfalso
    have hD2 : ∑ i ∈ V2 P, dVp G P i ≤ 2 := by simp [qWeight, ha, hb, hc] at hbud; omega
    have hallSat : ∀ v : Fin 7, (Star P v).card = 7 := by
      intro v; by_contra hne
      have hlt : (Star P v).card ≤ 6 := by have := star_card_le_seven P hDisj hHall v; omega
      have hle48 : ∑ t : Fin 7, (Star P t).card ≤ 48 := by
        have hsub : ∑ t : Fin 7, (Star P t).card ≤ ∑ t : Fin 7, (if t = v then 6 else 7) := by
          apply sum_le_sum; intro t _; split_ifs with ht
          · subst ht; exact hlt
          · exact star_card_le_seven P hDisj hHall t
        have hdiff : ∑ t : Fin 7, (if t = v then 6 else 7) + ∑ t : Fin 7, (if t = v then 1 else 0) = 49 := by
          rw [← sum_add_distrib]
          calc ∑ t : Fin 7, ((if t = v then 6 else 7) + (if t = v then 1 else 0))
              = ∑ _t : Fin 7, 7 := sum_congr rfl fun t _ => by split_ifs <;> omega
            _ = 49 := by simp
        have h1 : ∑ t : Fin 7, (if t = v then 1 else 0) = 1 := by simp
        omega
      omega
    have hge1 : ∀ q ∈ Vplus P, 1 ≤ ((V2 P).filter (fun i => G.Adj q i)).card := by
      intro q hq
      have hqlt : (P q).card < 7 := by
        rw [hVp] at hq
        rcases mem_insert.mp hq with rfl | hq1
        · omega
        · rcases mem_insert.mp hq1 with rfl | hq2
          · omega
          · rw [mem_singleton.mp hq2]; omega
      have hne_sdiff : (univ \ P q).Nonempty := by
        rw [← card_pos]
        have hu := sdiff_union_of_subset (subset_univ (P q))
        have hcu := card_union_of_disjoint (sdiff_disjoint (s := P q) (t := univ))
        rw [hu, card_univ, Fintype.card_fin] at hcu; omega
      obtain ⟨v, hv⟩ := hne_sdiff
      obtain ⟨w, _, hadj⟩ := saturated_star_has_nbr P hDisj hHall v (hallSat v) q (mem_sdiff.mp hv).2
      have hwV2 : w ∈ V2 P := by
        by_contra hnot
        have hwVp : w ∈ Vplus P := by
          simp only [V2, Vplus, mem_filter, mem_univ, true_and] at hnot ⊢; exact hnot
        rw [hVp] at hq hwVp
        rcases mem_insert.mp hq with rfl | hq1 <;> rcases mem_insert.mp hwVp with rfl | hw1
        · exact G.loopless.irrefl _ hadj
        · rcases mem_insert.mp hw1 with rfl | hw2
          · exact no_adj_if_sum_gt_7 P hDisj (by omega) hadj
          · rw [mem_singleton.mp hw2] at hadj; exact no_adj_if_sum_gt_7 P hDisj (by omega) hadj
        · rcases mem_insert.mp hq1 with rfl | hq2
          · exact no_adj_if_sum_gt_7 P hDisj (by omega) hadj
          · rw [mem_singleton.mp hq2] at hadj; exact no_adj_if_sum_gt_7 P hDisj (by omega) hadj
        · rcases mem_insert.mp hq1 with rfl | hq2 <;> rcases mem_insert.mp hw1 with rfl | hw2
          · exact G.loopless.irrefl _ hadj
          · rw [mem_singleton.mp hw2] at hadj; exact no_adj_if_sum_gt_7 P hDisj (by omega) hadj
          · rw [mem_singleton.mp hq2] at hadj; exact no_adj_if_sum_gt_7 P hDisj (by omega) hadj
          · rw [mem_singleton.mp hq2, mem_singleton.mp hw2] at hadj; exact G.loopless.irrefl _ hadj
      exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hwV2, hadj⟩⟩
    have hx1 := hge1 x (by rw [hVp]; simp)
    have hy1 := hge1 y (by rw [hVp]; simp)
    have hz1 := hge1 z (by rw [hVp]; simp)
    omega
  · -- (4, 4, 4): Q = 3 -> D <= 4, sum = 48 -> one star v0 has size 6, others 7 -> D >= 5
    exfalso
    have hD4 : ∑ i ∈ V2 P, dVp G P i ≤ 4 := by simp [qWeight, ha, hb, hc] at hbud; omega
    have hnoVp : ∀ q ∈ Vplus P, ∀ w ∈ Vplus P, ¬ G.Adj q w := by
      intro q hq w hw hadj
      have hqc : (P q).card = 4 := by
        rw [hVp] at hq
        rcases mem_insert.mp hq with rfl | h1
        · exact ha
        · rcases mem_insert.mp h1 with rfl | h2; exact hb; rw [mem_singleton.mp h2]; exact hc
      have hwc : (P w).card = 4 := by
        rw [hVp] at hw
        rcases mem_insert.mp hw with rfl | h1
        · exact ha
        · rcases mem_insert.mp h1 with rfl | h2; exact hb; rw [mem_singleton.mp h2]; exact hc
      exact no_adj_if_sum_gt_7 P hDisj (by omega) hadj
    -- Find unique v0 with Star v0 = 6 and all others = 7
    have hex_v0 : ∃ v0 : Fin 7, (Star P v0).card = 6 ∧ ∀ v : Fin 7, v ≠ v0 → (Star P v).card = 7 := by
      have hex : ∃ v0 : Fin 7, (Star P v0).card < 7 := by
        by_contra hall; push Not at hall
        have h49 : ∑ v : Fin 7, (Star P v).card = 49 := by
          calc ∑ v : Fin 7, (Star P v).card = ∑ _v : Fin 7, 7 :=
                sum_congr rfl fun v _ => le_antisymm (star_card_le_seven P hDisj hHall v) (hall v)
            _ = 49 := by simp
        omega
      obtain ⟨v0, hv0lt⟩ := hex
      refine ⟨v0, ?_, ?_⟩
      · by_contra hne6
        have hle5 : (Star P v0).card ≤ 5 := by omega
        have hle47 : ∑ v : Fin 7, (Star P v).card ≤ 47 := by
          have hsub : ∑ v : Fin 7, (Star P v).card ≤ ∑ v : Fin 7, (if v = v0 then 5 else 7) := by
            apply sum_le_sum; intro v _; split_ifs with hv
            · subst hv; exact hle5
            · exact star_card_le_seven P hDisj hHall v
          have hdiff : ∑ v : Fin 7, (if v = v0 then 5 else 7) + ∑ v : Fin 7, (if v = v0 then 2 else 0) = 49 := by
            rw [← sum_add_distrib]
            calc ∑ v : Fin 7, ((if v = v0 then 5 else 7) + (if v = v0 then 2 else 0))
                = ∑ _v : Fin 7, 7 := sum_congr rfl fun v _ => by split_ifs <;> omega
              _ = 49 := by simp
          have h2 : ∑ v : Fin 7, (if v = v0 then 2 else 0) = 2 := by simp
          omega
        omega
      · intro v hvne; by_contra hne7
        have hle6v : (Star P v).card ≤ 6 := by have := star_card_le_seven P hDisj hHall v; omega
        have hle60 : (Star P v0).card ≤ 6 := by omega
        have hle47 : ∑ t : Fin 7, (Star P t).card ≤ 47 := by
          have hsub : ∑ t : Fin 7, (Star P t).card ≤ ∑ t : Fin 7, (if t = v0 ∨ t = v then 6 else 7) := by
            apply sum_le_sum; intro t _; split_ifs with ht
            · rcases ht with rfl | rfl; exact hle60; exact hle6v
            · exact star_card_le_seven P hDisj hHall t
          have hdiff : ∑ t : Fin 7, (if t = v0 ∨ t = v then 6 else 7) +
              ∑ t : Fin 7, (if t = v0 ∨ t = v then 1 else 0) = 49 := by
            rw [← sum_add_distrib]
            calc ∑ t : Fin 7, ((if t = v0 ∨ t = v then 6 else 7) + (if t = v0 ∨ t = v then 1 else 0))
                = ∑ _t : Fin 7, 7 := sum_congr rfl fun t _ => by split_ifs <;> omega
              _ = 49 := by simp
          have h2 : ∑ t : Fin 7, (if t = v0 ∨ t = v then 1 else 0) = 2 := by
            rw [← card_filter]
            have : univ.filter (fun t : Fin 7 => t = v0 ∨ t = v) = {v0, v} := by ext t; simp
            rw [this, card_pair hvne.symm]
          omega
        omega
    obtain ⟨v0, hv0_6, hoth_7⟩ := hex_v0
    -- Every quartet q has >= 1 V2-neighbor, and if it has < 2 then v0 ∉ P q and no nbr in Star v0
    have hq_prop : ∀ q ∈ Vplus P, (P q).card = 4 →
        1 ≤ ((V2 P).filter (fun i => G.Adj q i)).card ∧
        (((V2 P).filter (fun i => G.Adj q i)).card < 2 →
          v0 ∉ P q ∧ ¬ ∃ w ∈ Star P v0, G.Adj q w) := by
      intro q hq hq4
      have hsd : (univ \ P q).card = 3 := by
        have hu := sdiff_union_of_subset (subset_univ (P q))
        have hcu := card_union_of_disjoint (sdiff_disjoint (s := P q) (t := univ))
        rw [hu, card_univ, Fintype.card_fin, hq4] at hcu; omega
      constructor
      · -- At least 2 elements of univ \ P q differ from v0, so pick one != v0
        have hne_other : ((univ \ P q).erase v0).Nonempty := by
          rw [← card_pos]
          by_cases h : v0 ∈ univ \ P q
          · rw [card_erase_of_mem h]; omega
          · rw [erase_eq_of_notMem h]; omega
        obtain ⟨v, hv⟩ := hne_other
        have hvne : v ≠ v0 := (mem_erase.mp hv).1
        have hvnot : v ∉ P q := (mem_sdiff.mp (mem_erase.mp hv).2).2
        obtain ⟨w, _, hadj⟩ := saturated_star_has_nbr P hDisj hHall v (hoth_7 v hvne) q hvnot
        have hwV2 : w ∈ V2 P := by
          by_contra hnot
          have hwVp : w ∈ Vplus P := by
            simp only [V2, Vplus, mem_filter, mem_univ, true_and] at hnot ⊢; exact hnot
          exact hnoVp q hq w hwVp hadj
        exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hwV2, hadj⟩⟩
      · intro hlt
        by_contra hnot
        have hcover : ∀ v : Fin 7, v ∉ P q → ∃ w ∈ Star P v, G.Adj q w := by
          intro v hvnot
          by_cases hv : v = v0
          · subst hv; by_contra hno; exact hnot ⟨hvnot, hno⟩
          · exact saturated_star_has_nbr P hDisj hHall v (hoth_7 v hv) q hvnot
        have h2 := quartet_deg_ge_two_of_all_sat P q hq4 (hnoVp q hq) hcover
        omega
    have hxVp : x ∈ Vplus P := by rw [hVp]; simp
    have hyVp : y ∈ Vplus P := by rw [hVp]; simp
    have hzVp : z ∈ Vplus P := by rw [hVp]; simp
    obtain ⟨hx1, hxlt⟩ := hq_prop x hxVp ha
    obtain ⟨hy1, hylt⟩ := hq_prop y hyVp hb
    obtain ⟨hz1, hzlt⟩ := hq_prop z hzVp hc
    -- At most one of x, y, z can have < 2 V2-neighbors!
    have hnot_two : ∀ p q : Fin 21, p ∈ Vplus P → q ∈ Vplus P → p ≠ q →
        (v0 ∉ P p ∧ ¬ ∃ w ∈ Star P v0, G.Adj p w) →
        (v0 ∉ P q ∧ ¬ ∃ w ∈ Star P v0, G.Adj q w) → False := by
      intro p q hp hq hpq ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
      rcases two_outside_six_star P hDisj hHall v0 hv0_6 p q hpq hp1 hq1 (hnoVp p hp q hq) with h | h
      · exact hp2 h
      · exact hq2 h
    by_cases hdx : ((V2 P).filter (fun i => G.Adj x i)).card < 2
    · have hdy : ¬ ((V2 P).filter (fun i => G.Adj y i)).card < 2 := fun h =>
        hnot_two x y hxVp hyVp hxy (hxlt hdx) (hylt h)
      have hdz : ¬ ((V2 P).filter (fun i => G.Adj z i)).card < 2 := fun h =>
        hnot_two x z hxVp hzVp hxz (hxlt hdx) (hzlt h)
      omega
    · by_cases hdy : ((V2 P).filter (fun i => G.Adj y i)).card < 2
      · have hdz : ¬ ((V2 P).filter (fun i => G.Adj z i)).card < 2 := fun h =>
          hnot_two y z hyVp hzVp hyz (hylt hdy) (hzlt h)
        omega
      · omega
  · exact ⟨x, y, z, hxy, hxz, hyz, hVp, ha, hb, hc⟩

end Comb


def natToFin7 (n : Nat) : Fin 7 := ⟨n % 7, Nat.mod_lt _ (by omega)⟩
def pairToFinset7 (p : Nat × Nat) : Finset (Fin 7) := {natToFin7 p.1, natToFin7 p.2}
def listToFinset7 (l : List Nat) : Finset (Fin 7) := (l.map natToFin7).toFinset

def allPairs : List (Nat × Nat) :=
  (List.range 7).flatMap fun a =>
    ((List.range 7).filter (fun b => a < b)).map fun b => (a, b)

def allFours : List (List Nat) :=
  (List.range 7).flatMap fun a =>
    ((List.range 7).filter (fun b => a < b)).flatMap fun b =>
      ((List.range 7).filter (fun c => b < c)).flatMap fun c =>
        ((List.range 7).filter (fun d => c < d)).map fun d => [a, b, c, d]

def pairDisj (p q : Nat × Nat) : Bool :=
  p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2

def buildV2 (miss : List (Nat × Nat)) : List (Nat × Nat) :=
  allPairs.filter (fun p => !miss.contains p)

def buildEdges (v2 : List (Nat × Nat)) : List (Nat × Nat) :=
  (List.range 18).flatMap fun u =>
    ((List.range 18).filter (fun v => u < v && pairDisj (v2.getD u (0,0)) (v2.getD v (0,0)))).map
      fun v => (u, v)

def findEdgeAux (u v : Nat) (idx : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | p :: rest => if p.1 == u && p.2 == v then some idx else findEdgeAux u v (idx + 1) rest

def buildIncGo (v : Nat) (idx : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | p :: rest => if p.1 == v || p.2 == v then idx :: buildIncGo v (idx + 1) rest else buildIncGo v (idx + 1) rest

def buildInc (edges : List (Nat × Nat)) (v : Nat) : List Nat :=
  buildIncGo v 0 edges


def buildConstraints (px py : List Nat) (miss : List (Nat × Nat)) : List Constraint :=
  let v2 := buildV2 miss
  let edges := buildEdges v2
  let fourCs : List Constraint := allFours.flatMap fun S =>
    let inS := (List.range 18).filter fun i =>
      let p := v2.getD i (0,0)
      S.contains p.1 && S.contains p.2
    let qcnt := (if px.all (fun t => S.contains t) then 1 else 0) +
                (if py.all (fun t => S.contains t) then 1 else 0)
    let req := inS.length + qcnt - 4
    let disj := (List.range edges.length).filter fun eid =>
      let e := edges.getD eid (0,0)
      inS.contains e.1 && inS.contains e.2
    let c1 := if req < disj.length then [(disj.map (fun e => (e, true)), req)] else []
    let c2 := if 0 < req then [(disj.map (fun e => (e, false)), disj.length - req)] else []
    c1 ++ c2
  let triCs : List Constraint := (List.range 18).flatMap fun u =>
    ((List.range 18).filter (fun v => u < v)).flatMap fun v =>
      match findEdgeAux u v 0 edges with
      | none => []
      | some euv =>
        ((List.range 18).filter (fun w => v < w)).flatMap fun w =>
          match findEdgeAux u w 0 edges, findEdgeAux v w 0 edges with
          | some euw, some evw => [([(euv, true), (euw, true), (evw, true)], 2)]
          | _, _ => []
  let degCs : List Constraint := (List.range 18).flatMap fun v =>
    let p := v2.getD v (0,0)
    let inc := buildInc edges v
    let md := if p.1 == 5 && p.2 == 6 then 4 else 5
    let c1 := [(inc.map (fun e => (e, true)), md)]
    let c2 := if p.1 == 5 || p.2 == 5 || p.1 == 6 || p.2 == 6 then
                [(inc.map (fun e => (e, false)), inc.length - md)]
              else []
    c1 ++ c2
  let mx := (List.range 7).filter (fun t => !px.contains t)
  let my := (List.range 7).filter (fun t => !py.contains t)
  let inMx := (List.range 18).filter fun i =>
    let p := v2.getD i (0,0); mx.contains p.1 && mx.contains p.2
  let inMy := (List.range 18).filter fun i =>
    let p := v2.getD i (0,0); my.contains p.1 && my.contains p.2
  let uxy := (List.range 18).filter fun i => inMx.contains i || inMy.contains i
  let capOf (grp : List Nat) (sub : Nat) : Constraint :=
    (grp.flatMap fun v => (buildInc edges v).map (fun e => (e, true)), 5 * grp.length - sub)
  fourCs ++ triCs ++ degCs ++ [capOf inMx 2, capOf inMy 2, capOf uxy 4]



lemma countSat_append (x : Nat → Bool) (l1 l2 : List (Nat × Bool)) :
    countSat x (l1 ++ l2) = countSat x l1 + countSat x l2 := by
  induction l1 with
  | nil => simp [countSat]
  | cons p rest ih =>
    rcases p with ⟨e, b⟩
    simp [countSat, ih, Nat.add_assoc]

lemma countSat_flatMap {α : Type*} (x : Nat → Bool) (L : List α) (f : α → List (Nat × Bool)) :
    countSat x (L.flatMap f) = (L.map (fun a => countSat x (f a))).sum := by
  induction L with
  | nil => simp [countSat]
  | cons a rest ih => simp [List.flatMap_cons, countSat_append, ih]

lemma countSat_map_true (x : Nat → Bool) (L : List Nat) (hL : ∀ e ∈ L, e < 256) :
    countSat x (L.map (fun e => (e, true))) = (L.filter (fun e => x e == true)).length := by
  induction L with
  | nil => simp [countSat]
  | cons e rest ih =>
    have he : e < 256 := hL e List.mem_cons_self
    have hr : ∀ e' ∈ rest, e' < 256 := fun e' h => hL e' (List.mem_cons_of_mem e h)
    simp only [List.map_cons, countSat, Nat.mod_eq_of_lt he, List.filter_cons, ih hr]
    cases hx : x e <;> simp [Nat.add_comm]

lemma countSat_map_false_add_true (x : Nat → Bool) (L : List Nat) :
    countSat x (L.map (fun e => (e, false))) + countSat x (L.map (fun e => (e, true))) = L.length := by
  induction L with
  | nil => simp [countSat]
  | cons e rest ih =>
    simp only [List.map_cons, countSat, List.length_cons]
    cases hx : x (e % 256) <;> simp <;> omega

lemma natToFin7_inj {a b : Nat} (ha : a < 7) (hb : b < 7) :
    natToFin7 a = natToFin7 b ↔ a = b := by
  simp only [natToFin7, Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma mem_listToFinset7 {l : List Nat} (hl : ∀ x ∈ l, x < 7) {a : Nat} (ha : a < 7) :
    natToFin7 a ∈ listToFinset7 l ↔ l.contains a = true := by
  simp only [listToFinset7, List.mem_toFinset, List.mem_map, List.contains_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, heq⟩
    rwa [(natToFin7_inj (hl x hx) ha).mp heq] at hx
  · intro ha'; exact ⟨a, ha', rfl⟩

lemma pairToFinset7_inj {p q : Nat × Nat} (hp : p.1 < p.2 ∧ p.2 < 7) (hq : q.1 < q.2 ∧ q.2 < 7) :
    pairToFinset7 p = pairToFinset7 q ↔ p = q := by
  constructor
  · intro heq
    have h1 : natToFin7 p.1 ∈ pairToFinset7 q := heq ▸ by simp [pairToFinset7]
    have h2 : natToFin7 p.2 ∈ pairToFinset7 q := heq ▸ by simp [pairToFinset7]
    simp only [pairToFinset7, mem_insert, mem_singleton] at h1 h2
    have e11 := natToFin7_inj (a := p.1) (b := q.1) (by omega) (by omega)
    have e12 := natToFin7_inj (a := p.1) (b := q.2) (by omega) (by omega)
    have e21 := natToFin7_inj (a := p.2) (b := q.1) (by omega) (by omega)
    have e22 := natToFin7_inj (a := p.2) (b := q.2) (by omega) (by omega)
    rw [e11, e12] at h1
    rw [e21, e22] at h2
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    dsimp only at hp hq h1 h2
    exact Prod.ext (by omega) (by omega)
  · rintro rfl; rfl

lemma pairDisj_iff {p q : Nat × Nat} (hp : p.1 < p.2 ∧ p.2 < 7) (hq : q.1 < q.2 ∧ q.2 < 7) :
    pairDisj p q = true ↔ Disjoint (pairToFinset7 p) (pairToFinset7 q) := by
  simp only [pairDisj, Bool.and_eq_true, bne_iff_ne, Finset.disjoint_left, pairToFinset7,
    mem_insert, mem_singleton]
  have h11 := natToFin7_inj (a := p.1) (b := q.1) (by omega) (by omega)
  have h12 := natToFin7_inj (a := p.1) (b := q.2) (by omega) (by omega)
  have h21 := natToFin7_inj (a := p.2) (b := q.1) (by omega) (by omega)
  have h22 := natToFin7_inj (a := p.2) (b := q.2) (by omega) (by omega)
  constructor
  · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ t (rfl | rfl) (h | h)
    · exact a1 (h11.mp h)
    · exact a2 (h12.mp h)
    · exact a3 (h21.mp h)
    · exact a4 (h22.mp h)
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro he; exact h (Or.inl rfl) (Or.inl (h11.mpr he))
    · intro he; exact h (Or.inl rfl) (Or.inr (h12.mpr he))
    · intro he; exact h (Or.inr rfl) (Or.inl (h21.mpr he))
    · intro he; exact h (Or.inr rfl) (Or.inr (h22.mpr he))

lemma allPairs_mem {p : Nat × Nat} : p ∈ allPairs ↔ p.1 < p.2 ∧ p.2 < 7 := by
  simp only [allPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩; exact ⟨hab, hb⟩
  · rintro ⟨hab, hb⟩; exact ⟨p.1, by omega, p.2, ⟨hb, hab⟩, rfl⟩

lemma allPairs_nodup : allPairs.Nodup := by decide

lemma allFours_spec : ∀ S ∈ allFours, S.length = 4 ∧ S.Nodup ∧ (∀ x ∈ S, x < 7) ∧ (listToFinset7 S).card = 4 := by
  decide

lemma findEdgeAux_some {u v idx k : Nat} {L : List (Nat × Nat)}
    (h : findEdgeAux u v idx L = some k) :
    idx ≤ k ∧ k < idx + L.length ∧ L.getD (k - idx) (0, 0) = (u, v) := by
  induction L generalizing idx with
  | nil => simp [findEdgeAux] at h
  | cons p rest ih =>
    simp only [findEdgeAux] at h
    split_ifs at h with hp
    · injection h with hk; subst hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      refine ⟨le_refl _, by simp, ?_⟩
      simpa [List.getD] using Prod.ext hp.1 hp.2
    · obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
      rw [hsub]
      simpa [List.getD] using h3

lemma buildIncGo_spec (v : Nat) (idx : Nat) (L : List (Nat × Nat)) :
    (buildIncGo v idx L).Nodup ∧
    (∀ eid, eid ∈ buildIncGo v idx L ↔
      idx ≤ eid ∧ eid < idx + L.length ∧
      ((L.getD (eid - idx) (0, 0)).1 = v ∨ (L.getD (eid - idx) (0, 0)).2 = v)) := by
  induction L generalizing idx with
  | nil =>
    refine ⟨List.nodup_nil, fun eid => by
      simp only [buildIncGo, List.not_mem_nil, false_iff, List.length_nil, Nat.add_zero]
      omega⟩
  | cons p rest ih =>
    obtain ⟨hnodup, hmem⟩ := ih (idx + 1)
    simp only [buildIncGo]
    split_ifs with hp
    · simp only [Bool.or_eq_true, beq_iff_eq] at hp
      refine ⟨List.nodup_cons.mpr ⟨fun h => by have := (hmem idx).mp h; omega, hnodup⟩, ?_⟩
      intro eid
      rw [List.mem_cons, hmem]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · refine ⟨le_refl _, by simp, ?_⟩
          simpa [Nat.sub_self, List.getD] using hp
        · refine ⟨by omega, by simp; omega, ?_⟩
          have hsub : eid - idx = (eid - (idx + 1)) + 1 := by omega
          rw [hsub]; simpa [List.getD] using h3
      · rintro ⟨h1, h2, h3⟩
        by_cases heq : eid = idx
        · exact Or.inl heq
        · right
          have hsub : eid - idx = (eid - (idx + 1)) + 1 := by omega
          rw [hsub] at h3
          exact ⟨by omega, by simp at h2; omega, by simpa [List.getD] using h3⟩
    · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hp
      refine ⟨hnodup, fun eid => ?_⟩
      rw [hmem]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hsub : eid - idx = (eid - (idx + 1)) + 1 := by omega
        exact ⟨by omega, by simp; omega, by rw [hsub]; simpa [List.getD] using h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hne : eid ≠ idx := by
          rintro rfl
          simp only [Nat.sub_self, List.getD, List.getElem?_cons_zero, Option.getD_some] at h3
          rcases h3 with h3 | h3
          · exact hp.1 h3
          · exact hp.2 h3
        have hsub : eid - idx = (eid - (idx + 1)) + 1 := by omega
        rw [hsub] at h3
        exact ⟨by omega, by simp at h2; omega, by simpa [List.getD] using h3⟩

lemma buildEdges_mem (v2 : List (Nat × Nat)) {e : Nat × Nat} :
    e ∈ buildEdges v2 ↔
      e.1 < e.2 ∧ e.2 < 18 ∧ pairDisj (v2.getD e.1 (0, 0)) (v2.getD e.2 (0, 0)) = true := by
  simp only [buildEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, huv, hdj⟩, rfl⟩; exact ⟨huv, hv, hdj⟩
  · rintro ⟨huv, hv, hdj⟩; exact ⟨e.1, by omega, e.2, ⟨hv, huv, hdj⟩, rfl⟩

lemma buildEdges_nodup (v2 : List (Nat × Nat)) : (buildEdges v2).Nodup := by
  unfold buildEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · refine (List.nodup_range.filter _).map ?_
    intro a b h; exact congrArg Prod.snd h
  · refine List.nodup_range.imp ?_
    intro u₁ u₂ hne e h1 h2
    simp only [List.mem_map] at h1 h2
    rcases h1 with ⟨v1, _, rfl⟩
    rcases h2 with ⟨v2', _, hEq⟩
    exact hne (congrArg Prod.fst hEq).symm

lemma getD_mem_of_lt {α : Type*} [Inhabited α] {L : List α} {i : Nat} (hi : i < L.length) (d : α) :
    L.getD i d ∈ L := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

lemma getD_eq_getElem {α : Type*} {L : List α} {i : Nat} (hi : i < L.length) (d : α) :
    L.getD i d = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

lemma getD_inj_of_nodup {α : Type*} {L : List α} (hnd : L.Nodup) {i j : Nat}
    (hi : i < L.length) (hj : j < L.length) (d : α)
    (heq : L.getD i d = L.getD j d) : i = j := by
  rw [getD_eq_getElem hi, getD_eq_getElem hj] at heq
  exact (List.Nodup.getElem_inj_iff hnd).mp heq


structure CanonOrbit (px py : List Nat) (miss : List (Nat × Nat)) where
  G : SimpleGraph (Fin 21)
  dec : DecidableRel G.Adj
  P : Fin 21 → Finset (Fin 7)
  x : Fin 21
  y : Fin 21
  z : Fin 21
  hTri : G.CliqueFree 3
  hCard : ∀ i, 2 ≤ (P i).card
  hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j)
  hV2 : (V2 P).card = 18
  hInj : Set.InjOn P {i | (P i).card = 2}
  hxy : x ≠ y
  hxz : x ≠ z
  hyz : y ≠ z
  hVp : Vplus P = {x, y, z}
  hPx : P x = listToFinset7 px
  hPy : P y = listToFinset7 py
  hPz : P z = listToFinset7 [0, 1, 2, 3, 4]
  hMiss : ∀ p ∈ allPairs, (∃ i ∈ V2 P, P i = pairToFinset7 p) ↔ !miss.contains p
  hFourEq : ∀ S ∈ fourSets, 2 * (U4 P S).card = 8 + (@M4 G dec P S).card
  hDegPair : ∀ i ∈ V2 P, @dV2 G dec P i + @dVp G dec P i ≤ 5
  hDegW : ∀ i ∈ V2 P, P i = pairToFinset7 (5, 6) → @dV2 G dec P i = 4
  hDeg56 : ∀ i ∈ V2 P, ((5 : Fin 7) ∈ P i ∨ (6 : Fin 7) ∈ P i) →
    P i ≠ pairToFinset7 (5, 6) → @dV2 G dec P i = 5
  hDegX : 2 ≤ @dV2 G dec P x
  hDegY : 2 ≤ @dV2 G dec P y

def edgeVal (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] (vOf : Fin 18 → Fin 21)
    (edges : List (Nat × Nat)) (eid : Nat) : Bool :=
  if eid < edges.length then
    let e := edges.getD eid (0, 0)
    if h1 : e.1 < 18 then if h2 : e.2 < 18 then
      decide (G.Adj (vOf ⟨e.1, h1⟩) (vOf ⟨e.2, h2⟩))
    else false else false
  else false

set_option maxHeartbeats 800000 in
theorem buildConstraints_sat {px py : List Nat} {miss : List (Nat × Nat)}
    (hpx : ∀ t ∈ px, t < 7) (hpy : ∀ t ∈ py, t < 7)
    (hv2len : (buildV2 miss).length = 18)
    (hedlen : (buildEdges (buildV2 miss)).length < 256)
    (c : CanonOrbit px py miss) :
    ∃ x : Nat → Bool, ∀ con ∈ buildConstraints px py miss, satConstraint x con := by
  let : DecidableRel c.G.Adj := c.dec
  set v2 := buildV2 miss
  set edges := buildEdges v2
  have hv2_nodup : v2.Nodup := allPairs_nodup.filter _
  have hv2_sub : ∀ p ∈ v2, p.1 < p.2 ∧ p.2 < 7 := fun p hp =>
    allPairs_mem.mp (List.mem_filter.mp hp).1
  have hv2_ex : ∀ u : Fin 18, ∃ i ∈ V2 c.P, c.P i = pairToFinset7 (v2.getD u.val (0, 0)) := by
    intro u
    have hmem : v2.getD u.val (0, 0) ∈ v2 := getD_mem_of_lt (by omega) _
    have h1 := List.mem_filter.mp hmem
    exact (c.hMiss _ h1.1).mpr h1.2
  let vOf : Fin 18 → Fin 21 := fun u => Classical.choose (hv2_ex u)
  have hvOf_V2 : ∀ u : Fin 18, vOf u ∈ V2 c.P := fun u => (Classical.choose_spec (hv2_ex u)).1
  have hvOf_P : ∀ u : Fin 18, c.P (vOf u) = pairToFinset7 (v2.getD u.val (0, 0)) :=
    fun u => (Classical.choose_spec (hv2_ex u)).2
  have hvOf_inj : Function.Injective vOf := by
    intro u₁ u₂ heq
    have hPeq : pairToFinset7 (v2.getD u₁.val (0, 0)) = pairToFinset7 (v2.getD u₂.val (0, 0)) := by
      rw [← hvOf_P u₁, ← hvOf_P u₂, heq]
    have h1 := hv2_sub _ (getD_mem_of_lt (by omega : u₁.val < v2.length) (0, 0))
    have h2 := hv2_sub _ (getD_mem_of_lt (by omega : u₂.val < v2.length) (0, 0))
    have hpeq := (pairToFinset7_inj h1 h2).mp hPeq
    exact Fin.ext (getD_inj_of_nodup hv2_nodup (by omega) (by omega) (0, 0) hpeq)
  have hvOf_surj : ∀ i ∈ V2 c.P, ∃ u : Fin 18, vOf u = i := by
    have himg : univ.image vOf = V2 c.P := by
      apply eq_of_subset_of_card_le
      · intro i hi; obtain ⟨u, _, rfl⟩ := mem_image.mp hi; exact hvOf_V2 u
      · rw [card_image_of_injective _ hvOf_inj, card_univ, Fintype.card_fin, c.hV2]
    intro i hi
    obtain ⟨u, _, hu⟩ := mem_image.mp (himg.symm ▸ hi)
    exact ⟨u, hu⟩
  let x := edgeVal c.G vOf edges
  refine ⟨x, ?_⟩
  have hedges_nodup : edges.Nodup := buildEdges_nodup v2
  have hedges_prop : ∀ eid < edges.length,
      let e := edges.getD eid (0, 0)
      e.1 < e.2 ∧ e.2 < 18 ∧ pairDisj (v2.getD e.1 (0, 0)) (v2.getD e.2 (0, 0)) = true :=
    fun eid heid => (buildEdges_mem v2).mp (getD_mem_of_lt heid (0, 0))
  have hx_iff : ∀ eid < edges.length, ∀ u v : Fin 18,
      edges.getD eid (0, 0) = (u.val, v.val) → (x eid = true ↔ c.G.Adj (vOf u) (vOf v)) := by
    intro eid heid u v heq
    simp only [x, edgeVal, heid, ↓reduceIte, heq, u.isLt, v.isLt, ↓reduceDIte, decide_eq_true_eq]
  -- Key lemma: countSat on buildInc edges u equals dV2 (vOf u)
  have hinc_eq : ∀ u : Fin 18,
      countSat x ((buildInc edges u.val).map (fun e => (e, true))) = dV2 c.G c.P (vOf u) := by
    intro u
    obtain ⟨hnd, hmem⟩ := buildIncGo_spec u.val 0 edges
    have hlt256 : ∀ e ∈ buildInc edges u.val, e < 256 := fun e he => by
      have := (hmem e).mp he; omega
    rw [countSat_map_true x _ hlt256]
    let L := (buildInc edges u.val).filter (fun e => x e == true)
    have hLnd : L.Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hLnd]
    unfold dV2
    apply Finset.card_bij (fun eid heid =>
      let e := edges.getD eid (0, 0)
      let other := if e.1 = u.val then e.2 else e.1
      if h : other < 18 then vOf ⟨other, h⟩ else vOf u)
    · intro eid heid
      rw [List.mem_toFinset] at heid
      obtain ⟨hinc, hxe⟩ := List.mem_filter.mp heid
      have hxe' : x eid = true := by simpa using hxe
      have hspec := (hmem eid).mp hinc
      have heid_lt : eid < edges.length := by omega
      have hprop := hedges_prop eid heid_lt
      simp only [Nat.sub_zero] at hspec
      rcases hspec.2.2 with h1 | h2
      · have hlt2 : (edges.getD eid (0, 0)).2 < 18 := hprop.2.1
        have hadj : c.G.Adj (vOf u) (vOf ⟨(edges.getD eid (0, 0)).2, hlt2⟩) := by
          have heq : edges.getD eid (0, 0) = (u.val, (edges.getD eid (0, 0)).2) := Prod.ext h1 rfl
          exact (hx_iff eid heid_lt u ⟨_, hlt2⟩ heq).mp hxe'
        simp only [h1, ↓reduceIte, hlt2, ↓reduceDIte]
        exact mem_filter.mpr ⟨hvOf_V2 _, hadj⟩
      · have hne : (edges.getD eid (0, 0)).1 ≠ u.val := by omega
        have hlt1 : (edges.getD eid (0, 0)).1 < 18 := by omega
        have hadj : c.G.Adj (vOf ⟨(edges.getD eid (0, 0)).1, hlt1⟩) (vOf u) := by
          have heq : edges.getD eid (0, 0) = ((edges.getD eid (0, 0)).1, u.val) := Prod.ext rfl h2
          exact (hx_iff eid heid_lt ⟨_, hlt1⟩ u heq).mp hxe'
        simp only [hne, ↓reduceIte, hlt1, ↓reduceDIte]
        exact mem_filter.mpr ⟨hvOf_V2 _, hadj.symm⟩
    · intro eid1 heid1 eid2 heid2 heq
      rw [List.mem_toFinset] at heid1 heid2
      have hs1 := (hmem eid1).mp (List.mem_filter.mp heid1).1
      have hs2 := (hmem eid2).mp (List.mem_filter.mp heid2).1
      have hlt1 : eid1 < edges.length := by omega
      have hlt2 : eid2 < edges.length := by omega
      have hp1 := hedges_prop eid1 hlt1
      have hp2 := hedges_prop eid2 hlt2
      simp only [Nat.sub_zero] at hs1 hs2
      have hoth1 : (if (edges.getD eid1 (0, 0)).1 = u.val then (edges.getD eid1 (0, 0)).2 else (edges.getD eid1 (0, 0)).1) < 18 := by
        split_ifs <;> omega
      have hoth2 : (if (edges.getD eid2 (0, 0)).1 = u.val then (edges.getD eid2 (0, 0)).2 else (edges.getD eid2 (0, 0)).1) < 18 := by
        split_ifs <;> omega
      simp only [hoth1, hoth2, ↓reduceDIte] at heq
      have hval := congrArg Fin.val (hvOf_inj heq)
      have he_eq : edges.getD eid1 (0, 0) = edges.getD eid2 (0, 0) := by
        rcases hs1.2.2 with h1a | h1b <;> rcases hs2.2.2 with h2a | h2b
        · simp only [h1a, h2a, ↓reduceIte] at hval; exact Prod.ext (by omega) hval
        · have hne2 : (edges.getD eid2 (0, 0)).1 ≠ u.val := by omega
          simp only [h1a, hne2, ↓reduceIte] at hval; omega
        · have hne1 : (edges.getD eid1 (0, 0)).1 ≠ u.val := by omega
          simp only [hne1, h2a, ↓reduceIte] at hval; omega
        · have hne1 : (edges.getD eid1 (0, 0)).1 ≠ u.val := by omega
          have hne2 : (edges.getD eid2 (0, 0)).1 ≠ u.val := by omega
          simp only [hne1, hne2, ↓reduceIte] at hval; exact Prod.ext hval (by omega)
      exact getD_inj_of_nodup hedges_nodup hlt1 hlt2 (0, 0) he_eq
    · intro j hj
      obtain ⟨hjV2, hadj⟩ := mem_filter.mp hj
      obtain ⟨w, rfl⟩ := hvOf_surj j hjV2
      have huw_ne : u ≠ w := fun h => c.G.loopless.irrefl _ (h ▸ hadj)
      have hdjP : Disjoint (pairToFinset7 (v2.getD u.val (0, 0))) (pairToFinset7 (v2.getD w.val (0, 0))) := by
        rw [← hvOf_P u, ← hvOf_P w]; exact c.hDisj _ _ hadj
      have hdu := hv2_sub _ (getD_mem_of_lt (by omega : u.val < v2.length) (0, 0))
      have hdw := hv2_sub _ (getD_mem_of_lt (by omega : w.val < v2.length) (0, 0))
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw_ne) with hlt | hgt
      · have hmemE : (u.val, w.val) ∈ edges :=
          (buildEdges_mem v2).mpr ⟨hlt, w.isLt, (pairDisj_iff hdu hdw).mpr hdjP⟩
        obtain ⟨eid, heid_lt, heid_eq⟩ := List.mem_iff_getElem.mp hmemE
        have hget : edges.getD eid (0, 0) = (u.val, w.val) := by rw [getD_eq_getElem heid_lt, heid_eq]
        refine ⟨eid, ?_, ?_⟩
        · rw [List.mem_toFinset, List.mem_filter]
          refine ⟨(hmem eid).mpr ⟨Nat.zero_le _, by omega, Or.inl (by rw [Nat.sub_zero, hget])⟩, ?_⟩
          simp [(hx_iff eid heid_lt u w hget).mpr hadj]
        · rw [hget]; simp [w.isLt]
      · have hmemE : (w.val, u.val) ∈ edges :=
          (buildEdges_mem v2).mpr ⟨hgt, u.isLt, (pairDisj_iff hdw hdu).mpr hdjP.symm⟩
        obtain ⟨eid, heid_lt, heid_eq⟩ := List.mem_iff_getElem.mp hmemE
        have hget : edges.getD eid (0, 0) = (w.val, u.val) := by rw [getD_eq_getElem heid_lt, heid_eq]
        refine ⟨eid, ?_, ?_⟩
        · rw [List.mem_toFinset, List.mem_filter]
          refine ⟨(hmem eid).mpr ⟨Nat.zero_le _, by omega, Or.inr (by rw [Nat.sub_zero, hget])⟩, ?_⟩
          simp [(hx_iff eid heid_lt w u hget).mpr hadj.symm]
        · have hne : w.val ≠ u.val := by omega
          rw [hget]; simp [hne, w.isLt]
  -- Now verify each of the 4 constraint groups in buildConstraints!
  intro con hcon
  unfold buildConstraints at hcon
  dsimp only at hcon
  rw [show buildV2 miss = v2 from rfl, show buildEdges v2 = edges from rfl] at hcon
  rw [List.mem_append, List.mem_append, List.mem_append] at hcon
  rcases hcon with ((hFour | hTriC) | hDegC) | hCapC
  · -- Group 1: fourCs
    rw [List.mem_flatMap] at hFour
    obtain ⟨S, hSmem, hconS⟩ := hFour
    obtain ⟨_, _, hSlt, hScard⟩ := allFours_spec S hSmem
    set Sfs := listToFinset7 S
    have hSfs4 : Sfs ∈ fourSets := mem_powersetCard.mpr ⟨subset_univ _, hScard⟩
    set inS := (List.range 18).filter fun i =>
      let p := v2.getD i (0, 0); S.contains p.1 && S.contains p.2
    set qcnt := (if px.all (fun t => S.contains t) then 1 else 0) +
                (if py.all (fun t => S.contains t) then 1 else 0)
    set req := inS.length + qcnt - 4
    set disj := (List.range edges.length).filter fun eid =>
      let e := edges.getD eid (0, 0); inS.contains e.1 && inS.contains e.2
    have hinS_iff : ∀ u : Fin 18, u.val ∈ inS ↔ c.P (vOf u) ⊆ Sfs := by
      intro u
      have hp := hv2_sub _ (getD_mem_of_lt (by omega : u.val < v2.length) (0, 0))
      simp only [inS, List.mem_filter, List.mem_range, u.isLt, true_and, Bool.and_eq_true]
      rw [hvOf_P u, pairToFinset7, insert_subset_iff, singleton_subset_iff,
        mem_listToFinset7 hSlt (by omega), mem_listToFinset7 hSlt (by omega)]
    have hqsub : ∀ (l : List Nat), (∀ t ∈ l, t < 7) →
        (l.all (fun t => S.contains t) = true ↔ listToFinset7 l ⊆ Sfs) := by
      intro l hl
      simp only [List.all_eq_true, Finset.subset_iff]
      constructor
      · intro h a ha
        simp only [listToFinset7, List.mem_toFinset, List.mem_map] at ha
        obtain ⟨t, ht, rfl⟩ := ha
        exact (mem_listToFinset7 hSlt (hl t ht)).mpr (h t ht)
      · intro h t ht
        exact (mem_listToFinset7 hSlt (hl t ht)).mp (h (by
          simp only [listToFinset7, List.mem_toFinset, List.mem_map]; exact ⟨t, ht, rfl⟩))
    have hU4_card : (U4 c.P Sfs).card = inS.length + qcnt := by
      have hd : Disjoint (U4 c.P Sfs ∩ V2 c.P) (U4 c.P Sfs ∩ Vplus c.P) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (mem_filter.mp (mem_inter.mp h2).2).2 (mem_filter.mp (mem_inter.mp h1).2).2
      have hu : (U4 c.P Sfs ∩ V2 c.P) ∪ (U4 c.P Sfs ∩ Vplus c.P) = U4 c.P Sfs := by
        ext i; simp only [mem_union, mem_inter, V2, Vplus, mem_filter, mem_univ, true_and]
        by_cases h : (c.P i).card = 2 <;> simp [h]
      rw [← hu, card_union_of_disjoint hd]
      have h1 : (U4 c.P Sfs ∩ V2 c.P).card = inS.length := by
        have hnd : inS.Nodup := List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        symm
        apply Finset.card_bij (fun i hi => if h : i < 18 then vOf ⟨i, h⟩ else vOf ⟨0, by omega⟩)
        · intro i hi
          rw [List.mem_toFinset] at hi
          have hlt : i < 18 := List.mem_range.mp (List.mem_filter.mp hi).1
          simp only [hlt, ↓reduceDIte]
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hinS_iff ⟨i, hlt⟩).mp hi⟩, hvOf_V2 _⟩
        · intro i1 h1 i2 h2 heq
          rw [List.mem_toFinset] at h1 h2
          have hlt1 : i1 < 18 := List.mem_range.mp (List.mem_filter.mp h1).1
          have hlt2 : i2 < 18 := List.mem_range.mp (List.mem_filter.mp h2).1
          simp only [hlt1, hlt2, ↓reduceDIte] at heq
          exact congrArg Fin.val (hvOf_inj heq)
        · intro v hv
          obtain ⟨hvU, hvV2⟩ := mem_inter.mp hv
          obtain ⟨u, rfl⟩ := hvOf_surj v hvV2
          refine ⟨u.val, ?_, by simp [u.isLt]⟩
          rw [List.mem_toFinset]
          exact (hinS_iff u).mpr (mem_filter.mp hvU).2
      have h2 : (U4 c.P Sfs ∩ Vplus c.P).card = qcnt := by
        have hzn : ¬ (c.P c.z ⊆ Sfs) := by
          intro hsub
          have hle := card_le_card hsub
          have hz5 : (c.P c.z).card = 5 := by rw [c.hPz]; decide
          omega
        have hset : U4 c.P Sfs ∩ Vplus c.P =
            ({c.x, c.y} : Finset (Fin 21)).filter (fun i => c.P i ⊆ Sfs) := by
          ext i
          simp only [mem_inter, U4, mem_filter, mem_univ, true_and, c.hVp, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hsub, rfl | rfl | rfl⟩
            · exact ⟨Or.inl rfl, hsub⟩
            · exact ⟨Or.inr rfl, hsub⟩
            · exact absurd hsub hzn
          · rintro ⟨rfl | rfl, hsub⟩
            · exact ⟨hsub, Or.inl rfl⟩
            · exact ⟨hsub, Or.inr (Or.inl rfl)⟩
        rw [hset, card_filter, sum_pair c.hxy, c.hPx, c.hPy]
        dsimp only [qcnt]
        have hxiff := hqsub px hpx
        have hyiff := hqsub py hpy
        by_cases hx1 : px.all (fun t => S.contains t) = true <;>
          by_cases hy1 : py.all (fun t => S.contains t) = true
        · rw [if_pos (hxiff.mp hx1), if_pos (hyiff.mp hy1), if_pos hx1, if_pos hy1]
        · have hy2 : ¬ listToFinset7 py ⊆ Sfs := fun h => hy1 (hyiff.mpr h)
          rw [if_pos (hxiff.mp hx1), if_neg hy2, if_pos hx1, if_neg hy1]
        · have hx2 : ¬ listToFinset7 px ⊆ Sfs := fun h => hx1 (hxiff.mpr h)
          rw [if_neg hx2, if_pos (hyiff.mp hy1), if_neg hx1, if_pos hy1]
        · have hx2 : ¬ listToFinset7 px ⊆ Sfs := fun h => hx1 (hxiff.mpr h)
          have hy2 : ¬ listToFinset7 py ⊆ Sfs := fun h => hy1 (hyiff.mpr h)
          rw [if_neg hx2, if_neg hy2, if_neg hx1, if_neg hy1]
      rw [h1, h2]
    -- Show 2 * countSat x (disj.map (·, true)) = (M4 c.G c.P Sfs).card
    have hdisj_lt : ∀ e ∈ disj, e < 256 := fun e he => by
      have : e < edges.length := List.mem_range.mp (List.mem_filter.mp he).1
      omega
    have hM4_eq : 2 * countSat x (disj.map (fun e => (e, true))) = (M4 c.G c.P Sfs).card := by
      rw [countSat_map_true x disj hdisj_lt]
      let Etrue := disj.filter (fun eid => x eid == true)
      have hEnd : Etrue.Nodup := (List.nodup_range.filter _).filter _
      rw [← List.toFinset_card_of_nodup hEnd]
      -- Split M4 into endpoints with smaller vs larger vOf-index!
      have hM4_sub_V2 : ∀ i ∈ M4 c.G c.P Sfs, i ∈ V2 c.P := by
        intro i hi
        obtain ⟨hiU, j, hjU, hadj⟩ := mem_filter.mp hi
        have hu := card_le_card (union_subset (mem_filter.mp hiU).2 (mem_filter.mp hjU).2)
        rw [card_union_of_disjoint (c.hDisj i j hadj), hScard] at hu
        have := c.hCard i; have := c.hCard j
        exact mem_filter.mpr ⟨mem_univ i, by omega⟩
      have huniq : ∀ i j₁ j₂, i ∈ U4 c.P Sfs → j₁ ∈ U4 c.P Sfs → j₂ ∈ U4 c.P Sfs →
          c.G.Adj i j₁ → c.G.Adj i j₂ → j₁ = j₂ := by
        intro i j₁ j₂ hi hj₁ hj₂ ha₁ ha₂
        have hstep := fun j (hj : j ∈ U4 c.P Sfs) (ha : c.G.Adj i j) => by
          have hd := c.hDisj i j ha
          have hu := union_subset (mem_filter.mp hi).2 (mem_filter.mp hj).2
          have hc := card_le_card hu
          rw [card_union_of_disjoint hd, hScard] at hc
          have := c.hCard i; have := c.hCard j
          have hi2 : (c.P i).card = 2 := by omega
          have hj2 : (c.P j).card = 2 := by omega
          have heq := eq_of_subset_of_card_le hu (by rw [card_union_of_disjoint hd, hi2, hj2, hScard])
          have hs : c.P j = Sfs \ c.P i := by
            rw [← heq]; ext a; simp only [mem_sdiff, mem_union]
            exact ⟨fun h => ⟨Or.inr h, fun hi' => Finset.disjoint_left.mp hd hi' h⟩,
              fun ⟨h, hna⟩ => h.resolve_left hna⟩
          exact (⟨hj2, hs⟩ : (c.P j).card = 2 ∧ c.P j = Sfs \ c.P i)
        have h1 := hstep j₁ hj₁ ha₁
        have h2 := hstep j₂ hj₂ ha₂
        exact c.hInj h1.1 h2.1 (h1.2.trans h2.2.symm)
      let f1 : Nat → Fin 21 := fun eid =>
        let e := edges.getD eid (0, 0)
        if h : e.1 < 18 then vOf ⟨e.1, h⟩ else vOf ⟨0, by omega⟩
      let f2 : Nat → Fin 21 := fun eid =>
        let e := edges.getD eid (0, 0)
        if h : e.2 < 18 then vOf ⟨e.2, h⟩ else vOf ⟨0, by omega⟩
      let M1 := Etrue.toFinset.image f1
      let M2 := Etrue.toFinset.image f2
      have hM1_card : M1.card = Etrue.toFinset.card := by
        apply card_image_of_injOn
        intro e1 he1 e2 he2 heq
        have he1' : e1 ∈ Etrue := List.mem_toFinset.mp he1
        have he2' : e2 ∈ Etrue := List.mem_toFinset.mp he2
        obtain ⟨hd1, hx1⟩ := List.mem_filter.mp he1'
        obtain ⟨hd2, hx2⟩ := List.mem_filter.mp he2'
        have hlt1 : e1 < edges.length := List.mem_range.mp (List.mem_filter.mp hd1).1
        have hlt2 : e2 < edges.length := List.mem_range.mp (List.mem_filter.mp hd2).1
        have hp1 := hedges_prop e1 hlt1
        have hp2 := hedges_prop e2 hlt2
        have hl1 : (edges.getD e1 (0, 0)).1 < 18 := by omega
        have hl2 : (edges.getD e2 (0, 0)).1 < 18 := by omega
        have h1eq : (edges.getD e1 (0, 0)).1 = (edges.getD e2 (0, 0)).1 := by
          simp only [f1, hl1, hl2, ↓reduceDIte] at heq
          exact congrArg Fin.val (hvOf_inj heq)
        have hm1 : (edges.getD e1 (0, 0)).1 ∈ inS ∧ (edges.getD e1 (0, 0)).2 ∈ inS := by
          have := (List.mem_filter.mp hd1).2; simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this; exact this
        have hm2 : (edges.getD e2 (0, 0)).1 ∈ inS ∧ (edges.getD e2 (0, 0)).2 ∈ inS := by
          have := (List.mem_filter.mp hd2).2; simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this; exact this
        have ha1 : c.G.Adj (vOf ⟨_, hl1⟩) (vOf ⟨_, hp1.2.1⟩) :=
          (hx_iff e1 hlt1 ⟨_, hl1⟩ ⟨_, hp1.2.1⟩ (Prod.ext rfl rfl)).mp (by simpa using hx1)
        have ha2 : c.G.Adj (vOf ⟨_, hl2⟩) (vOf ⟨_, hp2.2.1⟩) :=
          (hx_iff e2 hlt2 ⟨_, hl2⟩ ⟨_, hp2.2.1⟩ (Prod.ext rfl rfl)).mp (by simpa using hx2)
        have hveq1 : vOf ⟨_, hl1⟩ = vOf ⟨_, hl2⟩ := congrArg vOf (Fin.ext h1eq)
        have hj := huniq (vOf ⟨_, hl1⟩) (vOf ⟨_, hp1.2.1⟩) (vOf ⟨_, hp2.2.1⟩)
          (mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm1.1⟩)
          (mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm1.2⟩)
          (mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm2.2⟩)
          ha1 (hveq1 ▸ ha2)
        have h2eq : (edges.getD e1 (0, 0)).2 = (edges.getD e2 (0, 0)).2 := congrArg Fin.val (hvOf_inj hj)
        exact getD_inj_of_nodup hedges_nodup hlt1 hlt2 (0, 0) (Prod.ext h1eq h2eq)
      have hM2_card : M2.card = Etrue.toFinset.card := by
        apply card_image_of_injOn
        intro e1 he1 e2 he2 heq
        have he1' : e1 ∈ Etrue := List.mem_toFinset.mp he1
        have he2' : e2 ∈ Etrue := List.mem_toFinset.mp he2
        obtain ⟨hd1, hx1⟩ := List.mem_filter.mp he1'
        obtain ⟨hd2, hx2⟩ := List.mem_filter.mp he2'
        have hlt1 : e1 < edges.length := List.mem_range.mp (List.mem_filter.mp hd1).1
        have hlt2 : e2 < edges.length := List.mem_range.mp (List.mem_filter.mp hd2).1
        have hp1 := hedges_prop e1 hlt1
        have hp2 := hedges_prop e2 hlt2
        have hl1 : (edges.getD e1 (0, 0)).1 < 18 := by omega
        have hl2 : (edges.getD e2 (0, 0)).1 < 18 := by omega
        have h2eq : (edges.getD e1 (0, 0)).2 = (edges.getD e2 (0, 0)).2 := by
          simp only [f2, hp1.2.1, hp2.2.1, ↓reduceDIte] at heq
          exact congrArg Fin.val (hvOf_inj heq)
        have hm1 : (edges.getD e1 (0, 0)).1 ∈ inS ∧ (edges.getD e1 (0, 0)).2 ∈ inS := by
          have := (List.mem_filter.mp hd1).2; simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this; exact this
        have hm2 : (edges.getD e2 (0, 0)).1 ∈ inS ∧ (edges.getD e2 (0, 0)).2 ∈ inS := by
          have := (List.mem_filter.mp hd2).2; simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this; exact this
        have ha1 : c.G.Adj (vOf ⟨_, hp1.2.1⟩) (vOf ⟨_, hl1⟩) :=
          ((hx_iff e1 hlt1 ⟨_, hl1⟩ ⟨_, hp1.2.1⟩ (Prod.ext rfl rfl)).mp (by simpa using hx1)).symm
        have ha2 : c.G.Adj (vOf ⟨_, hp2.2.1⟩) (vOf ⟨_, hl2⟩) :=
          ((hx_iff e2 hlt2 ⟨_, hl2⟩ ⟨_, hp2.2.1⟩ (Prod.ext rfl rfl)).mp (by simpa using hx2)).symm
        have hveq2 : vOf ⟨_, hp1.2.1⟩ = vOf ⟨_, hp2.2.1⟩ := congrArg vOf (Fin.ext h2eq)
        have hj := huniq (vOf ⟨_, hp1.2.1⟩) (vOf ⟨_, hl1⟩) (vOf ⟨_, hl2⟩)
          (mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm1.2⟩)
          (mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm1.1⟩)
          (mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm2.1⟩)
          ha1 (hveq2 ▸ ha2)
        have h1eq : (edges.getD e1 (0, 0)).1 = (edges.getD e2 (0, 0)).1 := congrArg Fin.val (hvOf_inj hj)
        exact getD_inj_of_nodup hedges_nodup hlt1 hlt2 (0, 0) (Prod.ext h1eq h2eq)
      have hM_disj : Disjoint M1 M2 := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨e1, he1, rfl⟩ := mem_image.mp hv1
        obtain ⟨e2, he2, heq⟩ := mem_image.mp hv2
        rw [List.mem_toFinset] at he1 he2
        obtain ⟨hd1, hx1⟩ := List.mem_filter.mp he1
        obtain ⟨hd2, hx2⟩ := List.mem_filter.mp he2
        have hlt1 : e1 < edges.length := List.mem_range.mp (List.mem_filter.mp hd1).1
        have hlt2 : e2 < edges.length := List.mem_range.mp (List.mem_filter.mp hd2).1
        have hp1 := hedges_prop e1 hlt1
        have hp2 := hedges_prop e2 hlt2
        have hl1 : (edges.getD e1 (0, 0)).1 < 18 := by omega
        have hl2 : (edges.getD e2 (0, 0)).1 < 18 := by omega
        have h12 : (edges.getD e2 (0, 0)).2 = (edges.getD e1 (0, 0)).1 := by
          simp only [f1, f2, hl1, hp2.2.1, ↓reduceDIte] at heq
          exact congrArg Fin.val (hvOf_inj heq)
        have hm1 : (edges.getD e1 (0, 0)).1 ∈ inS ∧ (edges.getD e1 (0, 0)).2 ∈ inS := by
          have := (List.mem_filter.mp hd1).2; simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this; exact this
        have hm2 : (edges.getD e2 (0, 0)).1 ∈ inS ∧ (edges.getD e2 (0, 0)).2 ∈ inS := by
          have := (List.mem_filter.mp hd2).2; simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this; exact this
        have ha1 : c.G.Adj (vOf ⟨_, hl1⟩) (vOf ⟨_, hp1.2.1⟩) :=
          (hx_iff e1 hlt1 ⟨_, hl1⟩ ⟨_, hp1.2.1⟩ (Prod.ext rfl rfl)).mp (by simpa using hx1)
        have ha2 : c.G.Adj (vOf ⟨_, hp2.2.1⟩) (vOf ⟨_, hl2⟩) :=
          ((hx_iff e2 hlt2 ⟨_, hl2⟩ ⟨_, hp2.2.1⟩ (Prod.ext rfl rfl)).mp (by simpa using hx2)).symm
        have hveq : vOf ⟨_, hp2.2.1⟩ = vOf ⟨_, hl1⟩ := congrArg vOf (Fin.ext h12)
        have hj := huniq (vOf ⟨_, hl1⟩) (vOf ⟨_, hp1.2.1⟩) (vOf ⟨_, hl2⟩)
          (mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm1.1⟩)
          (mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm1.2⟩)
          (mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm2.1⟩)
          ha1 (hveq ▸ ha2)
        have hother : (edges.getD e1 (0, 0)).2 = (edges.getD e2 (0, 0)).1 :=
          congrArg Fin.val (hvOf_inj hj)
        omega
      have hM_union : M1 ∪ M2 = M4 c.G c.P Sfs := by
        ext v
        simp only [mem_union, M1, M2, mem_image, List.mem_toFinset]
        constructor
        · rintro (⟨eid, heid, rfl⟩ | ⟨eid, heid, rfl⟩)
          · obtain ⟨hd, hx1⟩ := List.mem_filter.mp heid
            have hlt : eid < edges.length := List.mem_range.mp (List.mem_filter.mp hd).1
            have hp := hedges_prop eid hlt
            have hl : (edges.getD eid (0, 0)).1 < 18 := by omega
            have hm : (edges.getD eid (0, 0)).1 ∈ inS ∧ (edges.getD eid (0, 0)).2 ∈ inS := by
              have := (List.mem_filter.mp hd).2; simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this; exact this
            have ha := (hx_iff eid hlt ⟨_, hl⟩ ⟨_, hp.2.1⟩ (Prod.ext rfl rfl)).mp (by simpa using hx1)
            simp only [f1, hl, ↓reduceDIte]
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm.1⟩,
              vOf ⟨_, hp.2.1⟩, mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm.2⟩, ha⟩
          · obtain ⟨hd, hx1⟩ := List.mem_filter.mp heid
            have hlt : eid < edges.length := List.mem_range.mp (List.mem_filter.mp hd).1
            have hp := hedges_prop eid hlt
            have hl : (edges.getD eid (0, 0)).1 < 18 := by omega
            have hm : (edges.getD eid (0, 0)).1 ∈ inS ∧ (edges.getD eid (0, 0)).2 ∈ inS := by
              have := (List.mem_filter.mp hd).2; simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this; exact this
            have ha := (hx_iff eid hlt ⟨_, hl⟩ ⟨_, hp.2.1⟩ (Prod.ext rfl rfl)).mp (by simpa using hx1)
            simp only [f2, hp.2.1, ↓reduceDIte]
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm.2⟩,
              vOf ⟨_, hl⟩, mem_filter.mpr ⟨mem_univ _, (hinS_iff _).mp hm.1⟩, ha.symm⟩
        · intro hvM
          have hvV2 := hM4_sub_V2 v hvM
          obtain ⟨hvU, w, hwU, hadj⟩ := mem_filter.mp hvM
          have hwM : w ∈ M4 c.G c.P Sfs := mem_filter.mpr ⟨hwU, v, hvU, hadj.symm⟩
          have hwV2 := hM4_sub_V2 w hwM
          obtain ⟨u1, rfl⟩ := hvOf_surj v hvV2
          obtain ⟨u2, rfl⟩ := hvOf_surj w hwV2
          have hu1S : u1.val ∈ inS := (hinS_iff u1).mpr (mem_filter.mp hvU).2
          have hu2S : u2.val ∈ inS := (hinS_iff u2).mpr (mem_filter.mp hwU).2
          have hdjP : Disjoint (pairToFinset7 (v2.getD u1.val (0, 0))) (pairToFinset7 (v2.getD u2.val (0, 0))) := by
            rw [← hvOf_P u1, ← hvOf_P u2]; exact c.hDisj _ _ hadj
          have hdu1 := hv2_sub _ (getD_mem_of_lt (by omega : u1.val < v2.length) (0, 0))
          have hdu2 := hv2_sub _ (getD_mem_of_lt (by omega : u2.val < v2.length) (0, 0))
          have hne : u1 ≠ u2 := fun h => c.G.loopless.irrefl _ (h ▸ hadj)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · left
            have hmemE : (u1.val, u2.val) ∈ edges :=
              (buildEdges_mem v2).mpr ⟨hlt, u2.isLt, (pairDisj_iff hdu1 hdu2).mpr hdjP⟩
            obtain ⟨eid, heid_lt, heid_eq⟩ := List.mem_iff_getElem.mp hmemE
            have hget : edges.getD eid (0, 0) = (u1.val, u2.val) := by rw [getD_eq_getElem heid_lt, heid_eq]
            refine ⟨eid, ?_, by dsimp only [f1]; rw [hget]; simp [u1.isLt]⟩
            rw [List.mem_filter]
            refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr heid_lt, ?_⟩, ?_⟩
            · rw [hget]; simp [hu1S, hu2S]
            · simp [(hx_iff eid heid_lt u1 u2 hget).mpr hadj]
          · right
            have hmemE : (u2.val, u1.val) ∈ edges :=
              (buildEdges_mem v2).mpr ⟨hgt, u1.isLt, (pairDisj_iff hdu2 hdu1).mpr hdjP.symm⟩
            obtain ⟨eid, heid_lt, heid_eq⟩ := List.mem_iff_getElem.mp hmemE
            have hget : edges.getD eid (0, 0) = (u2.val, u1.val) := by rw [getD_eq_getElem heid_lt, heid_eq]
            refine ⟨eid, ?_, by dsimp only [f2]; rw [hget]; simp [u1.isLt]⟩
            rw [List.mem_filter]
            refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr heid_lt, ?_⟩, ?_⟩
            · rw [hget]; simp [hu1S, hu2S]
            · simp [(hx_iff eid heid_lt u2 u1 hget).mpr hadj.symm]
      rw [← hM_union, card_union_of_disjoint hM_disj, hM1_card, hM2_card]; omega
    have hcnt_eq : countSat x (disj.map (fun e => (e, true))) = req := by
      have h4eq := c.hFourEq Sfs hSfs4
      rw [hU4_card, ← hM4_eq] at h4eq
      omega
    rw [List.mem_append] at hconS
    rcases hconS with hc1 | hc2
    · split_ifs at hc1 with hlt
      · rw [List.mem_singleton] at hc1; subst hc1
        unfold satConstraint; dsimp only; omega
      · simp at hc1
    · split_ifs at hc2 with hpos
      · rw [List.mem_singleton] at hc2; subst hc2
        unfold satConstraint; dsimp only
        have hsum := countSat_map_false_add_true x disj
        omega
      · simp at hc2
  · -- Group 2: triCs
    rw [List.mem_flatMap] at hTriC
    obtain ⟨u, hu, h1⟩ := hTriC
    rw [List.mem_range] at hu
    rw [List.mem_flatMap] at h1
    obtain ⟨v, hv, h2⟩ := h1
    have hvlt : v < 18 := List.mem_range.mp (List.mem_filter.mp hv).1
    change con ∈ (match findEdgeAux u v 0 edges with
      | none => []
      | some euv =>
        ((List.range 18).filter (fun w => v < w)).flatMap fun w =>
          match findEdgeAux u w 0 edges, findEdgeAux v w 0 edges with
          | some euw, some evw => [([(euv, true), (euw, true), (evw, true)], 2)]
          | _, _ => []) at h2
    cases hfe1 : findEdgeAux u v 0 edges with
    | none => rw [hfe1] at h2; simp at h2
    | some euv =>
      rw [hfe1] at h2
      rw [List.mem_flatMap] at h2
      obtain ⟨w, hw, h3⟩ := h2
      have hwlt : w < 18 := List.mem_range.mp (List.mem_filter.mp hw).1
      cases hfe2 : findEdgeAux u w 0 edges with
      | none => rw [hfe2] at h3; simp at h3
      | some euw =>
        cases hfe3 : findEdgeAux v w 0 edges with
        | none => rw [hfe2, hfe3] at h3; simp at h3
        | some evw =>
          rw [hfe2, hfe3] at h3
          rw [List.mem_singleton] at h3
          subst h3
          obtain ⟨_, heuv_lt, heuv_eq⟩ := findEdgeAux_some hfe1
          obtain ⟨_, heuw_lt, heuw_eq⟩ := findEdgeAux_some hfe2
          obtain ⟨_, hevw_lt, hevw_eq⟩ := findEdgeAux_some hfe3
          simp only [Nat.zero_add, Nat.sub_zero] at heuv_lt heuv_eq heuw_lt heuw_eq hevw_lt hevw_eq
          unfold satConstraint
          simp only [countSat, Nat.mod_eq_of_lt (by omega : euv < 256),
            Nat.mod_eq_of_lt (by omega : euw < 256), Nat.mod_eq_of_lt (by omega : evw < 256)]
          by_contra hgt
          have h1t : x euv = true := by
            cases h1 : x euv <;> cases h2 : x euw <;> cases h3 : x evw <;> simp_all
          have h2t : x euw = true := by
            cases h1 : x euv <;> cases h2 : x euw <;> cases h3 : x evw <;> simp_all
          have h3t : x evw = true := by
            cases h1 : x euv <;> cases h2 : x euw <;> cases h3 : x evw <;> simp_all
          have ha1 := (hx_iff euv heuv_lt ⟨u, hu⟩ ⟨v, hvlt⟩ heuv_eq).mp h1t
          have ha2 := (hx_iff euw heuw_lt ⟨u, hu⟩ ⟨w, hwlt⟩ heuw_eq).mp h2t
          have ha3 := (hx_iff evw hevw_lt ⟨v, hvlt⟩ ⟨w, hwlt⟩ hevw_eq).mp h3t
          exact c.hTri {vOf ⟨u, hu⟩, vOf ⟨v, hvlt⟩, vOf ⟨w, hwlt⟩}
            (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha1, ha2, ha3⟩)
  · -- Group 3: degCs
    rw [List.mem_flatMap] at hDegC
    obtain ⟨v, hv, hconV⟩ := hDegC
    have hvlt : v < 18 := List.mem_range.mp hv
    let u : Fin 18 := ⟨v, hvlt⟩
    have hcnt := hinc_eq u
    have hvp := hv2_sub _ (getD_mem_of_lt (by omega : v < v2.length) (0, 0))
    have h56 : (v2.getD v (0, 0)).1 = 5 ∧ (v2.getD v (0, 0)).2 = 6 ↔
        c.P (vOf u) = pairToFinset7 (5, 6) := by
      rw [hvOf_P u, pairToFinset7_inj hvp (by omega : 5 < 6 ∧ 6 < 7)]
      exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    have hmem56 : ((v2.getD v (0, 0)).1 = 5 ∨ (v2.getD v (0, 0)).2 = 5 ∨
        (v2.getD v (0, 0)).1 = 6 ∨ (v2.getD v (0, 0)).2 = 6) ↔
        ((5 : Fin 7) ∈ c.P (vOf u) ∨ (6 : Fin 7) ∈ c.P (vOf u)) := by
      rw [hvOf_P u, pairToFinset7]
      simp only [mem_insert, mem_singleton]
      have h5 : (5 : Fin 7) = natToFin7 5 := rfl
      have h6 : (6 : Fin 7) = natToFin7 6 := rfl
      have e51 := natToFin7_inj (a := 5) (b := (v2.getD v (0, 0)).1) (by omega) (by omega)
      have e52 := natToFin7_inj (a := 5) (b := (v2.getD v (0, 0)).2) (by omega) (by omega)
      have e61 := natToFin7_inj (a := 6) (b := (v2.getD v (0, 0)).1) (by omega) (by omega)
      have e62 := natToFin7_inj (a := 6) (b := (v2.getD v (0, 0)).2) (by omega) (by omega)
      rw [h5, h6, e51, e52, e61, e62]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      · rintro ((h | h) | (h | h))
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · exact Or.inr (Or.inr (Or.inr h.symm))
    rw [List.mem_append] at hconV
    rcases hconV with hc1 | hc2
    · rw [List.mem_singleton] at hc1; subst hc1
      unfold satConstraint; dsimp only
      rw [hcnt]
      split_ifs with hw
      · simp only [Bool.and_eq_true, beq_iff_eq] at hw
        rw [c.hDegW (vOf u) (hvOf_V2 u) (h56.mp hw)]
      · have := c.hDegPair (vOf u) (hvOf_V2 u); omega
    · split_ifs at hc2 with h56b hw
      · rw [List.mem_singleton] at hc2; subst hc2
        unfold satConstraint; dsimp only
        have hsum := countSat_map_false_add_true x (buildInc edges v)
        rw [hcnt] at hsum
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        have := c.hDegW (vOf u) (hvOf_V2 u) (h56.mp hw); omega
      · rw [List.mem_singleton] at hc2; subst hc2
        unfold satConstraint; dsimp only
        have hsum := countSat_map_false_add_true x (buildInc edges v)
        rw [hcnt] at hsum
        have hm56 : (5 : Fin 7) ∈ c.P (vOf u) ∨ (6 : Fin 7) ∈ c.P (vOf u) := by
          apply hmem56.mp
          simp only [Bool.or_eq_true, beq_iff_eq] at h56b
          rcases h56b with ((h | h) | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        have hne : c.P (vOf u) ≠ pairToFinset7 (5, 6) := by
          intro heq; apply hw
          have h := h56.mpr heq
          simp only [Bool.and_eq_true, beq_iff_eq]; exact h
        have := c.hDeg56 (vOf u) (hvOf_V2 u) hm56 hne; omega
      · simp at hc2
  · -- Group 4: capOf inMx 2, capOf inMy 2, capOf uxy 4
    set mx := (List.range 7).filter (fun t => !px.contains t)
    set my := (List.range 7).filter (fun t => !py.contains t)
    set inMx := (List.range 18).filter fun i =>
      let p := v2.getD i (0, 0); mx.contains p.1 && mx.contains p.2
    set inMy := (List.range 18).filter fun i =>
      let p := v2.getD i (0, 0); my.contains p.1 && my.contains p.2
    set uxy := (List.range 18).filter fun i => inMx.contains i || inMy.contains i
    -- Helper: for any nodup grp ⊆ List.range 18, countSat = ∑ u ∈ grp, dV2 (vOf u)
    have hgrp_sum : ∀ grp : List Nat, (∀ i ∈ grp, i < 18) → grp.Nodup →
        countSat x (grp.flatMap fun v => (buildInc edges v).map (fun e => (e, true))) =
        ∑ i ∈ grp.toFinset, if h : i < 18 then dV2 c.G c.P (vOf ⟨i, h⟩) else 0 := by
      intro grp hlt hnd
      rw [countSat_flatMap]
      induction grp with
      | nil => simp
      | cons a rest ih =>
        have ha : a < 18 := hlt a List.mem_cons_self
        have hnd' := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          sum_insert (by simp [hnd'.1]),
          ih (fun i hi => hlt i (List.mem_cons_of_mem a hi)) hnd'.2]
        simp only [ha, ↓reduceDIte]
        rw [hinc_eq ⟨a, ha⟩]
    have hnb_in : ∀ (q : Fin 21) (lq : List Nat), (∀ t ∈ lq, t < 7) → c.P q = listToFinset7 lq →
        ∀ u : Fin 18, c.G.Adj q (vOf u) →
          u.val ∈ (List.range 18).filter (fun i =>
            let mq := (List.range 7).filter (fun t => !lq.contains t)
            let p := v2.getD i (0, 0); mq.contains p.1 && mq.contains p.2) := by
      intro q lq hlq hPq u hadj
      have hdj := c.hDisj q (vOf u) hadj
      have hp := hv2_sub _ (getD_mem_of_lt (by omega : u.val < v2.length) (0, 0))
      rw [hPq, hvOf_P u] at hdj
      have hnot1 : ¬ lq.contains (v2.getD u.val (0, 0)).1 = true := fun h =>
        Finset.disjoint_left.mp hdj ((mem_listToFinset7 hlq (by omega)).mpr h) (by simp [pairToFinset7])
      have hnot2 : ¬ lq.contains (v2.getD u.val (0, 0)).2 = true := fun h =>
        Finset.disjoint_left.mp hdj ((mem_listToFinset7 hlq (by omega)).mpr h) (by simp [pairToFinset7])
      simp only [List.mem_filter, List.mem_range, u.isLt, true_and, Bool.and_eq_true,
        List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff]
      exact ⟨⟨by omega, by simpa [List.contains_eq_mem] using hnot1⟩,
        ⟨by omega, by simpa [List.contains_eq_mem] using hnot2⟩⟩
    have hdeg_sum_bound : ∀ (grp : List Nat) (Sqs : Finset (Fin 21)),
        (∀ i ∈ grp, i < 18) → grp.Nodup → Sqs ⊆ Vplus c.P →
        (∀ q ∈ Sqs, ∀ u : Fin 18, c.G.Adj q (vOf u) → u.val ∈ grp) →
        (∑ i ∈ grp.toFinset, if h : i < 18 then dV2 c.G c.P (vOf ⟨i, h⟩) else 0) +
          (∑ q ∈ Sqs, ((V2 c.P).filter (fun j => c.G.Adj q j)).card) ≤ 5 * grp.length := by
      intro grp Sqs hlt hnd hSqs hcov
      have hSqs_eq : ∑ q ∈ Sqs, ((V2 c.P).filter (fun j => c.G.Adj q j)).card =
          ∑ i ∈ grp.toFinset, if h : i < 18 then (Sqs.filter (fun q => c.G.Adj (vOf ⟨i, h⟩) q)).card else 0 := by
        calc
          ∑ q ∈ Sqs, ((V2 c.P).filter (fun j => c.G.Adj q j)).card
            = ∑ q ∈ Sqs, (grp.toFinset.filter (fun i => ∃ h : i < 18, c.G.Adj q (vOf ⟨i, h⟩))).card := by
              apply sum_congr rfl; intro q hq
              apply Finset.card_bij (fun j _ => (Classical.choose (hvOf_surj j (by exact (mem_filter.mp ‹_›).1))).val)
              · intro j hj
                obtain ⟨hjV2, hadj⟩ := mem_filter.mp hj
                have hu := Classical.choose_spec (hvOf_surj j hjV2)
                set u := Classical.choose (hvOf_surj j hjV2)
                rw [mem_filter, List.mem_toFinset]
                exact ⟨hcov q hq u (hu.symm ▸ hadj), u.isLt, hu.symm ▸ hadj⟩
              · intro j1 hj1 j2 hj2 heq
                have hu1 := Classical.choose_spec (hvOf_surj j1 (mem_filter.mp hj1).1)
                have hu2 := Classical.choose_spec (hvOf_surj j2 (mem_filter.mp hj2).1)
                rw [← hu1, ← hu2]; exact congrArg vOf (Fin.ext heq)
              · intro i hi
                obtain ⟨_, hlti, hadj⟩ := mem_filter.mp hi
                refine ⟨vOf ⟨i, hlti⟩, mem_filter.mpr ⟨hvOf_V2 _, hadj⟩, ?_⟩
                have hu := Classical.choose_spec (hvOf_surj (vOf ⟨i, hlti⟩) (hvOf_V2 _))
                exact congrArg Fin.val (hvOf_inj hu)
          _ = ∑ i ∈ grp.toFinset, ∑ q ∈ Sqs, if ∃ h : i < 18, c.G.Adj q (vOf ⟨i, h⟩) then 1 else 0 := by
              simp only [card_filter]; exact sum_comm
          _ = ∑ i ∈ grp.toFinset, if h : i < 18 then (Sqs.filter (fun q => c.G.Adj (vOf ⟨i, h⟩) q)).card else 0 := by
              apply sum_congr rfl; intro i hi
              have hlti : i < 18 := hlt i (List.mem_toFinset.mp hi)
              simp only [hlti, ↓reduceDIte, card_filter]
              apply sum_congr rfl; intro q _
              by_cases h : c.G.Adj q (vOf ⟨i, hlti⟩)
              · simp [h, h.symm]
              · have h' : ¬ c.G.Adj (vOf ⟨i, hlti⟩) q := fun ha => h ha.symm
                simp [h, h']
      rw [hSqs_eq, ← sum_add_distrib]
      calc
        ∑ i ∈ grp.toFinset, ((if h : i < 18 then dV2 c.G c.P (vOf ⟨i, h⟩) else 0) +
            (if h : i < 18 then (Sqs.filter (fun q => c.G.Adj (vOf ⟨i, h⟩) q)).card else 0))
          ≤ ∑ _i ∈ grp.toFinset, 5 := by
            apply sum_le_sum; intro i hi
            have hlti : i < 18 := hlt i (List.mem_toFinset.mp hi)
            simp only [hlti, ↓reduceDIte]
            have hle : (Sqs.filter (fun q => c.G.Adj (vOf ⟨i, hlti⟩) q)).card ≤ dVp c.G c.P (vOf ⟨i, hlti⟩) :=
              card_le_card (filter_subset_filter _ hSqs)
            have h5 := c.hDegPair (vOf ⟨i, hlti⟩) (hvOf_V2 _)
            omega
        _ = 5 * grp.length := by
            rw [sum_const, List.toFinset_card_of_nodup hnd, smul_eq_mul, mul_comm]
    have hdegX : 2 ≤ ((V2 c.P).filter (fun j => c.G.Adj c.x j)).card := c.hDegX
    have hdegY : 2 ≤ ((V2 c.P).filter (fun j => c.G.Adj c.y j)).card := c.hDegY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCapC
    rcases hCapC with rfl | rfl | rfl
    · -- inMx
      unfold satConstraint; dsimp only
      have hlt : ∀ i ∈ inMx, i < 18 := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
      have hnd : inMx.Nodup := List.nodup_range.filter _
      rw [hgrp_sum inMx hlt hnd]
      have hb := hdeg_sum_bound inMx {c.x} hlt hnd
        (by rw [singleton_subset_iff, c.hVp]; simp)
        (fun q hq u hadj => by
          rw [mem_singleton.mp hq] at hadj
          exact hnb_in c.x px hpx c.hPx u hadj)
      rw [sum_singleton] at hb; omega
    · -- inMy
      unfold satConstraint; dsimp only
      have hlt : ∀ i ∈ inMy, i < 18 := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
      have hnd : inMy.Nodup := List.nodup_range.filter _
      rw [hgrp_sum inMy hlt hnd]
      have hb := hdeg_sum_bound inMy {c.y} hlt hnd
        (by rw [singleton_subset_iff, c.hVp]; simp)
        (fun q hq u hadj => by
          rw [mem_singleton.mp hq] at hadj
          exact hnb_in c.y py hpy c.hPy u hadj)
      rw [sum_singleton] at hb; omega
    · -- uxy
      unfold satConstraint; dsimp only
      have hlt : ∀ i ∈ uxy, i < 18 := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
      have hnd : uxy.Nodup := List.nodup_range.filter _
      rw [hgrp_sum uxy hlt hnd]
      have hb := hdeg_sum_bound uxy {c.x, c.y} hlt hnd
        (by intro q hq; rw [c.hVp]; simp only [mem_insert, mem_singleton] at hq ⊢; tauto)
        (fun q hq u hadj => by
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · have h1 := hnb_in c.x px hpx c.hPx u hadj
            simp only [uxy, List.mem_filter, List.mem_range, u.isLt, true_and,
              Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
            exact Or.inl h1
          · have h2 := hnb_in c.y py hpy c.hPy u hadj
            simp only [uxy, List.mem_filter, List.mem_range, u.isLt, true_and,
              Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
            exact Or.inr h2)
      rw [sum_pair c.hxy] at hb; omega


section FourFourFive

variable (P : Fin 21 → Finset (Fin 7))

lemma choose_vals_extra : (7 - 1).choose (4 - 1) = 20 := by decide

lemma all_stars_sat_445 {G : SimpleGraph (Fin 21)}
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (hSum49 : ∑ i : Fin 21, (P i).card = 49) :
    ∀ v : Fin 7, (Star P v).card = 7 := by
  have hsum : ∑ v : Fin 7, (Star P v).card = ∑ _v : Fin 7, 7 := by
    rw [sum_star_eq_sum_card, hSum49]; simp
  have hle : ∀ v ∈ (univ : Finset (Fin 7)), (Star P v).card ≤ 7 := fun v _ =>
    star_card_le_seven P hDisj hHall v
  intro v
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum v (mem_univ v)

lemma sum_U4_through_t (hV2 : (V2 P).card = 18)
    {x y z : Fin 21} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hVp : Vplus P = {x, y, z}) (hx4 : (P x).card = 4) (hy4 : (P y).card = 4) (hz5 : (P z).card = 5)
    (t : Fin 7) (htz : t ∉ P z) :
    ∑ S ∈ fourSets.filter (fun S => t ∈ S), (U4 P S).card =
      6 * ((V2 P).filter (fun i => t ∈ P i)).card +
      ((if t ∈ P x then 1 else 0) + (if t ∈ P y then 1 else 0)) + 72 := by
  have h1 : ∑ S ∈ fourSets.filter (fun S => t ∈ S), (U4 P S).card =
      ∑ i : Fin 21, (fourSets.filter (fun S => insert t (P i) ⊆ S)).card := by
    calc
      ∑ S ∈ fourSets.filter (fun S => t ∈ S), (U4 P S).card
        = ∑ S ∈ fourSets.filter (fun S => t ∈ S), ∑ i : Fin 21, if P i ⊆ S then 1 else 0 := by
          refine sum_congr rfl fun S _ => ?_; rw [U4, card_filter]
      _ = ∑ i : Fin 21, ∑ S ∈ fourSets.filter (fun S => t ∈ S), if P i ⊆ S then 1 else 0 := sum_comm
      _ = ∑ i : Fin 21, (fourSets.filter (fun S => insert t (P i) ⊆ S)).card := by
          refine sum_congr rfl fun i _ => ?_
          rw [← card_filter]
          congr 1; ext S
          simp only [mem_filter, insert_subset_iff]
          tauto
  rw [h1]
  have hd : Disjoint (V2 P) (Vplus P) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hu : V2 P ∪ Vplus P = univ := by
    ext i; simp only [V2, Vplus, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
  rw [← hu, sum_union hd]
  have hleft : ∑ i ∈ V2 P, (fourSets.filter (fun S => insert t (P i) ⊆ S)).card =
      6 * ((V2 P).filter (fun i => t ∈ P i)).card + 72 := by
    have hd2 : Disjoint ((V2 P).filter (fun i => t ∈ P i)) ((V2 P).filter (fun i => t ∉ P i)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hu2 : (V2 P).filter (fun i => t ∈ P i) ∪ (V2 P).filter (fun i => t ∉ P i) = V2 P := by
      ext i; simp only [mem_union, mem_filter]; by_cases h : t ∈ P i <;> simp [h]
    have hcard2 : ((V2 P).filter (fun i => t ∈ P i)).card +
        ((V2 P).filter (fun i => t ∉ P i)).card = 18 := by
      rw [← card_union_of_disjoint hd2, hu2, hV2]
    have ha : ∑ i ∈ (V2 P).filter (fun i => t ∈ P i),
        (fourSets.filter (fun S => insert t (P i) ⊆ S)).card =
        10 * ((V2 P).filter (fun i => t ∈ P i)).card := by
      calc
        _ = ∑ _i ∈ (V2 P).filter (fun i => t ∈ P i), 10 := by
          refine sum_congr rfl fun i hi => ?_
          have h2 : (P i).card = 2 := (mem_filter.mp (mem_filter.mp hi).1).2
          have hmem : t ∈ P i := (mem_filter.mp hi).2
          rw [insert_eq_of_mem hmem, card_fourSets_superset, h2, if_pos (by omega), choose_vals.1]
        _ = 10 * ((V2 P).filter (fun i => t ∈ P i)).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hb : ∑ i ∈ (V2 P).filter (fun i => t ∉ P i),
        (fourSets.filter (fun S => insert t (P i) ⊆ S)).card =
        4 * ((V2 P).filter (fun i => t ∉ P i)).card := by
      calc
        _ = ∑ _i ∈ (V2 P).filter (fun i => t ∉ P i), 4 := by
          refine sum_congr rfl fun i hi => ?_
          have h2 : (P i).card = 2 := (mem_filter.mp (mem_filter.mp hi).1).2
          have hnmem : t ∉ P i := (mem_filter.mp hi).2
          have h3 : (insert t (P i)).card = 3 := by rw [card_insert_of_notMem hnmem, h2]
          rw [card_fourSets_superset, h3, if_pos (by omega), choose_vals.2.1]
        _ = 4 * ((V2 P).filter (fun i => t ∉ P i)).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hleft_raw : ∑ i ∈ (V2 P).filter (fun i => t ∈ P i) ∪ (V2 P).filter (fun i => t ∉ P i),
        (fourSets.filter (fun S => insert t (P i) ⊆ S)).card =
        6 * ((V2 P).filter (fun i => t ∈ P i)).card + 72 := by
      rw [sum_union hd2, ha, hb]; omega
    rw [hu2] at hleft_raw
    exact hleft_raw
  have hright : ∑ i ∈ Vplus P, (fourSets.filter (fun S => insert t (P i) ⊆ S)).card =
      (if t ∈ P x then 1 else 0) + (if t ∈ P y then 1 else 0) := by
    rw [hVp, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
    have hqval : ∀ q : Fin 21, (P q).card = 4 →
        (fourSets.filter (fun S => insert t (P q) ⊆ S)).card = if t ∈ P q then 1 else 0 := by
      intro q hq4
      by_cases htq : t ∈ P q
      · rw [if_pos htq, insert_eq_of_mem htq, card_fourSets_superset, hq4, if_pos (by omega), choose_vals.2.2]
      · have h5 : (insert t (P q)).card = 5 := by rw [card_insert_of_notMem htq, hq4]
        rw [if_neg htq, card_fourSets_superset, h5, if_neg (by omega)]
    have hzval : (fourSets.filter (fun S => insert t (P z) ⊆ S)).card = 0 := by
      have h6 : (insert t (P z)).card = 6 := by rw [card_insert_of_notMem htz, hz5]
      rw [card_fourSets_superset, h6, if_neg (by omega)]
    rw [hqval x hx4, hqval y hy4, hzval]; omega
  rw [hleft, hright]; omega

lemma sum_M4_through_t {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hInj : Set.InjOn P {i | (P i).card = 2}) (t : Fin 7) :
    ∑ S ∈ fourSets.filter (fun S => t ∈ S), (M4 G P S).card =
      2 * ∑ i ∈ (V2 P).filter (fun i => t ∈ P i), dV2 G P i := by
  calc
    ∑ S ∈ fourSets.filter (fun S => t ∈ S), (M4 G P S).card
      = ∑ S ∈ fourSets.filter (fun S => t ∈ S),
          ∑ i ∈ V2 P, ((V2 P).filter (fun j => G.Adj i j ∧ P i ∪ P j = S)).card := by
        refine sum_congr rfl fun S hS => ?_
        exact M4_card_eq_sum P hCard hDisj hInj (mem_powersetCard.mp (mem_filter.mp hS).1).2
    _ = ∑ i ∈ V2 P, ∑ S ∈ fourSets.filter (fun S => t ∈ S),
          ((V2 P).filter (fun j => G.Adj i j ∧ P i ∪ P j = S)).card := sum_comm
    _ = ∑ i ∈ V2 P, ((V2 P).filter (fun j => G.Adj i j ∧ t ∈ P i ∪ P j)).card := by
        refine sum_congr rfl fun i hi => ?_
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        by_cases hadj : G.Adj i j
        · by_cases ht : t ∈ P i ∪ P j
          · have hmem : P i ∪ P j ∈ fourSets.filter (fun S => t ∈ S) := by
              rw [mem_filter, fourSets, mem_powersetCard]
              refine ⟨⟨subset_univ _, ?_⟩, ht⟩
              rw [card_union_of_disjoint (hDisj i j hadj), (mem_filter.mp hi).2, (mem_filter.mp hj).2]
            simp [hadj, ht, hmem]
          · have hnot : P i ∪ P j ∉ fourSets.filter (fun S => t ∈ S) := fun h => ht (mem_filter.mp h).2
            simp [hadj, ht, hnot]
        · simp [hadj]
    _ = (∑ i ∈ V2 P, ((V2 P).filter (fun j => G.Adj i j ∧ t ∈ P i)).card) +
        (∑ i ∈ V2 P, ((V2 P).filter (fun j => G.Adj i j ∧ t ∈ P j)).card) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have hd : Disjoint ((V2 P).filter (fun j => G.Adj i j ∧ t ∈ P i))
            ((V2 P).filter (fun j => G.Adj i j ∧ t ∈ P j)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          exact Finset.disjoint_left.mp (hDisj i j (mem_filter.mp h1).2.1)
            (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
        have hu : (V2 P).filter (fun j => G.Adj i j ∧ t ∈ P i) ∪
            (V2 P).filter (fun j => G.Adj i j ∧ t ∈ P j) =
            (V2 P).filter (fun j => G.Adj i j ∧ t ∈ P i ∪ P j) := by
          ext j; simp only [mem_union, mem_filter]; tauto
        rw [← card_union_of_disjoint hd, hu]
    _ = 2 * ∑ i ∈ (V2 P).filter (fun i => t ∈ P i), dV2 G P i := by
        have hpart1 : ∑ i ∈ V2 P, ((V2 P).filter (fun j => G.Adj i j ∧ t ∈ P i)).card =
            ∑ i ∈ (V2 P).filter (fun i => t ∈ P i), dV2 G P i := by
          rw [sum_filter]
          refine sum_congr rfl fun i _ => ?_
          by_cases ht : t ∈ P i
          · simp [ht, dV2]
          · simp [ht]
        have hpart2 : ∑ i ∈ V2 P, ((V2 P).filter (fun j => G.Adj i j ∧ t ∈ P j)).card =
            ∑ j ∈ (V2 P).filter (fun j => t ∈ P j), dV2 G P j := by
          simp only [card_filter]
          rw [sum_comm, sum_filter]
          refine sum_congr rfl fun j _ => ?_
          by_cases ht : t ∈ P j
          · simp only [ht, and_true, ↓reduceIte, dV2, card_filter]
            refine sum_congr rfl fun i _ => ?_
            by_cases h : G.Adj i j
            · simp [h, h.symm]
            · have h' : ¬ G.Adj j i := fun ha => h ha.symm
              simp [h, h']
          · simp [ht]
        rw [hpart1, hpart2]; omega

/-- Structural characterization of the (4,4,5) case! -/
lemma structural_445 {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hTri : G.CliqueFree 3) (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (hV2 : (V2 P).card = 18) (hInj : Set.InjOn P {i | (P i).card = 2})
    {x y z : Fin 21} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hVp : Vplus P = {x, y, z}) (hx4 : (P x).card = 4) (hy4 : (P y).card = 4) (hz5 : (P z).card = 5) :
    (∀ v : Fin 7, (Star P v).card = 7) ∧
    (∀ S ∈ fourSets, 2 * (U4 P S).card = 8 + (M4 G P S).card) ∧
    2 ≤ dV2 G P x ∧ 2 ≤ dV2 G P y ∧
    ∃ u v : Fin 7, u ≠ v ∧ univ \ P z = {u, v} ∧
      u ∈ P x ∧ v ∈ P x ∧ u ∈ P y ∧ v ∈ P y ∧
      ∃ w ∈ V2 P, P w = {u, v} ∧ dV2 G P w = 4 ∧
        ∀ i ∈ V2 P, (u ∈ P i ∨ v ∈ P i) → i ≠ w → dV2 G P i = 5 := by
  have hSum49 : ∑ i : Fin 21, (P i).card = 49 := by
    rw [sum_P_split P hV2, hVp, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]),
      sum_singleton, hx4, hy4, hz5]
    omega
  have hallSat := all_stars_sat_445 P hDisj hHall hSum49
  have hnoVp : ∀ p ∈ Vplus P, ∀ q ∈ Vplus P, ¬ G.Adj p q := by
    intro p hp q hq hadj
    have hpc : 4 ≤ (P p).card := by
      rw [hVp] at hp
      rcases mem_insert.mp hp with rfl | h1
      · omega
      · rcases mem_insert.mp h1 with rfl | h2; omega; rw [mem_singleton.mp h2]; omega
    have hqc : 4 ≤ (P q).card := by
      rw [hVp] at hq
      rcases mem_insert.mp hq with rfl | h1
      · omega
      · rcases mem_insert.mp h1 with rfl | h2; omega; rw [mem_singleton.mp h2]; omega
    exact no_adj_if_sum_gt_7 P hDisj (by omega) hadj
  have hxVp : x ∈ Vplus P := by rw [hVp]; simp
  have hyVp : y ∈ Vplus P := by rw [hVp]; simp
  have hzVp : z ∈ Vplus P := by rw [hVp]; simp
  have hDegX : 2 ≤ dV2 G P x :=
    quartet_deg_ge_two_of_all_sat P x hx4 (hnoVp x hxVp)
      (fun t ht => saturated_star_has_nbr P hDisj hHall t (hallSat t) x ht)
  have hDegY : 2 ≤ dV2 G P y :=
    quartet_deg_ge_two_of_all_sat P y hy4 (hnoVp y hyVp)
      (fun t ht => saturated_star_has_nbr P hDisj hHall t (hallSat t) y ht)
  have hsdz : (univ \ P z).card = 2 := by
    have hu := sdiff_union_of_subset (subset_univ (P z))
    have hc := card_union_of_disjoint (sdiff_disjoint (s := P z) (t := univ))
    rw [hu, card_univ, Fintype.card_fin, hz5] at hc; omega
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hsdz
  have hu_not : u ∉ P z := (mem_sdiff.mp (by rw [huv_eq]; simp)).2
  have hv_not : v ∉ P z := (mem_sdiff.mp (by rw [huv_eq]; simp)).2
  obtain ⟨w, hwStar, hzw⟩ := saturated_star_has_nbr P hDisj hHall u (hallSat u) z hu_not
  have hwV2 : w ∈ V2 P := by
    by_contra hnot
    have hwVp : w ∈ Vplus P := by
      simp only [V2, Vplus, mem_filter, mem_univ, true_and] at hnot ⊢; exact hnot
    exact hnoVp z hzVp w hwVp hzw
  have hPw : P w = {u, v} := by
    have hsub : P w ⊆ {u, v} := by
      rw [← huv_eq]
      intro t ht
      exact mem_sdiff.mpr ⟨mem_univ t, fun htz => Finset.disjoint_left.mp (hDisj z w hzw) htz ht⟩
    exact eq_of_subset_of_card_le hsub (by rw [(mem_filter.mp hwV2).2, card_pair huv])
  have hDegZ : 1 ≤ dV2 G P z := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwV2, hzw⟩⟩
  have hDsum : ∑ i ∈ V2 P, dVp G P i = dV2 G P x + dV2 G P y + dV2 G P z := by
    rw [sum_dVp_eq_sum_Vplus, hVp, sum_insert (by simp [hxy, hxz]),
      sum_insert (by simp [hyz]), sum_singleton]
    simp only [dV2]; omega
  have ⟨hE84, _⟩ := main_budget P hTri hCard hDisj hHall hV2 hInj
  have hQ2 : ∑ i ∈ Vplus P, qWeight (P i).card = 2 := by
    rw [hVp, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]),
      sum_singleton, hx4, hy4, hz5]; rfl
  rw [hQ2] at hE84
  have h90 := sum_deg_pair_le_90 P hTri hDisj hHall hV2
  have hE_even : ∃ m, ∑ i ∈ V2 P, dV2 G P i = 2 * m := by
    let A := (V2 P ×ˢ V2 P).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
    let B := (V2 P ×ˢ V2 P).filter (fun p => p.2 < p.1 ∧ G.Adj p.1 p.2)
    have hd : Disjoint A B := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have hlt1 := (mem_filter.mp h1).2.1
      have hlt2 := (mem_filter.mp h2).2.1
      exact lt_asymm hlt1 hlt2
    have hcard_eq : A.card = B.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp; simp only [A, B, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
      · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [A, B, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
    have hsum_eq : ∑ i ∈ V2 P, dV2 G P i = (A ∪ B).card := by
      have hu : A ∪ B = (V2 P ×ˢ V2 P).filter (fun p => G.Adj p.1 p.2) := by
        ext ⟨i, j⟩; simp only [A, B, mem_union, mem_filter, mem_product]
        constructor
        · rintro (⟨h, _, ha⟩ | ⟨h, _, ha⟩) <;> exact ⟨h, ha⟩
        · rintro ⟨h, ha⟩
          rcases lt_or_gt_of_ne (G.ne_of_adj ha) with hlt | hgt
          · exact Or.inl ⟨h, hlt, ha⟩
          · exact Or.inr ⟨h, hgt, ha⟩
      rw [hu, card_filter, sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [dV2, card_filter]
    refine ⟨A.card, ?_⟩
    rw [hsum_eq, card_union_of_disjoint hd, hcard_eq]; omega
  obtain ⟨m, hm⟩ := hE_even
  have hE_eq : ∑ i ∈ V2 P, dV2 G P i = 84 := by omega
  have hFourEq : ∀ S ∈ fourSets, 2 * (U4 P S).card = 8 + (M4 G P S).card := by
    have hsum_eq : ∑ S ∈ fourSets, (2 * (U4 P S).card) = ∑ S ∈ fourSets, (8 + (M4 G P S).card) := by
      rw [← mul_sum, sum_U4_eq P hCard hV2, hQ2, sum_add_distrib, sum_const,
        sum_M4_eq_E2 P hCard hDisj hInj, hE_eq]
      have h4c : fourSets.card = 35 := by
        rw [fourSets, card_powersetCard, card_univ, Fintype.card_fin]; rfl
      rw [h4c]; rfl
    exact (Finset.sum_eq_sum_iff_of_le (fun S hS =>
      two_U4_le_eight_add_M4 P hCard hDisj hHall hInj (mem_powersetCard.mp hS).2)).mp hsum_eq
  -- Structural analysis at any label t ∈ {u, v} (so t ∉ P z and t ∈ P w)
  have hlabel : ∀ t : Fin 7, t ∉ P z → t ∈ P w →
      t ∈ P x ∧ t ∈ P y ∧ dV2 G P w = 4 ∧ ∀ i ∈ V2 P, t ∈ P i → i ≠ w → dV2 G P i = 5 := by
    intro t htz htw
    let V2t := (V2 P).filter (fun i => t ∈ P i)
    have hFt_card : (fourSets.filter (fun S => t ∈ S)).card = 20 := by
      have heq : fourSets.filter (fun S => t ∈ S) = fourSets.filter (fun S => {t} ⊆ S) := by
        ext S; simp
      rw [heq, card_fourSets_superset, card_singleton, if_pos (by omega), choose_vals_extra]
    have hsum_t : ∑ S ∈ fourSets.filter (fun S => t ∈ S), (2 * (U4 P S).card) =
        ∑ S ∈ fourSets.filter (fun S => t ∈ S), (8 + (M4 G P S).card) :=
      sum_congr rfl fun S hS => hFourEq S (mem_filter.mp hS).1
    rw [← mul_sum, sum_U4_through_t P hV2 hxy hxz hyz hVp hx4 hy4 hz5 t htz,
      sum_add_distrib, sum_const, hFt_card, sum_M4_through_t P hCard hDisj hInj t] at hsum_t
    have hdeg_t : ∑ i ∈ V2t, (dV2 G P i + dVp G P i) ≤ ∑ _i ∈ V2t, 5 :=
      sum_le_sum fun i hi => deg_pair_le_five P hTri hDisj hHall i (mem_filter.mp hi).1
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hdeg_t
    -- Count Star P t = V2t.card + [t ∈ Px] + [t ∈ Py]
    have hStar_split : (Star P t).card = V2t.card + ((if t ∈ P x then 1 else 0) + (if t ∈ P y then 1 else 0)) := by
      have hd : Disjoint V2t ((Vplus P).filter (fun i => t ∈ P i)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp (mem_filter.mp h1).1).2
      have hu : V2t ∪ (Vplus P).filter (fun i => t ∈ P i) = Star P t := by
        ext i; simp only [V2t, V2, Vplus, Star, mem_union, mem_filter, mem_univ, true_and]
        by_cases h : (P i).card = 2 <;> simp [h]
      rw [← hu, card_union_of_disjoint hd]
      have hVp_card : ((Vplus P).filter (fun i => t ∈ P i)).card =
          (if t ∈ P x then 1 else 0) + (if t ∈ P y then 1 else 0) := by
        rw [hVp, card_filter, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]),
          sum_singleton, if_neg htz, add_zero]
      rw [hVp_card]
    have hsat_t : (Star P t).card = 7 := hallSat t
    have hbt_le1 : ∑ i ∈ V2t, dVp G P i ≤ 1 := by
      simp only [smul_eq_mul] at hsum_t
      change 2 * (6 * V2t.card + ((if t ∈ P x then 1 else 0) + (if t ∈ P y then 1 else 0)) + 72) =
        20 * 8 + 2 * ∑ i ∈ V2t, dV2 G P i at hsum_t
      omega
    have hw_mem : w ∈ V2t := mem_filter.mpr ⟨hwV2, htw⟩
    have hw_dVp_ge1 : 1 ≤ dVp G P w := card_pos.mpr ⟨z, mem_filter.mpr ⟨hzVp, hzw.symm⟩⟩
    have hw_le_sum : dVp G P w ≤ ∑ i ∈ V2t, dVp G P i :=
      single_le_sum (fun _ _ => Nat.zero_le _) hw_mem
    have hbt_eq1 : ∑ i ∈ V2t, dVp G P i = 1 := by omega
    have hw_dVp_eq1 : dVp G P w = 1 := by omega
    have hoth_dVp_eq0 : ∀ i ∈ V2t, i ≠ w → dVp G P i = 0 := by
      intro i hi hne
      have h2le : dVp G P w + dVp G P i ≤ ∑ j ∈ V2t, dVp G P j := by
        have hsub : ({w, i} : Finset (Fin 21)) ⊆ V2t := by
          intro j hj; rcases mem_insert.mp hj with rfl | hj1
          · exact hw_mem
          · rw [mem_singleton.mp hj1]; exact hi
        have := sum_le_sum_of_subset (f := fun j => dVp G P j) hsub
        rw [sum_pair hne.symm] at this; exact this
      omega
    have hsum_eq_5 : ∑ i ∈ V2t, (dV2 G P i + dVp G P i) = ∑ _i ∈ V2t, 5 := by
      rw [sum_add_distrib, sum_const, smul_eq_mul]
      simp only [smul_eq_mul] at hsum_t
      change 2 * (6 * V2t.card + ((if t ∈ P x then 1 else 0) + (if t ∈ P y then 1 else 0)) + 72) =
        20 * 8 + 2 * ∑ i ∈ V2t, dV2 G P i at hsum_t
      omega
    have hall_deg5 : ∀ i ∈ V2t, dV2 G P i + dVp G P i = 5 :=
      (Finset.sum_eq_sum_iff_of_le (fun i hi =>
        deg_pair_le_five P hTri hDisj hHall i (mem_filter.mp hi).1)).mp hsum_eq_5
    have hmem_q : ∀ q ∈ ({x, y} : Finset (Fin 21)), t ∈ P q := by
      intro q hq
      have hqVp : q ∈ Vplus P := by
        rw [hVp]; rcases mem_insert.mp hq with rfl | h1
        · simp
        · rw [mem_singleton.mp h1]; simp
      have hqz : q ≠ z := by
        rcases mem_insert.mp hq with rfl | h1
        · exact hxz
        · rw [mem_singleton.mp h1]; exact hyz
      by_contra hnot
      obtain ⟨i, hiS, hqi⟩ := saturated_star_has_nbr P hDisj hHall t (hallSat t) q hnot
      have hiV2 : i ∈ V2 P := by
        by_contra hni
        have hiVp : i ∈ Vplus P := by
          simp only [V2, Vplus, mem_filter, mem_univ, true_and] at hni ⊢; exact hni
        exact hnoVp q hqVp i hiVp hqi
      have hiV2t : i ∈ V2t := mem_filter.mpr ⟨hiV2, (mem_filter.mp hiS).2⟩
      by_cases hiw : i = w
      · rw [hiw] at hqi
        have hsub : ({q, z} : Finset (Fin 21)) ⊆ (Vplus P).filter (fun j => G.Adj w j) := by
          intro j hj; rcases mem_insert.mp hj with rfl | hj1
          · exact mem_filter.mpr ⟨hqVp, hqi.symm⟩
          · rw [mem_singleton.mp hj1]; exact mem_filter.mpr ⟨hzVp, hzw.symm⟩
        have h2 := card_le_card hsub
        rw [card_pair hqz] at h2
        change 2 ≤ dVp G P w at h2
        omega
      · have hpos : 1 ≤ dVp G P i := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqVp, hqi.symm⟩⟩
        have := hoth_dVp_eq0 i hiV2t hiw
        omega
    refine ⟨hmem_q x (by simp), hmem_q y (by simp), ?_, ?_⟩
    · have := hall_deg5 w hw_mem; omega
    · intro i hiV2 hti hne
      have hiV2t : i ∈ V2t := mem_filter.mpr ⟨hiV2, hti⟩
      have h5 := hall_deg5 i hiV2t
      have h0 := hoth_dVp_eq0 i hiV2t hne
      omega
  obtain ⟨hux, huy, hdw4, hu5⟩ := hlabel u hu_not (by rw [hPw]; simp)
  obtain ⟨hvx, hvy, _, hv5⟩ := hlabel v hv_not (by rw [hPw]; simp)
  refine ⟨hallSat, hFourEq, hDegX, hDegY, u, v, huv, huv_eq, hux, hvx, huy, hvy, w, hwV2, hPw, hdw4, ?_⟩
  rintro i hi (hui | hvi) hne
  · exact hu5 i hi hui hne
  · exact hv5 i hi hvi hne

end FourFourFive


section RelabelAndClassify

def applySym (f : List Nat) (t : Nat) : Nat := f.getD t t
def applySymPair (f : List Nat) (p : Nat × Nat) : Nat × Nat :=
  let a := applySym f p.1; let b := applySym f p.2
  if a < b then (a, b) else (b, a)

def symList : List (List Nat) :=
  [ [0,1,2,3,4,5,6], [0,1,2,3,4,6,5],
    [0,2,1,3,4,5,6], [0,2,1,3,4,6,5],
    [1,0,2,3,4,5,6], [1,0,2,3,4,6,5],
    [2,3,0,1,4,5,6], [2,3,0,1,4,6,5],
    [3,2,0,1,4,5,6], [3,2,0,1,4,6,5],
    [2,3,1,0,4,5,6], [2,3,1,0,4,6,5],
    [3,2,1,0,4,5,6], [3,2,1,0,4,6,5],
    [0,1,3,2,4,5,6], [0,1,3,2,4,6,5],
    [1,0,3,2,4,5,6], [1,0,3,2,4,6,5] ]

def canonOrbitList : List (List Nat × List Nat × List (Nat × Nat)) :=
  [ ([0,1,5,6], [0,1,5,6], [(0,1), (0,5), (1,6)]),
    ([0,1,5,6], [0,2,5,6], [(0,1), (0,5), (2,6)]),
    ([0,1,5,6], [0,2,5,6], [(0,5), (0,6), (1,2)]),
    ([0,1,5,6], [2,3,5,6], [(0,1), (2,5), (3,6)]),
    ([0,1,5,6], [2,3,5,6], [(0,2), (1,5), (3,6)]) ]

def sameSetNat (l1 l2 : List Nat) : Bool :=
  l1.all (fun x => l2.contains x) && l2.all (fun x => l1.contains x)

def sameSetPairs (l1 l2 : List (Nat × Nat)) : Bool :=
  l1.all (fun x => l2.contains x) && l2.all (fun x => l1.contains x)

def degOkB (px py : List Nat) (M : List (Nat × Nat)) : Bool :=
  (List.range 7).all fun t =>
    (M.filter (fun p => p.1 == t || p.2 == t)).length ==
      (if t == 5 || t == 6 then 1 else (if px.contains t then 1 else 0) + (if py.contains t then 1 else 0))

def hitsOrbitB (px py : List Nat) (M : List (Nat × Nat)) : Bool :=
  symList.any fun f =>
    let px' := px.map (applySym f)
    let py' := py.map (applySym f)
    let M' := M.map (applySymPair f)
    canonOrbitList.any fun o =>
      ((sameSetNat px' o.1 && sameSetNat py' o.2.1) ||
       (sameSetNat px' o.2.1 && sameSetNat py' o.1)) &&
      sameSetPairs M' o.2.2

lemma symList_valid : symList.all (fun f =>
    f.length == 7 &&
    (List.range 7).all (fun i => applySym f i < 7) &&
    (List.range 5).all (fun i => applySym f i < 5) &&
    ((applySym f 5 == 5 && applySym f 6 == 6) || (applySym f 5 == 6 && applySym f 6 == 5)) &&
    (List.range 7).all (fun i => (List.range 7).all (fun j => (applySym f i == applySym f j) == (i == j)))) = true := by
  decide

lemma classify_all_three :
    ([([0,1,5,6], [0,1,5,6]), ([0,1,5,6], [0,2,5,6]), ([0,1,5,6], [2,3,5,6])]).all (fun xy =>
      (List.range 5).all fun m5 =>
        (List.range 5).all fun m6 =>
          (List.range 5).all fun a =>
            (List.range 5).all fun b =>
              if a < b && degOkB xy.1 xy.2 [(m5, 5), (m6, 6), (a, b)] then
                hitsOrbitB xy.1 xy.2 [(m5, 5), (m6, 6), (a, b)]
              else true) = true := by
  decide

lemma allPairs_deg_six : (List.range 7).all (fun t =>
    (allPairs.filter (fun p => p.1 == t || p.2 == t)).length == 6) = true := by
  decide

lemma allPairs_length : allPairs.length = 21 := by decide

def relabel (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Finset (Fin 7)) : Fin 21 → Finset (Fin 7) :=
  fun i => (P i).map σ.toEmbedding

lemma relabel_V2 (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Finset (Fin 7)) :
    V2 (relabel σ P) = V2 P := by
  ext i; simp [V2, relabel]

lemma relabel_Vplus (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Finset (Fin 7)) :
    Vplus (relabel σ P) = Vplus P := by
  ext i; simp [Vplus, relabel]

lemma relabel_dV2 {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Finset (Fin 7)) (i : Fin 21) :
    dV2 G (relabel σ P) i = dV2 G P i := by
  simp [dV2, relabel_V2]

lemma relabel_dVp {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Finset (Fin 7)) (i : Fin 21) :
    dVp G (relabel σ P) i = dVp G P i := by
  simp [dVp, relabel_Vplus]

lemma relabel_Star (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Finset (Fin 7)) (v : Fin 7) :
    Star (relabel σ P) (σ v) = Star P v := by
  ext i; simp [Star, relabel]

lemma relabel_U4 (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Finset (Fin 7)) (S : Finset (Fin 7)) :
    U4 (relabel σ P) S = U4 P (S.map σ.symm.toEmbedding) := by
  ext i
  simp only [U4, relabel, mem_filter, mem_univ, true_and, Finset.subset_iff, mem_map,
    Equiv.coe_toEmbedding]
  constructor
  · intro h a ha
    have hmem : σ a ∈ S := h ⟨a, ha, rfl⟩
    exact ⟨σ a, hmem, σ.symm_apply_apply a⟩
  · rintro h b ⟨a, ha, rfl⟩
    obtain ⟨c, hc, hce⟩ := h ha
    have : σ a = c := by rw [← hce, σ.apply_symm_apply]
    rwa [this]

lemma relabel_M4 {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Finset (Fin 7)) (S : Finset (Fin 7)) :
    M4 G (relabel σ P) S = M4 G P (S.map σ.symm.toEmbedding) := by
  simp only [M4, relabel_U4]

lemma relabel_fourEq {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Finset (Fin 7))
    (hFourEq : ∀ S ∈ fourSets, 2 * (U4 P S).card = 8 + (M4 G P S).card) :
    ∀ S ∈ fourSets, 2 * (U4 (relabel σ P) S).card = 8 + (M4 G (relabel σ P) S).card := by
  intro S hS
  rw [relabel_U4, relabel_M4]
  apply hFourEq
  rw [fourSets, mem_powersetCard] at hS ⊢
  exact ⟨subset_univ _, by rw [card_map, hS.2]⟩

lemma relabel_disj {G : SimpleGraph (Fin 21)} (σ : Equiv.Perm (Fin 7))
    (P : Fin 21 → Finset (Fin 7))
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j)) :
    ∀ i j, G.Adj i j → Disjoint (relabel σ P i) (relabel σ P j) := by
  intro i j hadj
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  obtain ⟨a1, ha1, rfl⟩ := mem_map.mp hb1
  obtain ⟨a2, ha2, heq⟩ := mem_map.mp hb2
  have h12 : a2 = a1 := σ.injective heq
  subst h12
  exact Finset.disjoint_left.mp (hDisj i j hadj) ha1 ha2

lemma relabel_inj (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Finset (Fin 7))
    (hInj : Set.InjOn P {i | (P i).card = 2}) :
    Set.InjOn (relabel σ P) {i | (relabel σ P i).card = 2} := by
  intro i hi j hj heq
  have hi' : (P i).card = 2 := by simpa [relabel] using hi
  have hj' : (P j).card = 2 := by simpa [relabel] using hj
  apply hInj hi' hj'
  ext a
  have hmem : σ a ∈ (P i).map σ.toEmbedding ↔ σ a ∈ (P j).map σ.toEmbedding := by
    change σ a ∈ relabel σ P i ↔ σ a ∈ relabel σ P j; rw [heq]
  simpa using hmem

noncomputable def permFrom7 (a : Fin 7 → Fin 7) (hinj : Function.Injective a) : Equiv.Perm (Fin 7) :=
  (Equiv.ofBijective a (Finite.injective_iff_bijective.mp hinj)).symm

lemma permFrom7_apply (a : Fin 7 → Fin 7) (hinj : Function.Injective a) (i : Fin 7) :
    permFrom7 a hinj (a i) = i := by
  unfold permFrom7
  exact (Equiv.ofBijective a (Finite.injective_iff_bijective.mp hinj)).symm_apply_apply i

lemma map_eq_listToFinset7_of_perm (a : Fin 7 → Fin 7) (hinj : Function.Injective a)
    (S : Finset (Fin 7)) (l : List Nat) (hl : ∀ x ∈ l, x < 7)
    (hiff : ∀ i : Fin 7, a i ∈ S ↔ l.contains i.val = true) :
    S.map (permFrom7 a hinj).toEmbedding = listToFinset7 l := by
  ext j
  simp only [mem_map, Equiv.coe_toEmbedding]
  have hj : natToFin7 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [← hj, mem_listToFinset7 hl j.isLt, hj]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hinv : a (permFrom7 a hinj x) = x :=
      (Equiv.ofBijective a (Finite.injective_iff_bijective.mp hinj)).apply_symm_apply x
    exact (hiff (permFrom7 a hinj x)).mp (hinv.symm ▸ hx)
  · intro hmem
    exact ⟨a j, (hiff j).mpr hmem, permFrom7_apply a hinj j⟩

lemma perm_of_five {S : Finset (Fin 7)} {u v c0 c1 c2 c3 c4 : Fin 7}
    (huv : u ≠ v) (hu_nz : u ∉ S) (hv_nz : v ∉ S)
    (hZeq : ({c0, c1, c2, c3, c4} : Finset (Fin 7)) = S)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3) (h04 : c0 ≠ c4)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4)
    (h23 : c2 ≠ c3) (h24 : c2 ≠ c4) (h34 : c3 ≠ c4) :
    ∃ σ : Equiv.Perm (Fin 7),
      σ c0 = 0 ∧ σ c1 = 1 ∧ σ c2 = 2 ∧ σ c3 = 3 ∧ σ c4 = 4 ∧ σ u = 5 ∧ σ v = 6 ∧
      S.map σ.toEmbedding = listToFinset7 [0, 1, 2, 3, 4] := by
  have hcu : ∀ c ∈ S, c ≠ u := fun c hc h => hu_nz (h ▸ hc)
  have hcv : ∀ c ∈ S, c ≠ v := fun c hc h => hv_nz (h ▸ hc)
  have hc0z : c0 ∈ S := hZeq ▸ by simp
  have hc1z : c1 ∈ S := hZeq ▸ by simp
  have hc2z : c2 ∈ S := hZeq ▸ by simp
  have hc3z : c3 ∈ S := hZeq ▸ by simp
  have hc4z : c4 ∈ S := hZeq ▸ by simp
  let a : Fin 7 → Fin 7 := fun i =>
    match i.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => u | _ => v
  have hinj : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [a] at hij
    all_goals first
      | rfl
      | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h03 | exact absurd hij.symm h03
      | exact absurd hij h04 | exact absurd hij.symm h04
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h14 | exact absurd hij.symm h14
      | exact absurd hij h23 | exact absurd hij.symm h23
      | exact absurd hij h24 | exact absurd hij.symm h24
      | exact absurd hij h34 | exact absurd hij.symm h34
      | exact absurd hij huv | exact absurd hij.symm huv
      | exact absurd hij (hcu _ hc0z) | exact absurd hij.symm (hcu _ hc0z)
      | exact absurd hij (hcu _ hc1z) | exact absurd hij.symm (hcu _ hc1z)
      | exact absurd hij (hcu _ hc2z) | exact absurd hij.symm (hcu _ hc2z)
      | exact absurd hij (hcu _ hc3z) | exact absurd hij.symm (hcu _ hc3z)
      | exact absurd hij (hcu _ hc4z) | exact absurd hij.symm (hcu _ hc4z)
      | exact absurd hij (hcv _ hc0z) | exact absurd hij.symm (hcv _ hc0z)
      | exact absurd hij (hcv _ hc1z) | exact absurd hij.symm (hcv _ hc1z)
      | exact absurd hij (hcv _ hc2z) | exact absurd hij.symm (hcv _ hc2z)
      | exact absurd hij (hcv _ hc3z) | exact absurd hij.symm (hcv _ hc3z)
      | exact absurd hij (hcv _ hc4z) | exact absurd hij.symm (hcv _ hc4z)
  refine ⟨permFrom7 a hinj,
    permFrom7_apply a hinj 0, permFrom7_apply a hinj 1, permFrom7_apply a hinj 2,
    permFrom7_apply a hinj 3, permFrom7_apply a hinj 4, permFrom7_apply a hinj 5,
    permFrom7_apply a hinj 6, ?_⟩
  apply map_eq_listToFinset7_of_perm a hinj S [0, 1, 2, 3, 4] (by decide)
  intro i; fin_cases i <;> simp [a, hc0z, hc1z, hc2z, hc3z, hc4z, hu_nz, hv_nz]

set_option maxHeartbeats 400000 in
lemma normalize_to_three
    (P : Fin 21 → Finset (Fin 7)) {x y z : Fin 21}
    (hx4 : (P x).card = 4) (hy4 : (P y).card = 4) (hz5 : (P z).card = 5)
    {u v : Fin 7} (huv : u ≠ v) (huv_eq : univ \ P z = {u, v})
    (hux : u ∈ P x) (hvx : v ∈ P x) (huy : u ∈ P y) (hvy : v ∈ P y) :
    ∃ σ : Equiv.Perm (Fin 7),
      σ u = 5 ∧ σ v = 6 ∧
      (P z).map σ.toEmbedding = listToFinset7 [0, 1, 2, 3, 4] ∧
      (P x).map σ.toEmbedding = listToFinset7 [0, 1, 5, 6] ∧
      ((P y).map σ.toEmbedding = listToFinset7 [0, 1, 5, 6] ∨
       (P y).map σ.toEmbedding = listToFinset7 [0, 2, 5, 6] ∨
       (P y).map σ.toEmbedding = listToFinset7 [2, 3, 5, 6]) := by
  set A := P x \ {u, v}
  set B := P y \ {u, v}
  have huv_sub_x : ({u, v} : Finset (Fin 7)) ⊆ P x := by intro t ht; rcases mem_insert.mp ht with rfl | h1; exact hux; rw [mem_singleton.mp h1]; exact hvx
  have huv_sub_y : ({u, v} : Finset (Fin 7)) ⊆ P y := by intro t ht; rcases mem_insert.mp ht with rfl | h1; exact huy; rw [mem_singleton.mp h1]; exact hvy
  have hAcard : A.card = 2 := by
    have hu : A ∪ {u, v} = P x := sdiff_union_of_subset huv_sub_x
    have hc : (A ∪ {u, v}).card = A.card + ({u, v} : Finset (Fin 7)).card :=
      card_union_of_disjoint (sdiff_disjoint (s := ({u, v} : Finset (Fin 7))) (t := P x))
    rw [hu, hx4, card_pair huv] at hc; omega
  have hBcard : B.card = 2 := by
    have hu : B ∪ {u, v} = P y := sdiff_union_of_subset huv_sub_y
    have hc : (B ∪ {u, v}).card = B.card + ({u, v} : Finset (Fin 7)).card :=
      card_union_of_disjoint (sdiff_disjoint (s := ({u, v} : Finset (Fin 7))) (t := P y))
    rw [hu, hy4, card_pair huv] at hc; omega
  have hAsubZ : A ⊆ P z := by
    intro t ht
    have hnot : t ∉ ({u, v} : Finset (Fin 7)) := (mem_sdiff.mp ht).2
    by_contra hnz
    exact hnot (huv_eq ▸ mem_sdiff.mpr ⟨mem_univ t, hnz⟩)
  have hBsubZ : B ⊆ P z := by
    intro t ht
    have hnot : t ∉ ({u, v} : Finset (Fin 7)) := (mem_sdiff.mp ht).2
    by_contra hnz
    exact hnot (huv_eq ▸ mem_sdiff.mpr ⟨mem_univ t, hnz⟩)
  have hu_nz : u ∉ P z := (mem_sdiff.mp (by rw [huv_eq]; simp)).2
  have hv_nz : v ∉ P z := (mem_sdiff.mp (by rw [huv_eq]; simp)).2
  have hAB_le2 : (A ∩ B).card ≤ 2 := (card_le_card inter_subset_left).trans hAcard.le
  have hmap4 : ∀ (σ : Equiv.Perm (Fin 7)) (S : Finset (Fin 7)) (p q : Fin 7) (i j : Nat),
      S = {p, q, u, v} → σ p = natToFin7 i → σ q = natToFin7 j → σ u = 5 → σ v = 6 →
      S.map σ.toEmbedding = listToFinset7 [i, j, 5, 6] := by
    intro σ S p q i j hS hp hq hu hv
    rw [hS]
    ext t
    simp only [mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding, listToFinset7,
      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, notMem_empty, or_false]
    have h5 : natToFin7 5 = (5 : Fin 7) := rfl
    have h6 : natToFin7 6 = (6 : Fin 7) := rfl
    rw [h5, h6]
    constructor
    · rintro ⟨a, rfl | rfl | rfl | rfl, rfl⟩
      · simp [hp]
      · simp [hq]
      · simp [hu]
      · simp [hv]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr (Or.inl rfl), hq⟩
      · exact ⟨u, Or.inr (Or.inr (Or.inl rfl)), hu⟩
      · exact ⟨v, Or.inr (Or.inr (Or.inr rfl)), hv⟩
  have hcases : (A ∩ B).card = 2 ∨ (A ∩ B).card = 1 ∨ (A ∩ B).card = 0 := by omega
  rcases hcases with h2 | h1 | h0
  · -- A = B
    have hAB : A = B :=
      (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega))
    obtain ⟨c0, c1, h01, hAeq⟩ := Finset.card_eq_two.mp hAcard
    have hsd : (P z \ A).card = 3 := by
      have hu := sdiff_union_of_subset hAsubZ
      have hc := card_union_of_disjoint (sdiff_disjoint (s := A) (t := P z))
      rw [hu, hz5, hAcard] at hc; omega
    obtain ⟨c2, c3, c4, h23, h24, h34, hR⟩ := Finset.card_eq_three.mp hsd
    have hdisj_c : ∀ c ∈ ({c0, c1} : Finset (Fin 7)), ∀ d ∈ ({c2, c3, c4} : Finset (Fin 7)), c ≠ d := by
      intro c hc d hd hcd; subst hcd
      have h1 : c ∈ A := hAeq.symm ▸ hc
      have h2 : c ∈ P z \ A := hR.symm ▸ hd
      exact (mem_sdiff.mp h2).2 h1
    have hZeq : ({c0, c1, c2, c3, c4} : Finset (Fin 7)) = P z := by
      rw [← sdiff_union_of_subset hAsubZ, hR, hAeq]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    obtain ⟨σ, s0, s1, _, _, _, su, sv, hZm⟩ := perm_of_five huv hu_nz hv_nz hZeq h01
      (hdisj_c c0 (by simp) c2 (by simp)) (hdisj_c c0 (by simp) c3 (by simp)) (hdisj_c c0 (by simp) c4 (by simp))
      (hdisj_c c1 (by simp) c2 (by simp)) (hdisj_c c1 (by simp) c3 (by simp)) (hdisj_c c1 (by simp) c4 (by simp))
      h23 h24 h34
    have hPx_eq : P x = {c0, c1, u, v} := by
      rw [← sdiff_union_of_subset huv_sub_x]; change A ∪ {u, v} = _; rw [hAeq]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have hPy_eq : P y = {c0, c1, u, v} := by
      rw [← sdiff_union_of_subset huv_sub_y]; change B ∪ {u, v} = _; rw [← hAB, hAeq]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    refine ⟨σ, su, sv, hZm, hmap4 σ (P x) c0 c1 0 1 hPx_eq s0 s1 su sv,
      Or.inl (hmap4 σ (P y) c0 c1 0 1 hPy_eq s0 s1 su sv)⟩
  · -- |A ∩ B| = 1
    obtain ⟨c0, hI⟩ := Finset.card_eq_one.mp h1
    have hA1 : (A \ B).card = 1 := by
      have hu := sdiff_union_inter A B
      have hc := card_union_of_disjoint (disjoint_sdiff_inter A B)
      rw [hu, hAcard, h1] at hc; omega
    have hB1 : (B \ A).card = 1 := by
      have hu := sdiff_union_inter B A
      have hc := card_union_of_disjoint (disjoint_sdiff_inter B A)
      rw [hu, hBcard, inter_comm, h1] at hc; omega
    obtain ⟨c1, hA1eq⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨c2, hB1eq⟩ := Finset.card_eq_one.mp hB1
    have hAeq : A = {c0, c1} := by
      rw [← sdiff_union_inter A B, hA1eq, hI]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have hBeq : B = {c0, c2} := by
      rw [← sdiff_union_inter B A, inter_comm, hB1eq, hI]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have hAB_card : (A ∪ B).card = 3 := by
      have hc := card_union_add_card_inter A B
      rw [hAcard, hBcard, h1] at hc; omega
    have hsd : (P z \ (A ∪ B)).card = 2 := by
      have hu := sdiff_union_of_subset (union_subset hAsubZ hBsubZ)
      have hc := card_union_of_disjoint (sdiff_disjoint (s := A ∪ B) (t := P z))
      rw [hu, hz5, hAB_card] at hc; omega
    obtain ⟨c3, c4, h34, hR⟩ := Finset.card_eq_two.mp hsd
    have hc0I : c0 ∈ A ∩ B := hI ▸ by simp
    have hc1A : c1 ∈ A \ B := hA1eq ▸ by simp
    have hc2B : c2 ∈ B \ A := hB1eq ▸ by simp
    have h01 : c0 ≠ c1 := fun h => (mem_sdiff.mp (h ▸ hc1A)).2 (mem_inter.mp hc0I).2
    have h02 : c0 ≠ c2 := fun h => (mem_sdiff.mp (h ▸ hc2B)).2 (mem_inter.mp hc0I).1
    have h12 : c1 ≠ c2 := fun h => (mem_sdiff.mp hc1A).2 (mem_sdiff.mp (h ▸ hc2B)).1
    have hdisj_c : ∀ c ∈ A ∪ B, ∀ d ∈ ({c3, c4} : Finset (Fin 7)), c ≠ d := by
      intro c hc d hd hcd; subst hcd
      exact (mem_sdiff.mp (hR.symm ▸ hd)).2 hc
    have hZeq : ({c0, c1, c2, c3, c4} : Finset (Fin 7)) = P z := by
      rw [← sdiff_union_of_subset (union_subset hAsubZ hBsubZ), hR, hAeq, hBeq]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    obtain ⟨σ, s0, s1, s2, _, _, su, sv, hZm⟩ := perm_of_five huv hu_nz hv_nz hZeq h01 h02
      (hdisj_c c0 (mem_union_left _ (mem_inter.mp hc0I).1) c3 (by simp))
      (hdisj_c c0 (mem_union_left _ (mem_inter.mp hc0I).1) c4 (by simp))
      h12
      (hdisj_c c1 (mem_union_left _ (mem_sdiff.mp hc1A).1) c3 (by simp))
      (hdisj_c c1 (mem_union_left _ (mem_sdiff.mp hc1A).1) c4 (by simp))
      (hdisj_c c2 (mem_union_right _ (mem_sdiff.mp hc2B).1) c3 (by simp))
      (hdisj_c c2 (mem_union_right _ (mem_sdiff.mp hc2B).1) c4 (by simp))
      h34
    have hPx_eq : P x = {c0, c1, u, v} := by
      rw [← sdiff_union_of_subset huv_sub_x]; change A ∪ {u, v} = _; rw [hAeq]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have hPy_eq : P y = {c0, c2, u, v} := by
      rw [← sdiff_union_of_subset huv_sub_y]; change B ∪ {u, v} = _; rw [hBeq]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    refine ⟨σ, su, sv, hZm, hmap4 σ (P x) c0 c1 0 1 hPx_eq s0 s1 su sv,
      Or.inr (Or.inl (hmap4 σ (P y) c0 c2 0 2 hPy_eq s0 s2 su sv))⟩
  · -- |A ∩ B| = 0
    have hAB_disj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
    obtain ⟨c0, c1, h01, hAeq⟩ := Finset.card_eq_two.mp hAcard
    obtain ⟨c2, c3, h23, hBeq⟩ := Finset.card_eq_two.mp hBcard
    have hAB_card : (A ∪ B).card = 4 := by
      rw [card_union_of_disjoint hAB_disj, hAcard, hBcard]
    have hsd : (P z \ (A ∪ B)).card = 1 := by
      have hu := sdiff_union_of_subset (union_subset hAsubZ hBsubZ)
      have hc := card_union_of_disjoint (sdiff_disjoint (s := A ∪ B) (t := P z))
      rw [hu, hz5, hAB_card] at hc; omega
    obtain ⟨c4, hR⟩ := Finset.card_eq_one.mp hsd
    have hAB_ne : ∀ c ∈ ({c0, c1} : Finset (Fin 7)), ∀ d ∈ ({c2, c3} : Finset (Fin 7)), c ≠ d := by
      intro c hc d hd hcd; subst hcd
      exact Finset.disjoint_left.mp hAB_disj (hAeq.symm ▸ hc) (hBeq.symm ▸ hd)
    have h4_ne : ∀ c ∈ A ∪ B, c ≠ c4 := by
      intro c hc hcd; subst hcd
      have hc4_mem : c ∈ P z \ (A ∪ B) := by rw [hR]; simp
      exact (mem_sdiff.mp hc4_mem).2 hc
    have hZeq : ({c0, c1, c2, c3, c4} : Finset (Fin 7)) = P z := by
      rw [← sdiff_union_of_subset (union_subset hAsubZ hBsubZ), hR, hAeq, hBeq]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    obtain ⟨σ, s0, s1, s2, s3, _, su, sv, hZm⟩ := perm_of_five huv hu_nz hv_nz hZeq h01
      (hAB_ne c0 (by simp) c2 (by simp)) (hAB_ne c0 (by simp) c3 (by simp))
      (h4_ne c0 (mem_union_left _ (hAeq.symm ▸ by simp)))
      (hAB_ne c1 (by simp) c2 (by simp)) (hAB_ne c1 (by simp) c3 (by simp))
      (h4_ne c1 (mem_union_left _ (hAeq.symm ▸ by simp)))
      h23
      (h4_ne c2 (mem_union_right _ (hBeq.symm ▸ by simp)))
      (h4_ne c3 (mem_union_right _ (hBeq.symm ▸ by simp)))
    have hPx_eq : P x = {c0, c1, u, v} := by
      rw [← sdiff_union_of_subset huv_sub_x]; change A ∪ {u, v} = _; rw [hAeq]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have hPy_eq : P y = {c2, c3, u, v} := by
      rw [← sdiff_union_of_subset huv_sub_y]; change B ∪ {u, v} = _; rw [hBeq]
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    refine ⟨σ, su, sv, hZm, hmap4 σ (P x) c0 c1 0 1 hPx_eq s0 s1 su sv,
      Or.inr (Or.inr (hmap4 σ (P y) c2 c3 2 3 hPy_eq s2 s3 su sv))⟩

set_option maxHeartbeats 800000 in
/-- Given a 445 configuration already normalized to one of the 3 (px0, py0) pairs,
    relabel by one of the 18 symmetries in symList (and possibly swap x, y) to hit one of the 5 canonOrbits! -/
lemma to_canon_from_three {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (P : Fin 21 → Finset (Fin 7))
    (hTri : G.CliqueFree 3) (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hV2 : (V2 P).card = 18) (hInj : Set.InjOn P {i | (P i).card = 2})
    {x y z : Fin 21} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hVp : Vplus P = {x, y, z})
    {px0 py0 : List Nat}
    (hxy0 : (px0, py0) ∈ [([0,1,5,6], [0,1,5,6]), ([0,1,5,6], [0,2,5,6]), ([0,1,5,6], [2,3,5,6])])
    (hPx : P x = listToFinset7 px0) (hPy : P y = listToFinset7 py0)
    (hPz : P z = listToFinset7 [0, 1, 2, 3, 4])
    (hallSat : ∀ v : Fin 7, (Star P v).card = 7)
    (hFourEq : ∀ S ∈ fourSets, 2 * (U4 P S).card = 8 + (M4 G P S).card)
    (hDegPair : ∀ i ∈ V2 P, dV2 G P i + dVp G P i ≤ 5)
    (hDegX : 2 ≤ dV2 G P x) (hDegY : 2 ≤ dV2 G P y)
    {w : Fin 21} (hwV2 : w ∈ V2 P) (hPw : P w = pairToFinset7 (5, 6))
    (hDegW : dV2 G P w = 4)
    (hDeg56 : ∀ i ∈ V2 P, ((5 : Fin 7) ∈ P i ∨ (6 : Fin 7) ∈ P i) → i ≠ w → dV2 G P i = 5) :
    ∃ o ∈ canonOrbitList, Nonempty (CanonOrbit o.1 o.2.1 o.2.2) := by
  classical
  have hpx0_lt : ∀ t ∈ px0, t < 7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy0
    rcases hxy0 with h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; decide)
  have hpy0_lt : ∀ t ∈ py0, t < 7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy0
    rcases hxy0 with h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; decide)
  let pres : Nat × Nat → Bool := fun p => decide (∃ i ∈ V2 P, P i = pairToFinset7 p)
  let M := allPairs.filter (fun p => !pres p)
  let Pres := allPairs.filter pres
  have hM_nd : M.Nodup := allPairs_nodup.filter _
  have hP_nd : Pres.Nodup := allPairs_nodup.filter _
  -- Show Pres has length 18 (bijection with V2 P)
  have hPres_len : Pres.length = 18 := by
    rw [← List.toFinset_card_of_nodup hP_nd, ← hV2]
    symm
    apply Finset.card_bij (fun i hi =>
      let s := P i
      let a := s.min' (card_pos.mp (by rw [(mem_filter.mp hi).2]; omega))
      let b := (s.erase a).min' (card_pos.mp (by rw [card_erase_of_mem (min'_mem _ _), (mem_filter.mp hi).2]; omega))
      (a.val, b.val))
    · intro i hi
      have h2 : (P i).card = 2 := (mem_filter.mp hi).2
      set a := (P i).min' (card_pos.mp (by omega))
      set b := ((P i).erase a).min' (card_pos.mp (by rw [card_erase_of_mem (min'_mem _ _), h2]; omega))
      have ha : a ∈ P i := min'_mem _ _
      have hb_er : b ∈ (P i).erase a := min'_mem _ _
      have hb : b ∈ P i := (mem_erase.mp hb_er).2
      have hab_ne : a ≠ b := (mem_erase.mp hb_er).1.symm
      have hab_le : a ≤ b := min'_le _ _ hb
      have hab_lt : a.val < b.val := lt_of_le_of_ne hab_le (Fin.val_ne_of_ne hab_ne)
      have hPeq : P i = pairToFinset7 (a.val, b.val) := by
        symm
        apply eq_of_subset_of_card_le
        · intro t ht; simp only [pairToFinset7, mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · simpa [natToFin7, Nat.mod_eq_of_lt a.isLt] using ha
          · simpa [natToFin7, Nat.mod_eq_of_lt b.isLt] using hb
        · rw [h2, pairToFinset7, card_pair]
          intro h; apply hab_ne
          exact Fin.ext (by simpa [natToFin7, Fin.ext_iff, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h)
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨allPairs_mem.mpr ⟨hab_lt, b.isLt⟩, by simp [pres]; exact ⟨i, hi, hPeq⟩⟩
    · intro i1 hi1 i2 hi2 heq
      have h21 : (P i1).card = 2 := (mem_filter.mp hi1).2
      have h22 : (P i2).card = 2 := (mem_filter.mp hi2).2
      have hmake : ∀ (i : Fin 21) (h2 : (P i).card = 2)
          (h1 : (P i).Nonempty) (h1' : ((P i).erase ((P i).min' h1)).Nonempty),
          P i = pairToFinset7 (((P i).min' h1).val, (((P i).erase ((P i).min' h1)).min' h1').val) := by
        intro i h2 h1 h1'
        let a := (P i).min' h1
        let b := ((P i).erase a).min' h1'
        have ha : a ∈ P i := min'_mem _ h1
        have hb_er : b ∈ (P i).erase a := min'_mem _ h1'
        have hb : b ∈ P i := (mem_erase.mp hb_er).2
        have hab_ne : a ≠ b := (mem_erase.mp hb_er).1.symm
        have hna : natToFin7 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
        have hnb : natToFin7 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
        change P i = pairToFinset7 (a.val, b.val)
        symm
        apply eq_of_subset_of_card_le
        · intro t ht; simp only [pairToFinset7, mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · rwa [hna]
          · rwa [hnb]
        · have hcard_p : (pairToFinset7 (a.val, b.val)).card = 2 := by
            rw [pairToFinset7, hna, hnb, card_pair hab_ne]
          omega
      apply hInj h21 h22
      have h11 : (P i1).Nonempty := card_pos.mp (by omega)
      have h11' : ((P i1).erase ((P i1).min' h11)).Nonempty :=
        card_pos.mp (by rw [card_erase_of_mem (min'_mem _ _), h21]; omega)
      have h12 : (P i2).Nonempty := card_pos.mp (by omega)
      have h12' : ((P i2).erase ((P i2).min' h12)).Nonempty :=
        card_pos.mp (by rw [card_erase_of_mem (min'_mem _ _), h22]; omega)
      rw [hmake i1 h21 h11 h11', hmake i2 h22 h12 h12']
      exact congrArg pairToFinset7 heq
    · intro p hp
      rw [List.mem_toFinset, List.mem_filter] at hp
      obtain ⟨hpAll, hpres⟩ := hp
      obtain ⟨h12, h27⟩ := allPairs_mem.mp hpAll
      simp only [pres, decide_eq_true_eq] at hpres
      obtain ⟨i, hiV2, hPi⟩ := hpres
      refine ⟨i, hiV2, ?_⟩
      have h2 : (P i).card = 2 := (mem_filter.mp hiV2).2
      have ha_eq : (P i).min' (card_pos.mp (by omega)) = natToFin7 p.1 := by
        apply le_antisymm
        · exact min'_le _ _ (by rw [hPi]; simp [pairToFinset7])
        · have hmem : (P i).min' (card_pos.mp (by omega)) ∈ pairToFinset7 p := hPi ▸ min'_mem _ _
          simp only [pairToFinset7, mem_insert, mem_singleton] at hmem
          rcases hmem with h | h
          · exact h.ge
          · rw [h]; change p.1 % 7 ≤ p.2 % 7; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h27]; omega
      have her : (P i).erase (natToFin7 p.1) = {natToFin7 p.2} := by
        rw [hPi, pairToFinset7]
        ext t; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl⟩; exact absurd rfl hne; rfl
        · rintro rfl; exact ⟨fun h => by have := (natToFin7_inj h27 (by omega)).mp h; omega, Or.inr rfl⟩
      have hb_eq : ((P i).erase ((P i).min' (card_pos.mp (by omega)))).min'
          (card_pos.mp (by rw [card_erase_of_mem (min'_mem _ _), h2]; omega)) = natToFin7 p.2 := by
        have hmem : ((P i).erase ((P i).min' (card_pos.mp (by omega)))).min'
            (card_pos.mp (by rw [card_erase_of_mem (min'_mem _ _), h2]; omega)) ∈
            (P i).erase (natToFin7 p.1) := by
          rw [← ha_eq]; exact min'_mem _ _
        rw [her, mem_singleton] at hmem
        exact hmem
      apply Prod.ext
      · dsimp only; rw [ha_eq]; exact Nat.mod_eq_of_lt (by omega)
      · dsimp only; rw [hb_eq]; exact Nat.mod_eq_of_lt h27
  -- Hence M.length = 3
  have hM_len : M.length = 3 := by
    have hsplit : Pres.length + M.length = allPairs.length := by
      have : ∀ (L : List (Nat × Nat)), (L.filter pres).length + (L.filter (fun p => !pres p)).length = L.length := by
        intro L; induction L with
        | nil => simp
        | cons a r ih =>
          simp only [List.filter_cons, List.length_cons]
          cases pres a <;> simp <;> omega
      exact this allPairs
    rw [hPres_len, allPairs_length] at hsplit; omega
  have h56_not_M : (5, 6) ∉ M := by
    intro h; have h1 := (List.mem_filter.mp h).2
    simp only [pres, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact h1 ⟨w, hwV2, hPw⟩
  -- Compute degree of every t < 7 in M
  have hM_deg : ∀ t < 7, (M.filter (fun p => p.1 == t || p.2 == t)).length =
      if t == 5 || t == 6 then 1 else (if px0.contains t then 1 else 0) + (if py0.contains t then 1 else 0) := by
    intro t ht
    have hall6 : (allPairs.filter (fun p => p.1 == t || p.2 == t)).length = 6 := by
      have h := List.all_eq_true.mp allPairs_deg_six t (List.mem_range.mpr ht)
      simpa using h
    have hpart : (Pres.filter (fun p => p.1 == t || p.2 == t)).length +
        (M.filter (fun p => p.1 == t || p.2 == t)).length =
        (allPairs.filter (fun p => p.1 == t || p.2 == t)).length := by
      have : ∀ (L : List (Nat × Nat)) (q : Nat × Nat → Bool),
          ((L.filter pres).filter q).length + ((L.filter (fun p => !pres p)).filter q).length =
          (L.filter q).length := by
        intro L q; induction L with
        | nil => simp
        | cons a r ih =>
          cases hpa : pres a <;> cases hqa : q a <;>
            simp only [List.filter_cons, hpa, hqa, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
            omega
      exact this allPairs _
    -- Pres.filter (touches t) has same cardinality as (V2 P).filter (natToFin7 t ∈ P ·)
    have hPres_t : (Pres.filter (fun p => p.1 == t || p.2 == t)).length =
        ((V2 P).filter (fun i => natToFin7 t ∈ P i)).card := by
      rw [← List.toFinset_card_of_nodup (hP_nd.filter _)]
      apply Finset.card_bij (fun p hp =>
        Classical.choose (by
          rw [List.mem_toFinset, List.mem_filter, List.mem_filter] at hp
          simpa [pres] using hp.1.2))
      · intro p hp
        have hp' := hp
        rw [List.mem_toFinset, List.mem_filter, List.mem_filter] at hp'
        have hspec := Classical.choose_spec (by simpa [pres] using hp'.1.2 : ∃ i ∈ V2 P, P i = pairToFinset7 p)
        rw [mem_filter]
        refine ⟨hspec.1, ?_⟩
        rw [hspec.2, pairToFinset7, mem_insert, mem_singleton]
        simp only [Bool.or_eq_true, beq_iff_eq] at hp'
        rcases hp'.2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro p1 hp1 p2 hp2 heq
        rw [List.mem_toFinset, List.mem_filter, List.mem_filter] at hp1 hp2
        have h1 := Classical.choose_spec (by simpa [pres] using hp1.1.2 : ∃ i ∈ V2 P, P i = pairToFinset7 p1)
        have h2 := Classical.choose_spec (by simpa [pres] using hp2.1.2 : ∃ i ∈ V2 P, P i = pairToFinset7 p2)
        have hPeq : pairToFinset7 p1 = pairToFinset7 p2 := by rw [← h1.2, ← h2.2, heq]
        exact (pairToFinset7_inj (allPairs_mem.mp hp1.1.1) (allPairs_mem.mp hp2.1.1)).mp hPeq
      · intro i hi
        obtain ⟨hiV2, hti⟩ := mem_filter.mp hi
        have h2 : (P i).card = 2 := (mem_filter.mp hiV2).2
        set a := (P i).min' (card_pos.mp (by omega))
        set b := ((P i).erase a).min' (card_pos.mp (by rw [card_erase_of_mem (min'_mem _ _), h2]; omega))
        have ha : a ∈ P i := min'_mem _ _
        have hb_er : b ∈ (P i).erase a := min'_mem _ _
        have hb : b ∈ P i := (mem_erase.mp hb_er).2
        have hab_ne : a ≠ b := (mem_erase.mp hb_er).1.symm
        have hab_lt : a.val < b.val := lt_of_le_of_ne (min'_le _ _ hb) (Fin.val_ne_of_ne hab_ne)
        have hPeq : P i = pairToFinset7 (a.val, b.val) := by
          symm; apply eq_of_subset_of_card_le
          · intro c hc; simp only [pairToFinset7, mem_insert, mem_singleton] at hc
            rcases hc with rfl | rfl
            · simpa [natToFin7, Nat.mod_eq_of_lt a.isLt] using ha
            · simpa [natToFin7, Nat.mod_eq_of_lt b.isLt] using hb
          · rw [h2, pairToFinset7, card_pair]
            intro h; exact hab_ne (Fin.ext (by simpa [natToFin7, Fin.ext_iff, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h))
        have htouch : (a.val == t || b.val == t) = true := by
          rw [hPeq, pairToFinset7, mem_insert, mem_singleton] at hti
          rcases hti with h | h
          · rw [natToFin7_inj ht a.isLt] at h; simp [h]
          · rw [natToFin7_inj ht b.isLt] at h; simp [h]
        refine ⟨(a.val, b.val), ?_, ?_⟩
        · rw [List.mem_toFinset, List.mem_filter, List.mem_filter]
          exact ⟨⟨allPairs_mem.mpr ⟨hab_lt, b.isLt⟩, by simp [pres]; exact ⟨i, hiV2, hPeq⟩⟩, htouch⟩
        · have hspec := Classical.choose_spec (by exact ⟨i, hiV2, hPeq⟩ : ∃ j ∈ V2 P, P j = pairToFinset7 (a.val, b.val))
          exact hInj (mem_filter.mp hspec.1).2 h2 (hspec.2.trans hPeq.symm)
    -- Star P (natToFin7 t) has card 7 = e_t + [t ∈ px0] + [t ∈ py0] + [t < 5]
    have hStar7 : ((V2 P).filter (fun i => natToFin7 t ∈ P i)).card +
        ((if px0.contains t then 1 else 0) + (if py0.contains t then 1 else 0) +
         (if t < 5 then 1 else 0)) = 7 := by
      have hd : Disjoint ((V2 P).filter (fun i => natToFin7 t ∈ P i))
          ((Vplus P).filter (fun i => natToFin7 t ∈ P i)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp (mem_filter.mp h1).1).2
      have hu : (V2 P).filter (fun i => natToFin7 t ∈ P i) ∪
          (Vplus P).filter (fun i => natToFin7 t ∈ P i) = Star P (natToFin7 t) := by
        ext i; simp only [V2, Vplus, Star, mem_union, mem_filter, mem_univ, true_and]
        by_cases h : (P i).card = 2 <;> simp [h]
      have h7 := hallSat (natToFin7 t)
      rw [← hu, card_union_of_disjoint hd] at h7
      have hVp_t : ((Vplus P).filter (fun i => natToFin7 t ∈ P i)).card =
          (if px0.contains t then 1 else 0) + (if py0.contains t then 1 else 0) + (if t < 5 then 1 else 0) := by
        have h04_lt : ∀ x ∈ ([0, 1, 2, 3, 4] : List Nat), x < 7 := by decide
        rw [hVp, card_filter, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]),
          sum_singleton, hPx, hPy, hPz]
        simp only [mem_listToFinset7 hpx0_lt ht, mem_listToFinset7 hpy0_lt ht,
          mem_listToFinset7 h04_lt ht]
        have hz5 : ([0, 1, 2, 3, 4].contains t = true) ↔ t < 5 := by
          simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]; omega
        by_cases h5 : t < 5
        · rw [if_pos (hz5.mpr h5), if_pos h5]; omega
        · rw [if_neg (fun h => h5 (hz5.mp h)), if_neg h5]; omega
      omega
    have h56_px : (t = 5 ∨ t = 6) → px0.contains t = true ∧ py0.contains t = true := by
      intro ht56
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy0
      rcases hxy0 with h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rcases ht56 with rfl | rfl <;> decide)
    by_cases ht56 : t = 5 ∨ t = 6
    · have ⟨h1, h2⟩ := h56_px ht56
      have hlt5 : ¬ t < 5 := by omega
      have hcond : (t == 5 || t == 6) = true := by rcases ht56 with rfl | rfl <;> decide
      rw [if_pos hcond]
      rw [if_pos h1, if_pos h2, if_neg hlt5] at hStar7
      omega
    · have hlt5 : t < 5 := by omega
      have hcond : ¬ (t == 5 || t == 6) = true := by simp; omega
      rw [if_neg hcond]
      rw [if_pos hlt5] at hStar7
      omega
  -- Extract unique (m5, 5), (m6, 6), and (a, b) in M!
  have hM5 : (M.filter (fun p => p.1 == 5 || p.2 == 5)).length = 1 := by simpa using hM_deg 5 (by omega)
  have hM6 : (M.filter (fun p => p.1 == 6 || p.2 == 6)).length = 1 := by simpa using hM_deg 6 (by omega)
  obtain ⟨p5, hp5_eq⟩ := List.length_eq_one_iff.mp hM5
  obtain ⟨p6, hp6_eq⟩ := List.length_eq_one_iff.mp hM6
  have hp5_mem : p5 ∈ M := (List.mem_filter.mp (hp5_eq.symm ▸ List.mem_cons_self)).1
  have hp5_t : p5.1 = 5 ∨ p5.2 = 5 := by
    have := (List.mem_filter.mp (hp5_eq.symm ▸ List.mem_cons_self)).2
    simpa [Bool.or_eq_true, beq_iff_eq] using this
  have hp5_all := allPairs_mem.mp (List.mem_filter.mp hp5_mem).1
  have hp5_snd : p5.2 = 5 ∧ p5.1 < 5 := by
    rcases hp5_t with h1 | h2
    · exfalso; apply h56_not_M
      have : p5 = (5, 6) := Prod.ext h1 (by omega)
      exact this ▸ hp5_mem
    · exact ⟨h2, by omega⟩
  have hp6_mem : p6 ∈ M := (List.mem_filter.mp (hp6_eq.symm ▸ List.mem_cons_self)).1
  have hp6_t : p6.1 = 6 ∨ p6.2 = 6 := by
    have := (List.mem_filter.mp (hp6_eq.symm ▸ List.mem_cons_self)).2
    simpa [Bool.or_eq_true, beq_iff_eq] using this
  have hp6_all := allPairs_mem.mp (List.mem_filter.mp hp6_mem).1
  have hp6_snd : p6.2 = 6 ∧ p6.1 < 5 := by
    rcases hp6_t with h1 | h2
    · omega
    · have hne5 : p6.1 ≠ 5 := by
        intro h1
        have hp6_eq56 : p6 = (5, 6) := Prod.ext h1 h2
        exact h56_not_M (hp6_eq56 ▸ hp6_mem)
      exact ⟨h2, by omega⟩
  have hp56_ne : p5 ≠ p6 := fun h => by have := congrArg Prod.snd h; omega
  have hrem_card : (M.toFinset \ {p5, p6}).card = 1 := by
    have hsub : ({p5, p6} : Finset (Nat × Nat)) ⊆ M.toFinset := by
      intro p hp; rcases mem_insert.mp hp with rfl | h1
      · exact List.mem_toFinset.mpr hp5_mem
      · rw [mem_singleton.mp h1]; exact List.mem_toFinset.mpr hp6_mem
    have hu := sdiff_union_of_subset hsub
    have hc := card_union_of_disjoint (sdiff_disjoint (s := ({p5, p6} : Finset (Nat × Nat))) (t := M.toFinset))
    rw [hu, List.toFinset_card_of_nodup hM_nd, hM_len, card_pair hp56_ne] at hc; omega
  obtain ⟨p3, hp3_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hp3_in : p3 ∈ M.toFinset \ {p5, p6} := by rw [hp3_eq]; simp
  have hp3_mem : p3 ∈ M := List.mem_toFinset.mp (mem_sdiff.mp hp3_in).1
  have hp3_ne5 : p3 ≠ p5 := fun h => (mem_sdiff.mp hp3_in).2 (by simp [h])
  have hp3_ne6 : p3 ≠ p6 := fun h => (mem_sdiff.mp hp3_in).2 (by simp [h])
  have hp3_all := allPairs_mem.mp (List.mem_filter.mp hp3_mem).1
  have hp3_lt5 : p3.1 < p3.2 ∧ p3.2 < 5 := by
    have hno5 : p3.1 ≠ 5 ∧ p3.2 ≠ 5 := by
      constructor <;> intro h
      · have hm : p3 ∈ M.filter (fun p => p.1 == 5 || p.2 == 5) := List.mem_filter.mpr ⟨hp3_mem, by simp [h]⟩
        rw [hp5_eq, List.mem_singleton] at hm; exact hp3_ne5 hm
      · have hm : p3 ∈ M.filter (fun p => p.1 == 5 || p.2 == 5) := List.mem_filter.mpr ⟨hp3_mem, by simp [h]⟩
        rw [hp5_eq, List.mem_singleton] at hm; exact hp3_ne5 hm
    have hno6 : p3.1 ≠ 6 ∧ p3.2 ≠ 6 := by
      constructor <;> intro h
      · have hm : p3 ∈ M.filter (fun p => p.1 == 6 || p.2 == 6) := List.mem_filter.mpr ⟨hp3_mem, by simp [h]⟩
        rw [hp6_eq, List.mem_singleton] at hm; exact hp3_ne6 hm
      · have hm : p3 ∈ M.filter (fun p => p.1 == 6 || p.2 == 6) := List.mem_filter.mpr ⟨hp3_mem, by simp [h]⟩
        rw [hp6_eq, List.mem_singleton] at hm; exact hp3_ne6 hm
    omega
  set M3 : List (Nat × Nat) := [(p5.1, 5), (p6.1, 6), (p3.1, p3.2)]
  have hM_eq_M3 : M.toFinset = M3.toFinset := by
    have hsub : ({p5, p6} : Finset (Nat × Nat)) ⊆ M.toFinset := by
      intro p hp; rcases mem_insert.mp hp with rfl | h1
      · exact List.mem_toFinset.mpr hp5_mem
      · rw [mem_singleton.mp h1]; exact List.mem_toFinset.mpr hp6_mem
    rw [← sdiff_union_of_subset hsub, hp3_eq]
    have hp5_p : p5 = (p5.1, 5) := Prod.ext rfl hp5_snd.1
    have hp6_p : p6 = (p6.1, 6) := Prod.ext rfl hp6_snd.1
    have hp3_p : p3 = (p3.1, p3.2) := rfl
    ext p; simp only [M3, mem_union, mem_insert, mem_singleton, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false]
    rw [hp5_p, hp6_p]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  have hM3_nd : M3.Nodup := by
    simp only [M3, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.nodup_nil, and_true, not_or, not_and]
    exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, ⟨fun _ => by omega, id⟩⟩
  have hdegOk : degOkB px0 py0 M3 = true := by
    unfold degOkB
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    have hlen_eq : (M3.filter (fun p => p.1 == t || p.2 == t)).length =
        (M.filter (fun p => p.1 == t || p.2 == t)).length := by
      rw [← List.toFinset_card_of_nodup (hM3_nd.filter _),
          ← List.toFinset_card_of_nodup (hM_nd.filter _)]
      congr 1; ext p
      simp only [List.mem_toFinset, List.mem_filter]
      have : p ∈ M3 ↔ p ∈ M := by
        rw [← List.mem_toFinset, ← List.mem_toFinset, hM_eq_M3]
      rw [this]
    rw [hlen_eq, hM_deg t ht, beq_iff_eq]
  -- Apply classify_all_three!
  have hhits : hitsOrbitB px0 py0 M3 = true := by
    have h1 := List.all_eq_true.mp classify_all_three (px0, py0) hxy0
    have h2 := List.all_eq_true.mp h1 p5.1 (List.mem_range.mpr hp5_snd.2)
    have h3 := List.all_eq_true.mp h2 p6.1 (List.mem_range.mpr hp6_snd.2)
    have h4 := List.all_eq_true.mp h3 p3.1 (List.mem_range.mpr (by omega))
    have h5 := List.all_eq_true.mp h4 p3.2 (List.mem_range.mpr hp3_lt5.2)
    have hcond : (p3.1 < p3.2 && degOkB px0 py0 M3) = true := by simp [hp3_lt5.1, hdegOk]
    simpa [M3, hcond] using h5
  unfold hitsOrbitB at hhits
  rw [List.any_eq_true] at hhits
  obtain ⟨f, hfmem, hoex⟩ := hhits
  rw [List.any_eq_true] at hoex
  obtain ⟨o, homem, hmatch⟩ := hoex
  -- Extract validity of f from symList_valid
  have hfv := List.all_eq_true.mp symList_valid f hfmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hfv
  obtain ⟨⟨⟨⟨hflen, hflt7⟩, hflt5⟩, hf56⟩, hfinj_nat⟩ := hfv
  let fFin : Fin 7 → Fin 7 := fun i => natToFin7 (applySym f i.val)
  have hfFin_inj : Function.Injective fFin := by
    intro i j heq
    have h1 : applySym f i.val = applySym f j.val :=
      (natToFin7_inj (hflt7 i.val i.isLt) (hflt7 j.val j.isLt)).mp heq
    have h2 := hfinj_nat i.val i.isLt j.val j.isLt
    have h3 : (i.val == j.val) = true := by rw [← h2]; simp [h1]
    exact Fin.ext (beq_iff_eq.mp h3)
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective fFin (Finite.injective_iff_bijective.mp hfFin_inj)
  have hσ_app : ∀ i : Nat, i < 7 → σ (natToFin7 i) = natToFin7 (applySym f i) := by
    intro i hi
    change fFin (natToFin7 i) = _
    simp [fFin, natToFin7, Nat.mod_eq_of_lt hi]
  have hmap_list : ∀ l : List Nat, (∀ a ∈ l, a < 7) →
      (listToFinset7 l).map σ.toEmbedding = listToFinset7 (l.map (applySym f)) := by
    intro l hl
    ext b
    simp only [mem_map, Equiv.coe_toEmbedding, listToFinset7, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨applySym f a, ⟨a, ha, rfl⟩, (hσ_app a (hl a ha)).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨natToFin7 a, ⟨a, ha, rfl⟩, hσ_app a (hl a ha)⟩
  have hsame_list : ∀ l1 l2 : List Nat, (∀ a ∈ l1, a < 7) → (∀ a ∈ l2, a < 7) →
      sameSetNat l1 l2 = true → listToFinset7 l1 = listToFinset7 l2 := by
    intro l1 l2 hl1 hl2 hss
    simp only [sameSetNat, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hss
    ext b
    have hb : natToFin7 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    rw [← hb, mem_listToFinset7 hl1 b.isLt, mem_listToFinset7 hl2 b.isLt]
    simp only [List.contains_eq_mem, decide_eq_true_eq]
    exact ⟨hss.1 b.val, hss.2 b.val⟩
  have ho_valid : (∀ a ∈ o.1, a < 7) ∧ (∀ a ∈ o.2.1, a < 7) ∧
      (∀ p ∈ o.2.2, p.1 < p.2 ∧ p.2 < 7) := by
    simp only [canonOrbitList, List.mem_cons, List.not_mem_nil, or_false] at homem
    rcases homem with rfl | rfl | rfl | rfl | rfl <;> decide
  have hPz' : relabel σ P z = listToFinset7 [0, 1, 2, 3, 4] := by
    rw [relabel, hPz, hmap_list _ (by decide)]
    apply hsame_list _ _
    · intro a ha; rw [List.mem_map] at ha; rcases ha with ⟨i, hi, rfl⟩
      have hi5 : i < 5 := by simp at hi; omega
      have := hflt5 i hi5; omega
    · decide
    · -- [0,1,2,3,4].map (applySym f) is a permutation of [0,1,2,3,4]
      simp only [sameSetNat, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
        decide_eq_true_eq, List.mem_map]
      constructor
      · rintro a ⟨i, hi, rfl⟩
        have hi5 : i < 5 := by simp at hi; omega
        have := hflt5 i hi5
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      · intro b hb
        have hb5 : b < 5 := by simp at hb; omega
        -- Since f maps {0..4} injectively into {0..4}, it's surjective onto {0..4}!
        have hsurj5 : ((Finset.range 5).image (applySym f)) = Finset.range 5 := by
          apply eq_of_subset_of_card_le
          · intro a ha; obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
            exact mem_range.mpr (hflt5 i (mem_range.mp hi))
          · rw [card_image_of_injOn]
            intro i hi j hj heq
            have h2 := hfinj_nat i (by have := mem_range.mp hi; omega) j (by have := mem_range.mp hj; omega)
            have h3 : (i == j) = true := by rw [← h2]; simp [heq]
            exact beq_iff_eq.mp h3
        have hmem : b ∈ (Finset.range 5).image (applySym f) := hsurj5.symm ▸ mem_range.mpr hb5
        obtain ⟨i, hi, hieq⟩ := mem_image.mp hmem
        have hi5 := mem_range.mp hi
        exact ⟨i, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hieq⟩
  have hPw' : relabel σ P w = pairToFinset7 (5, 6) := by
    rw [relabel, hPw, pairToFinset7]
    ext b; simp only [mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding]
    have h5 : σ (natToFin7 5) = natToFin7 (applySym f 5) := hσ_app 5 (by omega)
    have h6 : σ (natToFin7 6) = natToFin7 (applySym f 6) := hσ_app 6 (by omega)
    rcases hf56 with ⟨f5, f6⟩ | ⟨f5, f6⟩
    · rw [f5] at h5; rw [f6] at h6
      constructor
      · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h5; exact Or.inr h6
      · rintro (rfl | rfl); exact ⟨natToFin7 5, Or.inl rfl, h5⟩; exact ⟨natToFin7 6, Or.inr rfl, h6⟩
    · rw [f5] at h5; rw [f6] at h6
      constructor
      · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inr h5; exact Or.inl h6
      · rintro (rfl | rfl); exact ⟨natToFin7 6, Or.inr rfl, h6⟩; exact ⟨natToFin7 5, Or.inl rfl, h5⟩
  have hmap_pair : ∀ p ∈ allPairs,
      (pairToFinset7 p).map σ.toEmbedding = pairToFinset7 (applySymPair f p) := by
    intro p hp
    have ⟨h12, h27⟩ := allPairs_mem.mp hp
    have h1 := hσ_app p.1 (by omega)
    have h2 := hσ_app p.2 h27
    unfold applySymPair pairToFinset7
    ext b; simp only [mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding]
    split_ifs
    · constructor
      · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h1; exact Or.inr h2
      · rintro (rfl | rfl); exact ⟨natToFin7 p.1, Or.inl rfl, h1⟩; exact ⟨natToFin7 p.2, Or.inr rfl, h2⟩
    · constructor
      · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inr h1; exact Or.inl h2
      · rintro (rfl | rfl); exact ⟨natToFin7 p.2, Or.inr rfl, h2⟩; exact ⟨natToFin7 p.1, Or.inl rfl, h1⟩
  have hMiss_match : sameSetPairs (M3.map (applySymPair f)) o.2.2 = true :=
    (Bool.and_eq_true _ _).mp hmatch |>.2
  have hMiss' : ∀ p ∈ allPairs,
      (∃ i ∈ V2 (relabel σ P), relabel σ P i = pairToFinset7 p) ↔ !o.2.2.contains p := by
    intro p hp
    have ⟨h12, h27⟩ := allPairs_mem.mp hp
    -- Pull p back along σ⁻¹!
    set q1 := (σ.symm (natToFin7 p.1)).val
    set q2 := (σ.symm (natToFin7 p.2)).val
    have hq1lt : q1 < 7 := (σ.symm (natToFin7 p.1)).isLt
    have hq2lt : q2 < 7 := (σ.symm (natToFin7 p.2)).isLt
    set q : Nat × Nat := if q1 < q2 then (q1, q2) else (q2, q1)
    have hq_ne : q1 ≠ q2 := by
      intro h; have hfin : σ.symm (natToFin7 p.1) = σ.symm (natToFin7 p.2) := Fin.ext h
      have := (natToFin7_inj (by omega) h27).mp (σ.symm.injective hfin); omega
    have hq_all : q ∈ allPairs := allPairs_mem.mpr (by dsimp only [q]; split_ifs <;> omega)
    have hq_map : applySymPair f q = p := by
      have hfq : pairToFinset7 (applySymPair f q) = pairToFinset7 p := by
        rw [← hmap_pair q hq_all]
        have hqp : pairToFinset7 q = {σ.symm (natToFin7 p.1), σ.symm (natToFin7 p.2)} := by
          have e1 : natToFin7 q1 = σ.symm (natToFin7 p.1) := Fin.ext (Nat.mod_eq_of_lt hq1lt)
          have e2 : natToFin7 q2 = σ.symm (natToFin7 p.2) := Fin.ext (Nat.mod_eq_of_lt hq2lt)
          dsimp only [q]
          split_ifs
          · simp only [pairToFinset7, e1, e2]
          · simp only [pairToFinset7, e1, e2, pair_comm]
        rw [hqp]
        ext b; simp only [mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding, pairToFinset7]
        constructor
        · rintro ⟨a, rfl | rfl, rfl⟩
          · exact Or.inl (σ.apply_symm_apply _)
          · exact Or.inr (σ.apply_symm_apply _)
        · rintro (rfl | rfl)
          · exact ⟨σ.symm (natToFin7 p.1), Or.inl rfl, σ.apply_symm_apply _⟩
          · exact ⟨σ.symm (natToFin7 p.2), Or.inr rfl, σ.apply_symm_apply _⟩
      have hq_valid : (applySymPair f q).1 < (applySymPair f q).2 ∧ (applySymPair f q).2 < 7 := by
        have hqlt := allPairs_mem.mp hq_all
        have hfa := hflt7 q.1 (by omega)
        have hfb := hflt7 q.2 hqlt.2
        have hne : applySym f q.1 ≠ applySym f q.2 := by
          intro h; have := hfinj_nat q.1 (by omega) q.2 hqlt.2
          have h3 : (q.1 == q.2) = true := by rw [← this]; simp [h]
          have := beq_iff_eq.mp h3; omega
        dsimp only [applySymPair]; split_ifs <;> omega
      exact (pairToFinset7_inj hq_valid ⟨h12, h27⟩).mp hfq
    have hq_iff : (∃ i ∈ V2 (relabel σ P), relabel σ P i = pairToFinset7 p) ↔
        (∃ i ∈ V2 P, P i = pairToFinset7 q) := by
      rw [relabel_V2]
      constructor
      · rintro ⟨i, hi, hPi⟩
        refine ⟨i, hi, ?_⟩
        have h1 : (P i).map σ.toEmbedding = (pairToFinset7 q).map σ.toEmbedding := by
          rw [hmap_pair q hq_all, hq_map]; exact hPi
        ext a
        have hm : σ a ∈ (P i).map σ.toEmbedding ↔ σ a ∈ (pairToFinset7 q).map σ.toEmbedding := by rw [h1]
        simpa using hm
      · rintro ⟨i, hi, hPi⟩
        exact ⟨i, hi, by rw [relabel, hPi, hmap_pair q hq_all, hq_map]⟩
    rw [hq_iff]
    have hnotM : (∃ i ∈ V2 P, P i = pairToFinset7 q) ↔ q ∉ M := by
      simp only [M, List.mem_filter, hq_all, true_and, pres, Bool.not_eq_true',
        decide_eq_false_iff_not, not_not]
    rw [hnotM]
    have hM_o : q ∈ M ↔ p ∈ o.2.2 := by
      have hss := hMiss_match
      simp only [sameSetPairs, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
        decide_eq_true_eq] at hss
      have hqM3 : q ∈ M ↔ q ∈ M3 := by rw [← List.mem_toFinset, ← List.mem_toFinset, hM_eq_M3]
      rw [hqM3]
      constructor
      · intro hq3
        have hp_img : p ∈ M3.map (applySymPair f) := hq_map ▸ List.mem_map.mpr ⟨q, hq3, rfl⟩
        exact hss.1 p hp_img
      · intro hpo
        obtain ⟨q', hq'3, hq'eq⟩ := List.mem_map.mp (hss.2 p hpo)
        have hq'M : q' ∈ M := by rw [← List.mem_toFinset, hM_eq_M3, List.mem_toFinset]; exact hq'3
        have hq'all := (List.mem_filter.mp hq'M).1
        have hq_eq : q' = q := by
          have hp_eq : (pairToFinset7 q').map σ.toEmbedding = (pairToFinset7 q).map σ.toEmbedding := by
            rw [hmap_pair q' hq'all, hmap_pair q hq_all, hq'eq, hq_map]
          have hset_eq : pairToFinset7 q' = pairToFinset7 q := by
            ext a
            have hm : σ a ∈ (pairToFinset7 q').map σ.toEmbedding ↔ σ a ∈ (pairToFinset7 q).map σ.toEmbedding := by rw [hp_eq]
            simpa using hm
          exact (pairToFinset7_inj (allPairs_mem.mp hq'all) (allPairs_mem.mp hq_all)).mp hset_eq
        exact hq_eq ▸ hq'3
    simp only [hM_o, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  -- Check degree properties for relabel σ P
  have hDegW' : ∀ i ∈ V2 (relabel σ P), relabel σ P i = pairToFinset7 (5, 6) →
      dV2 G (relabel σ P) i = 4 := by
    intro i hi hPi
    rw [relabel_V2] at hi
    rw [relabel_dV2]
    have hiw : i = w := by
      apply relabel_inj σ P hInj
      · exact by simp [relabel, (mem_filter.mp hi).2]
      · exact by simp [relabel, (mem_filter.mp hwV2).2]
      · exact hPi.trans hPw'.symm
    exact hiw ▸ hDegW
  have hDeg56' : ∀ i ∈ V2 (relabel σ P), ((5 : Fin 7) ∈ relabel σ P i ∨ (6 : Fin 7) ∈ relabel σ P i) →
      relabel σ P i ≠ pairToFinset7 (5, 6) → dV2 G (relabel σ P) i = 5 := by
    intro i hi hm56 hne
    rw [relabel_V2] at hi
    rw [relabel_dV2]
    have hiw : i ≠ w := fun h => hne (h ▸ hPw')
    have hm_old : (5 : Fin 7) ∈ P i ∨ (6 : Fin 7) ∈ P i := by
      have h5 : σ (natToFin7 5) = natToFin7 (applySym f 5) := hσ_app 5 (by omega)
      have h6 : σ (natToFin7 6) = natToFin7 (applySym f 6) := hσ_app 6 (by omega)
      rcases hm56 with h | h
      · obtain ⟨a, ha, ha5⟩ := mem_map.mp h
        have ha5' : σ a = natToFin7 5 := ha5
        rcases hf56 with ⟨f5, f6⟩ | ⟨f5, f6⟩
        · have : a = 5 := σ.injective (by change σ a = σ (natToFin7 5); rw [ha5', h5, f5])
          exact Or.inl (this ▸ ha)
        · have : a = 6 := σ.injective (by change σ a = σ (natToFin7 6); rw [ha5', h6, f6])
          exact Or.inr (this ▸ ha)
      · obtain ⟨a, ha, ha6⟩ := mem_map.mp h
        have ha6' : σ a = natToFin7 6 := ha6
        rcases hf56 with ⟨f5, f6⟩ | ⟨f5, f6⟩
        · have : a = 6 := σ.injective (by change σ a = σ (natToFin7 6); rw [ha6', h6, f6])
          exact Or.inr (this ▸ ha)
        · have : a = 5 := σ.injective (by change σ a = σ (natToFin7 5); rw [ha6', h5, f5])
          exact Or.inl (this ▸ ha)
    exact hDeg56 i hi hm_old hiw
  -- Split on whether (px', py') = (o.1, o.2.1) or swapped (o.2.1, o.1)!
  have hxy_match := (Bool.and_eq_true _ _).mp hmatch |>.1
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hxy_match
  have hpx_map_lt : ∀ a ∈ px0.map (applySym f), a < 7 := by
    intro a ha; rw [List.mem_map] at ha; rcases ha with ⟨b, hb, rfl⟩; exact hflt7 b (hpx0_lt b hb)
  have hpy_map_lt : ∀ a ∈ py0.map (applySym f), a < 7 := by
    intro a ha; rw [List.mem_map] at ha; rcases ha with ⟨b, hb, rfl⟩; exact hflt7 b (hpy0_lt b hb)
  rcases hxy_match with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
  · refine ⟨o, homem, ⟨⟨G, inferInstance, relabel σ P, x, y, z, hTri,
      fun i => by simp [relabel, hCard i], relabel_disj σ P hDisj,
      by rw [relabel_V2, hV2], relabel_inj σ P hInj, hxy, hxz, hyz,
      by rw [relabel_Vplus, hVp],
      by rw [relabel, hPx, hmap_list _ hpx0_lt]; exact hsame_list _ _ hpx_map_lt ho_valid.1 hx_eq,
      by rw [relabel, hPy, hmap_list _ hpy0_lt]; exact hsame_list _ _ hpy_map_lt ho_valid.2.1 hy_eq,
      hPz', hMiss', relabel_fourEq σ P hFourEq,
      fun i hi => by rw [relabel_V2] at hi; rw [relabel_dV2, relabel_dVp]; exact hDegPair i hi,
      hDegW', hDeg56', by rw [relabel_dV2]; exact hDegX, by rw [relabel_dV2]; exact hDegY⟩⟩⟩
  · refine ⟨o, homem, ⟨⟨G, inferInstance, relabel σ P, y, x, z, hTri,
      fun i => by simp [relabel, hCard i], relabel_disj σ P hDisj,
      by rw [relabel_V2, hV2], relabel_inj σ P hInj, hxy.symm, hyz, hxz,
      by rw [relabel_Vplus, hVp]; ext t; simp; tauto,
      by rw [relabel, hPy, hmap_list _ hpy0_lt]; exact hsame_list _ _ hpy_map_lt ho_valid.1 hy_eq,
      by rw [relabel, hPx, hmap_list _ hpx0_lt]; exact hsame_list _ _ hpx_map_lt ho_valid.2.1 hx_eq,
      hPz', hMiss', relabel_fourEq σ P hFourEq,
      fun i hi => by rw [relabel_V2] at hi; rw [relabel_dV2, relabel_dVp]; exact hDegPair i hi,
      hDegW', hDeg56', by rw [relabel_dV2]; exact hDegY, by rw [relabel_dV2]; exact hDegX⟩⟩⟩

end RelabelAndClassify



section MainReduction

lemma to_canon_orbit (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (P : Fin 21 → Finset (Fin 7))
    (hTri : G.CliqueFree 3) (hCard : ∀ i, 2 ≤ (P i).card)
    (hDisj : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hHall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (hV2 : (V2 P).card = 18) (hInj : Set.InjOn P {i | (P i).card = 2})
    (hSumLo : 45 ≤ ∑ i, (P i).card) (hSumHi : ∑ i, (P i).card ≤ 49) :
    ∃ o ∈ canonOrbitList, Nonempty (CanonOrbit o.1 o.2.1 o.2.2) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hVp, hx4, hy4, hz5⟩ :=
    must_be_445 P hTri hCard hDisj hHall hV2 hInj hSumLo hSumHi
  obtain ⟨hallSat, hFourEq, hDegX, hDegY, u, v, huv, huv_eq, hux, hvx, huy, hvy,
      w, hwV2, hPw, hDegW, hDeg56⟩ :=
    structural_445 P hTri hCard hDisj hHall hV2 hInj hxy hxz hyz hVp hx4 hy4 hz5
  obtain ⟨σ, hσu, hσv, hPz', hPx', hPy'⟩ :=
    normalize_to_three P hx4 hy4 hz5 huv huv_eq hux hvx huy hvy
  let P' := relabel σ P
  have hV2' : (V2 P').card = 18 := by rw [relabel_V2, hV2]
  have hInj' : Set.InjOn P' {i | (P' i).card = 2} := relabel_inj σ P hInj
  have hVp' : Vplus P' = {x, y, z} := by rw [relabel_Vplus, hVp]
  have hallSat' : ∀ t : Fin 7, (Star P' t).card = 7 := by
    intro t
    have : t = σ (σ.symm t) := (σ.apply_symm_apply t).symm
    rw [this, relabel_Star]
    exact hallSat (σ.symm t)
  have hFourEq' := relabel_fourEq σ P hFourEq
  have hDegPair' : ∀ i ∈ V2 P', dV2 G P' i + dVp G P' i ≤ 5 := by
    intro i hi; rw [relabel_V2] at hi; rw [relabel_dV2, relabel_dVp]
    exact deg_pair_le_five P hTri hDisj hHall i hi
  have hDegX' : 2 ≤ dV2 G P' x := by rw [relabel_dV2]; exact hDegX
  have hDegY' : 2 ≤ dV2 G P' y := by rw [relabel_dV2]; exact hDegY
  have hwV2' : w ∈ V2 P' := by rw [relabel_V2]; exact hwV2
  have hPw' : P' w = pairToFinset7 (5, 6) := by
    dsimp only [P', relabel]; rw [hPw]
    ext t; simp only [mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding, pairToFinset7]
    have h5 : natToFin7 5 = (5 : Fin 7) := rfl
    have h6 : natToFin7 6 = (6 : Fin 7) := rfl
    rw [h5, h6]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl hσu; exact Or.inr hσv
    · rintro (rfl | rfl); exact ⟨u, Or.inl rfl, hσu⟩; exact ⟨v, Or.inr rfl, hσv⟩
  have hDegW' : dV2 G P' w = 4 := by rw [relabel_dV2]; exact hDegW
  have hDeg56' : ∀ i ∈ V2 P', ((5 : Fin 7) ∈ P' i ∨ (6 : Fin 7) ∈ P' i) → i ≠ w → dV2 G P' i = 5 := by
    intro i hi h56 hne
    rw [relabel_V2] at hi; rw [relabel_dV2]
    have hold : u ∈ P i ∨ v ∈ P i := by
      rcases h56 with h | h
      · obtain ⟨a, ha, ha5⟩ := mem_map.mp h
        have : a = u := σ.injective (ha5.trans hσu.symm)
        exact Or.inl (this ▸ ha)
      · obtain ⟨a, ha, ha6⟩ := mem_map.mp h
        have : a = v := σ.injective (ha6.trans hσv.symm)
        exact Or.inr (this ▸ ha)
    exact hDeg56 i hi hold hne
  rcases hPy' with hPy1 | hPy2 | hPy3
  · exact to_canon_from_three P' hTri (fun i => by simp [P', relabel, hCard i])
      (relabel_disj σ P hDisj) hV2' hInj' hxy hxz hyz hVp' (by simp)
      hPx' hPy1 hPz' hallSat' hFourEq' hDegPair' hDegX' hDegY' hwV2' hPw' hDegW' hDeg56'
  · exact to_canon_from_three P' hTri (fun i => by simp [P', relabel, hCard i])
      (relabel_disj σ P hDisj) hV2' hInj' hxy hxz hyz hVp' (by simp)
      hPx' hPy2 hPz' hallSat' hFourEq' hDegPair' hDegX' hDegY' hwV2' hPw' hDegW' hDeg56'
  · exact to_canon_from_three P' hTri (fun i => by simp [P', relabel, hCard i])
      (relabel_disj σ P hDisj) hV2' hInj' hxy hxz hyz hVp' (by simp)
      hPx' hPy3 hPz' hallSat' hFourEq' hDegPair' hDegX' hDegY' hwV2' hPw' hDegW' hDeg56'

lemma refute_of_tree {px py : List Nat} {miss : List (Nat × Nat)}
    (hpx : ∀ t ∈ px, t < 7) (hpy : ∀ t ∈ py, t < 7)
    (hv2len : (buildV2 miss).length = 18)
    (hedlen : (buildEdges (buildV2 miss)).length < 256)
    (t : PTree)
    (hchk : checkPTree (ofList (buildConstraints px py miss)) (const4 none) t = true)
    (c : CanonOrbit px py miss) : False := by
  obtain ⟨x, hx⟩ := buildConstraints_sat hpx hpy hv2len hedlen c
  exact checkPTree_sound (ofList_sat x _ hx) (consistent_const4 x) hchk

end MainReduction
section Refutations

def tree_orbit0 : PTree :=
  (.u [1028,1334,2070,2360,2600,2874,3133] (.b 5 (.b 7 (.b 4 (.u [3866,18836,16019,16023,18956,5165] (.b 63 (.b 46 (.b 16 (.b 38 (.b 15 (.u [6448] (.b 66 (.b 1 (.u [17000,11893,17258,12383,16384,275,19280,10341,10353,19538,27968,28228,33343,27758,9305,30346,33347,33351,33353,28538,13953,13959,38521,38525] (.b 3 (.b 12 (.u [3370,39778,8779] (.c 155)) (.u [3627,39778,8779] (.c 155))) (.u [3609,3627,39778,8779] (.c 155)))) (.u [805] (.b 52 (.u [11636] (.b 23 (.u [5440] (.b 8 (.u [5954,18438,3609,3627,21538,7751,24628,8265,33343,27758,28538,13953,13959,33349,34673,34675,34679,31874,14461,14477] (.c 155)) (.u [6211] (.b 17 (.u [7494,21528,3591,3627,24628,8265,33343,28538,13953,13959,28996] (.c 130)) (.u [7751] (.b 14 (.u [4414,22160,33349,29062,13947,13953,33353,36750,14985,37712,10341,10353,31082,12383,16384,275,19538,10855,20244,1831,23128,9327,23386,36211,36237] (.b 3 (.b 12 (.u [3370,39778,8779] (.c 155)) (.u [3627,39778,8779] (.c 155))) (.u [3609,3627,39778,8779] (.c 155)))) (.u [4671,27758,34673,34675,11092,34679,12640,31874,14461,14477,34681,13164,38965,8008,24618,3591,3609,33349,29062,13947,13953] (.c 155)))))))) (.u [5697,28016,10321,10341,19218,257,16478,12395,29774,9819,30608,15499,31112,34671,9048,34675,34679,34681,31612,14467,35651,35719,28996,7219] (.c 145)))) (.u [11893,28228,7219,22606,9819,24968,14991,30608,15499,36935,36993,28736,33343,27758,9305,33347,33353,28538,13959,35428,10321,10353] (.b 37 (.u [29268,11379,32140,14461,14467,31862,12897,30038,8803] (.c 155)) (.u [8791,8803,30048,12919,31874,14461,14477] (.c 155))))))) (.u [15499,15505,22044,4671,27758,9305,30302,12395,17154,805,30554,9807,22578,7237,28276,11881,29776,10341,10353,31112,14991,31334,10835,34675,34679,31874,14461,34681] (.c 149)))) (.u [6705,22308,771,17000,11893,17258,12383,28228,7219,24968,14991,25134,5697,28016,10321,29774,9819,30608,15493,15499,30296,9327,27710,33347,33351,28800,13947,13959,37495,37507] (.b 3 (.b 12 (.u [3370,39778,8779] (.c 155)) (.u [3627,39778,8779] (.c 155))) (.u [3609,3627,39778,8779] (.c 155))))) (.u [9305,9327,23078,1813,27710,4637,20326,10835,19474,257,16478,12395,17154,805] (.b 8 (.u [5954,16736,12919,18438,3609,3627,24628,8265,33345,28016,10321,29774,9819,30608,15493,21538,7751,28800,13947,13959,33349,28276,34675,34681,31612,14467,14477] (.c 155)) (.u [6211] (.b 17 (.u [7494,20588,13433,31612,14467,14477,33345,28016,10321,29774,9819,30608,15493,21528,3591,3627,24628,8265,33349,28276,29062,13947,13953] (.c 155)) (.u [7751] (.b 23 (.u [5440,33349,28276,11881,29062,13947,13953,33353,7988] (.b 42 (.u [11122,29258,8791,8803,30828,13433,31612,14467,34673,31862] (.c 135)) (.u [11379] (.b 37 (.b 43 (.u [8546] (.b 15 (.u [6448,22160,15493,15499,30048,12919,37007,14728,35685,37712,10353,31874,14461,14477] (.c 155)) (.u [6705,25230,14985,31076,10321,10353,29774,9819,30608,15493,30048,12919,31874,14461,14477] (.c 155)))) (.u [8803,30828,13433,31612,14467,14477,39009,12662,34673,39045] (.c 155))) (.u [8791,8803,30828,39009,30084] (.c 152)))))) (.u [5697,28016,10321,10341,28800,13947,13959,28996,7219,22606,9819,24968,30608,15493,15499] (.c 138))))))))) (.u [7219,7237,24968,14991,28276,11881,16898,805,22606,9819,30608,15493,15499,31334,10835] (.b 3 (.u [18448,6211,29062,13947,35673,30302,35685,38521,38525,31598,9293,22320,6687,34673,10064,27968,5679,34675,34679,31874,14477,35868,4671,28488] (.c 148)) (.u [3609,3627,21538,7751,24628,8265] (.b 0 (.u [16478,38521,38525,31598,9293,22320,34673,27968,5679,34675,34679,31874,14477,35868,4671,28538,13953] (.c 143)) (.u [275] (.b 8 (.u [5954,35673,30302,35685,38521,38525,31598,9293,22320,6687,19280,10353,27968,33343,28538] (.c 148)) (.u [6211,29062,13947,13953,28736,5679,25136,6687,19280,10341,35673,30302,36684,9327,38521,31612] (.c 150))))))))) (.u [11881,11893,16898,805,28228,7201,7219,22606,9819,24968,14991,31334,10835,19474,257,16478] (.b 8 (.u [5954,18438,3609,3627,24628,8265,33343,28538,13953,33345,28742] (.c 130)) (.u [6211] (.b 10 (.b 15 (.u [6448] (.b 14 (.u [4414,22160,33345,5422,36211,32140] (.c 141)) (.u [4671,27758,9293,9305] (.b 3 (.b 12 (.b 17 (.u [7494,21636,15499,33345,28016,10321,10341,33353,28538,13953,13959] (.c 138)) (.u [7751,36736,13947,28488,8245,22868,11379,32140,33345,5422] (.c 141))) (.u [3627,24628,8265,28538,13953,36678,7715,20588,13433,33345,5422,28016,34675,32140] (.c 141))) (.u [3609,3627,24628,8265,28538,13953,13959,36678,7715,21636,15499,33345,28016,10321,10341] (.c 138)))))) (.u [6705,22348,9305,9327,25134,5697,27710,28016,10321,10341,33351,28800,13947,13959,35466,38521,31612] (.c 150))) (.u [1831,23128,9293,9327,22320,6687,23342,27710,4637,22160,36211,32140] (.c 141))))))) (.u [14985,14991,24882,7201,7237,28276,11869,11881,31334,10835,19474,257,16478,12395,31076,10321,10353,27968,5679,25136,6687,29774,9819,30608,15493,15499] (.b 3 (.u [18448,6211,29062,13947,13953,35673,37704,33343,27758,9293,33351] (.c 143)) (.u [3609,21538,7751] (.b 8 (.u [5954,33343,27758,9293,33353,28538,13953] (.c 143)) (.u [6211,29062,13947,13953,35673,36684,9327,27710,33353] (.c 147)))))))) (.u [4123] (.b 66 (.b 52 (.b 25 (.b 73 (.b 40 (.b 63 (.b 8 (.u [5954,18438,3609,3627,21538,7751,24628,8265,38740,11379,38752,12919,38764,13433] (.b 10 (.u [20068,10353,27968,31874,14461,14477,31598,32116,33343,28538,13953,13959,33349] (.c 155)) (.u [1831] (.b 0 (.u [16478,12395,17154,805,22606,9819,23342,5697,28016,10341,28800,13947,28478,31112,14991,31334,10835,33349,28276,11869,16140,5165,23128,9293,22320,29588] (.c 144)) (.u [275,19230,6705] (.b 1 (.b 6 (.u [19094,16021] (.b 14 (.u [4414,33345,28016,28800,13947,13959,33349,28276,34671,31612,14467,14477] (.c 155)) (.u [4671,27758,9293,28538,13953] (.c 143)))) (.u [5165,23128,9293,9327,24968,14991,25134,5697,27710,28016,28800,13947,13959,31334,10835,19488,7237,28276,31612,14467,14477] (.c 155))) (.u [805,22348,9305,9327,22606,9819,23342,5697,27710,28016,28800,13947,13959,31612,14467,14477,32116,11869,30608,15499,21792,7237] (.c 155)))))))) (.u [6211] (.b 17 (.u [7494,21528,3591,3627,24628,8265,38740,11379,38752,12919,38764,13433] (.b 10 (.u [20068,10353,27968,33343,28538,13953,13959,28996] (.c 130)) (.u [1831] (.b 6 (.u [4908,19094,16021] (.b 0 (.u [16220,11893,16478,12395,17154,805,22606,9819,23342,5697,28016,10341,31112,14991,31334,10835,29516,9305,9327] (.c 134)) (.u [275,19230,6705] (.b 1 (.b 14 (.u [4414,33345,28016,33349,28276,29062,13947,13953,34671,31612,14467,14477] (.c 155)) (.u [4671,27758,9293,9305,28538,13953,13959,28996,7201,19538,10855,21898,31374,14985,33345,28016,10341] (.c 138))) (.u [805,22348,9305,9327,22606,9819,23342,5697,27710,28016,31612,14467,14477,32116,11869,30608,15499,21792,7237,29062,13947,13953] (.c 155)))))) (.u [5165,23128,9293,9327,24968,14991,27710,31334,10835,29588,16023,29774,9819,23342,5697,28016,31612,14467,14477,32116,11869,30608,15499,21792,7237,29062,13947,13953] (.c 155)))))) (.u [7751] (.b 61 (.b 14 (.u [4414] (.b 15 (.u [19218,257,16478,12395,17154,805,22160,15499,21792,7237,22606,9819,28276,11869,16140,5165,24968,29062,13953,28736,5679,23334,1813,20068,10353,33353,37782,37495,31874] (.c 146)) (.u [6705] (.b 6 (.u [4908,19094,16021] (.b 26 (.u [8008,33345,28800,13959,28996] (.c 130)) (.u [8265] (.b 55 (.b 37 (.u [29268,11379] (.b 0 (.u [16220,11893,16478,12395,17154,805,22606,9819,28228,32140,14461,14467,31608,13421,30818,8791,30048,12919,31856,10341,19988,1831,23342,5697,28800,13959] (.c 155)) (.b 16 (.u [6980,21898,15505,33345,28016,28800,13959,37724,11893,32140,14461,14467,31608,13421,30818,8791] (.c 155)) (.u [7237,28276,11869,29062,13953,28736,5679,25230,36684,9305,37776,15499,30302,12395,17154,805,22606,9819,23334,1813,20068,10353,20326,36237] (.b 3 (.u [39722,3609] (.c 155)) (.u [3609,3627] (.c 155))))))) (.u [8791,8803,30048,12919,30828,13433,31612,14467,14477,31856,38997,11122,34677,28228,33345,28800,13959] (.c 155))) (.u [9293,9305,22308,771,17258,12383,29522,10855,30346,31374,14985,36736,13959,28996,33345,28016,10341] (.c 138)))))) (.u [5165,24968,14991,25134,5697,28016,10341,19988,1831,23128,9293,22308,771,17258,12383,16384,275,28800,13959,28996,7201,19538,10855] (.c 122)))))) (.u [4671,27758,9293,9305,28488,8245,24618,3591,3609,38740,11379,38752,12919,38764,13433] (.b 6 (.u [4908,19094,16021,29522,10855,31374,14985] (.b 0 (.u [16220,11893,16478,12395,31076,10353] (.c 134)) (.u [275,19230,6705,22308,771,17258,12383,30346,36736,13959,28996,33345,28016,10341] (.c 138)))) (.u [5165,23078,1813,20068,10353,24968,14991,27968,5679,25136,6687,19218,257,16478,12395,17154,805,22606,9819,31874,14461,14477,32116,11869,30608,15499,21792,7237,29062,13953] (.c 155))))) (.u [13953,13959,28736,5679,28996,7201,21898,15505,33343,27758,9293] (.b 0 (.u [16478,12395,17154,805,22606,9819,23334,1813,20068,10353,30556,11893] (.b 37 (.u [29268,11379,32140,14461,14467,31862,12897,30038,8803] (.c 155)) (.u [8791,8803,30048,12919,31874,14461,14477] (.c 155)))) (.u [275,19230,6705,25230,14985,24876,5133,19094,16021] (.c 143))))))))) (.u [14985,14991,24876,5133,19094,16021,31334,10835,29516,9305,9327,27710,4637] (.b 0 (.u [16220,11893,16478,12395,28228,7201,21898,15505,22046,6705,25134,5697,28016,10341] (.c 121)) (.u [275,19230,6705,19488,7237,25134,5697,28016,10341,28276,11869,31082,12383,30346,15505,30554,9807,34675,34679,34681,31612,14467] (.c 145))))) (.u [10341,10353,19988,1831,27968,5679,23386,9807,22564,771,17258,12383] (.b 8 (.u [5954,17516,13433,18438,3609,3627,21538,7751,33343,27758,9293,9305,23084,5133,19094,16021,29522,10855,31374,14975,24628,8265,28538,13953,13959,33349,28276,34675,34679,31874,14461,14477] (.c 155)) (.u [6211] (.b 14 (.u [4414,33349,28276,29062,13947,13953,33351,7458,33353,7988] (.b 42 (.u [11122,29258,8791,30048,12919,31874,14461,34671,31608] (.c 135)) (.u [11379] (.b 37 (.b 43 (.u [8546,30048,12919,31874,14461,14477,39021,13176,34671,39039] (.c 155)) (.u [8803] (.b 6 (.u [19094,16021] (.b 15 (.u [22160,15499,30296,9293,9327,29522,10855,31374,14975,30828,13433,31612,14467,14477] (.c 155)) (.u [6705,25230,14975,30828,13433,36684,9305,9327,31612,14467,14477] (.c 155)))) (.u [5165,23128,9293,9327,24968,14975,30828,13433,31612,14467,14477] (.c 155))))) (.u [8791,8803,30048,39021,30846] (.c 152)))))) (.u [4671,27758,9293,9305,23084,5133,19094,16021,29522,10855,30346,31374,14975,14985,35462,13947,13953,28488,8245,23648,12919,24618,3591,3609,21538,7751,31874,14461,14477,33349] (.c 155))))))) (.u [16021,16023,18956,5165,24968,14975,14991,31334,10835,29516,9305,9327,23078,1813,20068,10321,10353,27710,4637,27968,5679,25136,6687,22160,15499,21792,7237,28276,11869,33347,29062,13947,33351,33353] (.c 147))) (.u [7201,7237,21898,15505,28276,11869,30554,9807] (.b 42 (.u [11122,34671,34673,34679,31874,14461,31608] (.c 135)) (.u [11379] (.b 48 (.u [12662,30038,8779,8803,34671,27710,4637,22046,6705,34673,27968,5679,25230,14975,30828,13433,31612,14467,14477,33347,29062,13947,13953,35942,10835,19474,257,16140,5165,16478,12395,17154,805,22348,9305,23078,1813,20068,10321,29846,16019] (.c 155)) (.u [12919] (.b 54 (.u [13176,34671,27710,4637,22046,6705,34673,27968,5679,25230,14975,30818,8779,8791,31874,14461,14477,33347,29062,13947,13953,35942,10835,19474,257,16140,5165,16478,12395,17154,805,22348,9305,23078,1813,20068,10321,29846,16019] (.c 155)) (.u [13433] (.b 38 (.b 40 (.u [29846,16019,16021,29522,10855,31374,14975,14985] (.b 6 (.u [4908,16128,275,19230,6705,22308,771,17258,37507,31856,10341,34671,9048,35651,29062] (.c 139)) (.u [5165] (.b 12 (.u [21538,7751] (.b 0 (.u [16478,12395,17154,805,22320,6687,22044,4671,27758,9305,23078,1813,20068,10353,27968,31874,14461,14477,36993] (.b 3 (.u [3370,18448,6211,29062,13947] (.c 155)) (.u [3627,24628,8265,28538,13959] (.c 155)))) (.u [275,19230,6705,36736,13947,13959,28994,6161,18438,3627,24628,8265,28478,4637,20244,1831,23128,9327,31612,14467,14477,31856,33345] (.c 155)))) (.u [3591,3627,18448,6211,24628,8265,29062,13947,13953,28478,4637,20244,1831,23128,9327,31612,14467,14477,31856,35886,5697] (.c 155)))))) (.u [10341,10353,19988,1831,31874,14461,31598,9305,23084,5133,16128,275,19094,19538,10855,31374,14975,14985,31082] (.c 146))) (.u [9305,9327,27710,4637,22046,6705,31612,14467,14477,31856,10321,10341,19988,1831,23084,5133,16128,275,19094,16019,16021,19538,10855,31374,35886,5697,36935,28800] (.c 144))))))))))) (.u [11869,11893,28228,7201,7219,21898,15505,30554,9807,22564,771,17258,12383,16384,275,19538,10855] (.b 8 (.u [5954,33343,27758,9293,9305,33345,28016,10321,10341,19988,1831,23084,5133,19094,16019,18438,3609,21538,7751,28800,13947,28488] (.c 130)) (.u [6211] (.b 10 (.u [20068,10321,10353,19230,6705,20252,27968,5679,25230,36211,32140] (.c 141)) (.u [1831] (.b 15 (.u [19280,10341,10353,22044,4671,27758,9293,9305,23084,5133,19094,27968,33351,33353,28538,13953,13959,35464,37495,31874] (.c 146)) (.u [6705] (.b 17 (.u [7494,19796,11379,32140,33343,4380,33345,5422] (.c 141)) (.u [7751] (.b 23 (.u [5440,25230,33343,4380,36211,32140] (.c 141)) (.u [5697,28016,10321,28800,13947,13959,29846,16019,16021,36941,37007] (.b 6 (.u [37704,8245,23648,12919,33343,4380,27758,34675,32140] (.c 141)) (.u [5165,23128,9327,24968,14975,27710,37495,37507] (.b 3 (.b 12 (.u [3370,39778,8779] (.c 155)) (.u [3627,39778,8779] (.c 155))) (.u [3609,3627,39778,8779] (.c 155))))))))))))))))) (.u [15499,15505,21792,7219,7237,28276,11869,11881,30554,9807,22564,771,17258,12383,30296,9293,9327,27710,4637,22046,6705] (.b 6 (.u [4908,19094,16019,16021,29522,10855,31374,14975,14985] (.b 3 (.u [18448,6211,29062,13947,13953,35685,36678,33345,28016,10321,33353] (.c 147)) (.u [3609,3627,24628,8265] (.b 8 (.u [5954,33345,28016,10321,33351,28800,13947] (.c 147)) (.u [6211,29062,13947,13953,35685,36678,33345,28016,10321] (.c 147)))))) (.u [5165,24968,14975,14991,25134,5697,28016,10321,29846,16019,16021,29522,10855] (.c 122))))))) (.u [5679,5697,28016,10321,10341] (.b 16 (.b 42 (.u [11122,34671,27710,34677,28228,33347,5904,33351,7458,28800,13947,13959,33353,7988,34679,12640,34681,13164,31612,14467,14477,39039,39045,39059,29258,8791,8803] (.c 155)) (.u [11379] (.b 48 (.u [12662,34671,34677,32140,14461,31608] (.c 135)) (.u [12919] (.b 54 (.u [13176,34671,27710,34677,28228,32140,14461,14467,33347,5904,33351,7458,28800,13947,13959,33353,7988,39039,30818,8779,8791,39045,39059] (.c 155)) (.u [13433] (.b 65 (.b 4 (.u [3866] (.b 1 (.u [17000,11869,11893,17258,12383,28228,7219,32140,14461,31598,9293,9305,30346,15493,15505,30554,9807,29846,16019,37256,14975,14991,25136,6687,19218,257,16140,5165,22044,4671,35651,5904,35719] (.b 3 (.b 12 (.u [3370,21538,7751,28800,13947] (.c 155)) (.u [3627,24628,8265,28538,13953] (.c 155))) (.u [3609,3627,21538,24628] (.c 152)))) (.u [805] (.b 0 (.b 52 (.b 6 (.u [4908,16220,11893,19094,16019,16021,28228,7219,22606,9819,23334,1813,32140,14461,31598,9293,9305,29522,10855,20252,4671,31374,14975,14985,31082,12383,30346,15493,35651,5904,35719] (.b 3 (.b 12 (.u [3370,21538,7751,28800,13947] (.c 155)) (.u [3627,24628,8265,28538,13953] (.c 155))) (.u [3609,3627,21538,24628] (.c 152)))) (.u [5165] (.b 63 (.b 46 (.u [11636,34671,27710,4637,31612,14477] (.b 8 (.u [5954,33349,33351,7458,28800,13947,13959,33353,7988,39045,39059,18438,3609,3627] (.c 155)) (.u [6211] (.b 3 (.b 10 (.u [20326] (.b 12 (.b 15 (.u [22160,15493,21538,7751,28800,13947,13959,28996,7219,22606,9819,24968,14991] (.c 140)) (.u [6705,22348,9305,25230,14985,24882,7237,29062,13947,13953,28742,7715,21636,15499] (.c 138))) (.u [3627,24628,8265,38947,7494,33349,29062,13947,13953,39045,39059] (.c 155)))) (.u [1831,23128,9293,22320,6687,22160,15493,23386,9807,22578,7237,29062,13947,13953,28742,7715,21528,3627,29846,16019] (.c 155))) (.u [3609,3627,24628,38947,21636] (.c 152)))))) (.u [11893,28228,7219,22606,24968,14991,25136,6687,31334,10835,32140,14461,31598,9293,9305,29588,16019,16023,37226,12383,30346,15493,15505,22044,4671,35651,5904,35719] (.b 3 (.b 12 (.u [3370,21538,7751,28800,13947] (.c 155)) (.u [3627,24628,8265,28538,13953] (.c 155))) (.u [3609,3627,21538,24628] (.c 152))))) (.u [14985,14991,24882,7237,25136,6687,28276,31082,12383,31334,10835,34671,27710,4637,22160,15493,15499,30296,9293,29588,16019,16023,29774,9819,31612,14477] (.c 140))))) (.u [11869,11893,16140,5165,28228,7219,22606,9819,23334,1813,24968,14975,14991,25136,6687,30608,15493,15499,32140,14461,31598,9293,9305,30302,12395,37270,16019,16021,29522,10855,20252,4671,37961,28538] (.c 148))) (.u [275,19230,6705,19538,10855,22348,9305,9327,25230,14975,14985,27710,4637,20244,1831,23084,5133,19094,16019,16021,31082,12383,30346,31612] (.c 150)))))) (.u [4123,19988,1831,21898,15493,15505,23386,9807,29846,16019,16021] (.b 0 (.b 1 (.u [17258,12383] (.b 6 (.u [16220,11881,11893,28228,7219,32140,14461,31598,9293,29522,10855,31374,14975,14985] (.c 145)) (.u [5165,23128,9293,9327,29522,31612] (.c 150)))) (.u [805,22578,7237,28276,11869,16140,5165,23128,9293,9327,22320,6687,22044,4671] (.c 108))) (.u [275,19230,6705,19538,25230,14975,14985,31082,12383,37170,7237,28276,34671,31612] (.c 150))))) (.u [14461,14477,31598,32116] (.c 135))))))))) (.u [7219,7237,28276,34671,34675,34679,34681,31612,38483,38495,38539,30296,9293,29588] (.c 150))))) (.u [4637,4671,27758,9293,9305] (.b 25 (.b 42 (.u [11122,34673,27968,34677,28228,33347,5904,33351,7458,33353,7988,28538,13953,13959,34679,12640,31874,14461,14477,34681,13164,39039,39045,39059,29258,8791,8803] (.c 155)) (.u [11379] (.b 48 (.u [12662,34673,27968,34677,28228,32140,14461,14467,33347,5904,33351,7458,33353,7988,28538,13953,13959,34681,13164,39039,39045,30038,8779,8803,39059] (.c 155)) (.u [12919] (.b 54 (.u [13176,34673,31874,14461,14477,32116] (.c 135)) (.u [13433] (.b 62 (.b 6 (.u [4908] (.b 50 (.b 63 (.b 66 (.b 3 (.b 67 (.b 16 (.u [6980] (.b 8 (.u [5954,18578,16021,16023,29522,10855,20244,1831,33345,28016,10321,29774,9819,23342,5647,18696,4123,21898,15505,30556,11881,31374,14985,31082,12383] (.c 149)) (.u [6211] (.b 12 (.u [3370,21538,7751,38965,8008,33345,28016,28800,13947,34677,32140,14467,39059] (.c 155)) (.u [3627,24628,8265,28538,13953,38947,7494,33345,28016,34677,32140,14467,39059] (.c 155)))))) (.u [7237,28276,11869,11881,28994,6161,18578,16021,16023,29522,10855,31374,14985,31082,12383,30346,15505,30554,9807,29776,10353,27968,5647,5679,31874,14477] (.c 140))) (.u [13947,13953,28488,8245,24618,3609,21538,7751,28736,33347,5904,33349,28276,34673,31874,14477,39059] (.c 155))) (.u [3609,3627,21538,7751,24628,8265,28538,13953,13959,28736,38929,5954,33349,28276,34673,31874,14477,39059] (.c 155))) (.u [15499,15505,22046,6705,22308,771,30302,12395,31112,14991,25134,5647,5697,28016,10321,34677,28228,7201,21786,4105,17000,11869,18836,16019,16023,29774,9819] (.c 119))) (.u [14985,14991,31082,12383,30346,15493,15505,22046,6705,25134,5647,5697,16384,275,28016,10321,34677,28228,7201,19538,10855,31336,11869,30554,9807,29846,16019,16021] (.c 149))) (.u [10321,10353,27968,5647,5679,31874,14477,32116,11869,11881,16128,275,19230,6705,22308,771,16904,4123,25230,14975,14985] (.b 8 (.u [5954,33349,33351,33353,28538,13953,13959,35723,36756,16019,16023,18438,3609,3627,29774,9819,30608,15493] (.c 155)) (.u [6211] (.b 3 (.b 10 (.u [20326,10835,19488,7237,29062,13947,13953,28488,8245,24618,3609,29588,16019,16023,29774,9819,30608,15493] (.c 155)) (.u [1831,23386,9807,29846,16019,16021,29522,10855,35984,15493,15499,21792,7237,29062,13947,28488] (.c 148))) (.u [3609,3627,24628,8265,28538,13953,13959,28996,7201,19538,10855,21898,15493,15505] (.c 140)))))))) (.u [5165,23078,1813,20326,10835,24968,14975,14991,29588,16019,16023] (.b 0 (.b 4 (.u [3866] (.b 1 (.u [17000,11869,11893,28228,7201,32140,14467,31856,10321,29774,9819,30608,15493,15499,30302,36143,25136,36935,36993,28736,5647] (.c 149)) (.u [805,22320,6687,22160,15493,15499,22606,9819,30302,12395,37507,14220,31856,10321,10341,34677,28228,7201,36143,38158,5697] (.b 3 (.u [18448,6211,35462,13947,13953,28488,8245,24618,3609] (.c 155)) (.u [3609,3627,21538,7751,24628,8265,28538,13953] (.c 112)))))) (.u [4123,20068,10321,10353,27968,5647,16478,12395,29774,31874] (.c 146))) (.u [275,19488,7237,28276,11869,11881,34673,27968,5647,5679,25136,6687,19280,10341,19994,4105,16898,805,22160,15493,15499,22606,30302,12395,31874] (.c 146))))) (.u [14467,14477,31856,32116] (.c 135))))))))) (.u [7201,7237,28276,34673,34675,34679,31874,37455,37483,37513,31076,10321,29846] (.c 146))))))

set_option maxRecDepth 2048 in
lemma check_orbit0 :
    checkPTree (ofList (buildConstraints [0, 1, 5, 6] [0, 1, 5, 6] [(0, 1), (0, 5), (1, 6)])) (const4 none) tree_orbit0 = true := rfl

lemma refute_orbit0 (c : CanonOrbit [0, 1, 5, 6] [0, 1, 5, 6] [(0, 1), (0, 5), (1, 6)]) : False :=
  refute_of_tree (by decide) (by decide) (by decide) (by decide) tree_orbit0 check_orbit0 c

def tree_orbit1 : PTree :=
  (.u [1028,1286,1336,2072,2858,3647] (.b 17 (.b 26 (.u [7494] (.b 56 (.b 6 (.u [4928] (.b 8 (.u [5954] (.b 9 (.u [6468,34619,34621,34633,28774,12381,27978] (.c 135)) (.u [6725] (.b 54 (.b 55 (.b 18 (.u [8008,34619,27738,9807,34621,28516,10835,34635,27996,12391] (.b 0 (.u [16990,12905,12925,17666,807,23602] (.b 4 (.b 5 (.u [4382,20118,16533,16537,20238,5681,26512,37499,33422] (.c 146)) (.u [38271,38281,33144,11349,30870] (.c 149))) (.u [4125,23180,16019,23326,4619,20118,16533,16537,20238,5681,26512,37499,33422] (.c 146)))) (.u [277,20512,7219,20820,11385,21078,11899,23590,771,17418,4639,17768,12895,12925,23442,16013,23068,4105,4143,33422,14467,14473,33150,13409,13427,31320,9293,9315,32650,14981,32372,13931,21526,1833] (.c 160)))) (.u [8265] (.b 27 (.u [8522,34619,27738,9807,34621,28516,10835,28774,12381] (.b 0 (.u [16654,5681,16990,12905,12925,17666,807,23888,10359,24150,11899,26512,15495,26158,4105,4125,33422,14467,14473,32896,13931,13941,31842,9293,9305,32388,14987,32626,13409,24616,1815] (.c 160)) (.u [277,20512,7219,23590,771,17768,12895,12925] (.b 4 (.b 5 (.u [4382,20118,16533,16537,20238,5681,26512,37499,33422] (.c 146)) (.u [4639,23442] (.b 7 (.u [5424,37499,33422] (.c 146)) (.u [5681,26512,37499,33422] (.c 146))))) (.u [4125,4143,26246,15505,26416,5647,20376,16533,16535,19978,4639,23442,37499,33422] (.c 146)))))) (.u [8779] (.b 40 (.u [10102,23846,771,17768,12895,12925,16896,277,20820,11385] (.b 5 (.u [17510,12381,20118,16533,16537,27962,31058,10853,28476] (.c 135)) (.u [4639,23442,16013] (.b 13 (.u [2362,22650,11863,34621,28516,10835,20512,28774,12381,31128,16533,30540,9305,9315,31328,13427,13439,32650,14981,32372,13931,13953,31878,15505,26416,5647,33160,14467] (.c 152)) (.u [2619,27738,9807,27996,12391,28732,3373] (.b 11 (.u [21348,10835,20512,7219,25982,13409,13427,31128,16533,31320,9293,9315,30550,11899,25648,32650,14981,32372,13931,31878,15505,33422] (.c 146)) (.u [1833] (.b 16 (.u [20562,10853] (.b 38 (.b 7 (.u [20376,16533,30550,11899,33422,14467,14473,33150,13409,13427,31320,9315,32650,14981,32372,13931,31878,40712,4125] (.c 160)) (.u [5681,25722,11863,26512,15495,30612,36479,33160,14467,14479,36481] (.b 44 (.u [9058,31328,13427,32650,14981] (.b 4 (.u [40494,4125] (.c 158)) (.u [4125,4143] (.c 158)))) (.u [9315,31850,13941,32388,14987] (.b 4 (.u [40494,4125] (.c 158)) (.u [4125,4143] (.c 158))))))) (.u [9305,9315,31328,13427,13439,32650,14981,32372,13931,31878,15505,26416,5647,20376,16533,33160,14467,14479,40712,4125] (.c 160)))) (.u [7219,25982,13409,13427,31320,9293,9315,32650,14981,32372,13931,31878,15505,26416,5647,20376,16533,16535,30550,11899,33422,14467,14473] (.c 148)))))))))) (.u [10359] (.b 4 (.b 48 (.b 38 (.b 43 (.u [30612,16535,16537,19978,4639,20238,5681,23442,16013,26512,15495,31320,9315,31850,13941,13953,32388,14987,32626,13439,32898,14473,14479,33144,11349,20756,257,16990,12905,12925,40494,4125] (.c 158)) (.u [11899] (.b 1 (.u [17768,12895,12925,16896,277,20820,11385,33422,14467,14473,32896,13931,13941,32388,14987,32626,13439] (.c 129)) (.u [807] (.b 16 (.b 0 (.u [16990,12905,12925,33422,14467,14473,32896,13931,13941,32388,14987,32626,13439,33144,11349] (.b 5 (.u [20118,16533,16537,20238,5681,25644,3389,28516,10835,28774,12381] (.c 152)) (.u [4639,22554,2619,27738,9807,27996,12391,28732,3373,25648,5647,20376,16533,16535] (.c 120)))) (.u [277,20562,10853,20820,11385,28476,3373,25390,4125,22298,2619,25648,5647,20376,27996,39297,32898] (.c 153))) (.u [7219,23630,9819,27706,2587,22558,4619,20118,16533,16537,20238,5681,24360,1815,25644,3389,26512,15495,28516,28774,12381,38271,13170,35957,38281,33144,11349,20756,257,16990,12905,12925,33422,14467,32896,13931,31842,9305] (.c 159))))))) (.u [9305,9315,31372,16019,23326,4619,20118,16533,16537,20238,5681,26512,15495,31850,13941,13953,32388,14987,32626,13439,32898,14473,14479,33144,11349,20756,257,16990,12905,12925,40494,4125] (.c 158))) (.u [13427,13439,32650,14981,32372,13931,13953,32898,14473,14479,33144,11349,20756,257,16990,12905,12925,33402,11863] (.b 5 (.u [20118,16533,16537,20238,5681,26512,15495,30540,9305,9315] (.c 124)) (.u [4639,23442,16013,39831,30798,9819,27706,2587,22816,7219,25900,3389,28774,12381,16654,5681,26512,15495,31842,9293,9305,30612,40494,4125] (.c 158))))) (.u [4125,4143,25388,3389,28516,10835,28774,12381,27962,2587,22392,11349,20756,257,16654,5681,16990,12905,12925,17666,807,26512,15495] (.b 11 (.u [1576] (.b 16 (.u [22912,13931,13941,31842,9293,9305,32388,14987,32626,13409,31372,16019,23326,4619,20118,16533,16537,30550,11899,33422,14467] (.c 152)) (.u [7219,23630,9819] (.b 38 (.b 5 (.u [20118,16533,30550,11899,33422,14467,14473,32896,13931,13941,31842,9305,32388,14987] (.c 158)) (.u [4639,22650,11863,23442,16013,30612,36479,36481,32898,14473,14479] (.b 44 (.u [9058,31328,13427,32650,14981] (.c 158)) (.u [9315,31850,13941,32388,14987] (.c 158))))) (.u [9305,9315,31850,13941,13953,32388,14987,32626,13409,31372,16019,23326,4619,20118,16533,32898,14473] (.c 160)))))) (.u [1833,24410,9807,23602,7201,22912,13931,13941,30870,16533,31842,9293,9305,30550,11899,22558,32388,14987,32626,13409,31372,16019,33422] (.c 146))))))))))) (.u [10835,10853,28476,3373,34619,27738,9807,34633,34635,27996,12391,35955,35957,32388,14987] (.b 0 (.u [16990,12905,17666,807,23888,32144,38552,16533,16535,19978,4639,23442,30804] (.c 155)) (.u [277,20512,7219,20820,11385,23590,771,17418,4639,17768,12895,12925,23442,16013,25982,13409,31320,9293,9315,39831,38024,14467,14479,33402,11863,30612,16537,20238,5681,26512,15495,31056,10359,25390,4105,4125] (.c 158))))) (.u [9807,9819,27706,2587,34621,28516,10835,10863,34633,28774,12381,34635,35955,32650,14981,35957] (.b 0 (.u [16654,5681,16990,12905,12925,17666,807,23602,7201,22912,13931,23888,10359,26512,15495,31842,9293,9305,38809,39042,14473,14479,33402,11863,30612,16535,19978,4639,23442,16013,30804,11385,22300,4105,4143] (.c 158)) (.u [277,20512,7219,20820,23590,771,17768,12895,31634,39574,16533,16537,20238,5681,26512,31056] (.c 151)))))))) (.u [6211,29294,10835,10853,35949,35955,35957,32388,14987] (.b 47 (.b 75 (.b 0 (.b 5 (.b 40 (.u [10102,23846,771,17510,12381,16654,5681,17768,12925,26512,15495,31128,16533] (.b 4 (.u [19730,6725,28476,3373,25722,11863,30540,9305,9315,27450,2587,31850,13953,22816,7219,25982,13409,31372,16019,31578,9807,30804,11385,22300,4143,26166,8779,34088,1815,34633,30088,14467] (.c 160)) (.u [4125,4143,26166,8779,27962,2587,22392,11349,30798,9819,31634,16013,23076,8265,30088,14467,14479,33402,11863,30540,9305,9315] (.c 158)))) (.u [10359] (.b 14 (.b 38 (.b 67 (.b 13 (.u [2362,22392,11349,30798,9819,31634,16013,23076,8265,30088,14467,14479,32896,13931,31842,9305,31328,13439] (.b 1 (.u [17510,12381,16654,5681,17768,12925,24360,1815] (.c 160)) (.b 4 (.u [3886,40572,36397,36475,25648,5647,20376,16533] (.c 158)) (.u [4143,25388,3389,28774,12381,16654,5681,24360,1815] (.c 160))))) (.u [2619,27480,9315,31850,13953,32898,14473,14479,30024,8229,23180,16019,31578,9807,30804,11385,33150,13409,17170,6725,28476,3373,25390,4105,40572,36475,25648,5647,20376,16533] (.c 158))) (.u [15505,26416,5647,16732,12391,17410,20376,16533,30550,11899,32104,12925,33422,14467,14473,30024,8229,23180,16019,31578,9807,30804,11385,22298,2619,27480,9315,32896,13931,21526,1833,33150,13409] (.c 160))) (.u [9305,9315,27450,2587,22392,11349,30798,9819,31634,16013,23076,8265,30088,14467,14479,32896,13931,31878,15505,26416,5647,16732,12391,20376,16533,28732,3373,25390,4105,32104,12925] (.c 158))) (.u [4105,4143,25388,3389,28484,6675,17248,13439,19860,16537,20238,5681,26512,15495,26166,8779,33538,38504,12925] (.b 11 (.u [1576] (.b 13 (.u [2362,34633,30088,14467,14479,32896,13931,31842,9293,9305,33402,36473] (.c 158)) (.u [2619,27480,9293,9315,27996,12391,28744,8229,21610,13953,32898,14473,14479,33144,11349,30798,9819] (.c 159)))) (.u [1833,24410,9807,30804,11385,33160,14467,14479,32896,13931,31842,9293,9305] (.c 158))))))) (.u [4639,21270,1833,23442,16013,39765,11128,30798,9819,24368,5647,16732,12391,20376,16533] (.b 4 (.u [19730,6725,27706,2587,22650,11863,28476,3373,30540,9305,31328,13439,25906,34633,30088] (.c 149)) (.u [4125,4143,23076,8265,28732,3373,25462,10321,23846,771,17768,12925,30088,14467,14479,33402,11863,30540,9305,9315] (.c 160))))) (.u [277,20512,7219,20820,11385,39827,15756,23326,4619,31578,9807,23590,771,17510,12381,17768,12925] (.b 4 (.b 9 (.u [18026,13953,19860,16537,31056,10359,32898,14473,14479,30024,8229,21078,11899] (.c 130)) (.u [6725,28476,3373,25982,13409] (.b 11 (.b 13 (.u [2362,22300,4143,25462,10321,31128,16533,34633,30088,14467,14479,33402,11863,30540,9305,9315,38544,15495] (.c 158)) (.u [2619,27480,9293,9315,27978,8759,34633,30088,14467,14479,33402,11863,30612,16537,20238,5681,26512,15495,26158,4125,31056,10359] (.c 158))) (.u [1833,24630,8779,27962,2587,22300,4143,25462,10321,31128,34096,5647,34633,30088,14467,14479,33402,36481] (.c 152))))) (.u [4125,4143,22298,2619,27480,9293,27978,8759,26246,15505,26416,5647,20376,16533,30550,11899,33422,14467,14473,30024,8229,33150,13409,24616,1815,21610,13953,32886,10321] (.c 150))))) (.u [16533,16537,20238,5681,26512,15495,31056,10359,38504,12925,39765,11128,39827,15756,23326,31578] (.b 4 (.u [19730,6725,28476,3373,25390,4125,25722,11863,30540,9305,9315,31850,13953,32898,14473,14479] (.c 158)) (.u [4125,4143,25388,3389,28484,37499,33422] (.c 146))))) (.u [12905,12925,17666,807,23888,10359,32144,15495,38552,16533,16535,39765,11128,20756,257,30798,9819,39827,15756] (.b 4 (.u [19730,6725,27706,28476,34633,30088,14467,14479,32896,13931,31842,9293] (.c 147)) (.u [4125,4143,25388,3389,26166,8779,28484] (.b 7 (.u [16732,12391,28744,34619,27480,9293,9315,30550,11899,31850,13953,32898,14473,14479] (.c 130)) (.u [5681,24360,1815] (.b 13 (.u [2362,34633,30088,14467,14479,32896,13931,31842,9293,9305] (.c 158)) (.u [2619,27480,9293,9315,27996,12391] (.c 138)))))))))))) (.u [5185,29036,9807,9819,35951,29250,6161,35955,32650,14981,35957] (.b 52 (.b 76 (.b 1 (.b 7 (.u [5424] (.b 42 (.u [11128,20756,257,16732,12391,16990,12925,17418,4639,23442,16013,30870,16533] (.b 4 (.u [19730,6725,27706,2587,22650,11863,30540,9305,9315,28220,3373,31328,13439,25906,7201,22912,13931,31878,15505,32100,10835,31056,10359,25390,4125,23076,8265,33814,1833,34635,29826,14473] (.c 160)) (.u [4125,4143,23076,8265,28732,3373,25462,10321,31058,10853,32144,15495,26166,8779,29826,14473,14479,33402,11863,30540,9305,9315] (.c 158)))) (.u [11385] (.b 23 (.b 38 (.b 70 (.b 22 (.u [3132,25462,10321,31058,10853,32144,15495,26166,8779,29826,14473,14479,33150,13409,31320,9315,31850,13953] (.b 0 (.u [16732,12391,16990,12925,17418,4639,21270,1833] (.c 160)) (.b 4 (.u [3868,40572,36379,36475,22558,4619,20118,16533] (.c 158)) (.u [4125,22298,2619,27996,12391,17418,4639,21270,1833] (.c 160))))) (.u [3389,28258,9305,31328,13439,33160,14467,14479,29770,8759,26246,15505,32100,10835,31056,10359,32896,13931,17938,6725,27706,2587,22300,4105,40572,36475,22558,4619,20118,16533] (.c 158))) (.u [16019,23326,4619,20118,16533,30550,11899,31582,12925,33422,14467,14473,29770,8759,26246,15505,32100,10835,31056,10359,25388,3389,28258,9305,32896,13931,17938,6725,27706,2587,22300,4105] (.c 158))) (.u [9305,9315,28220,3373,25462,10321,31058,10853,32144,15495,26166,8779,29826,14473,14479,33150,13409,31372,16019,23326,4619,17510,12381,20118,16533,27962,2587,22300,4105,31582,12925] (.c 158))) (.u [4105,4125,22298,2619,27716,6675,18026,13953,19860,16535,19978,4639,23442,16013,23076,8265,33536,277,39518,12925] (.b 11 (.u [21348,10835,31056,10359,32898,14473,14479,33150,13409,31320,9293,9315] (.c 158)) (.u [1833] (.b 16 (.u [20562,10853,32144,37499,33422] (.c 146)) (.u [7219] (.b 22 (.u [25982,13409,24630,8779,27996,12391,29826,14473] (.c 148)) (.u [3389,28258,9293,9305,28774,12381,27978,8759,24672,13439,33160,14467,14479,32886,10321,31058,10853] (.c 159)))))))))))) (.u [5681,24360,1815,26512,15495,38737,10102,31058,10853,21278,4619,17510,12381,20118,16533] (.b 4 (.u [19730,6725,27706,2587,28476,3373,25722,11863,30540,9305,9315,31850,13953,22816,34633,34635,29826] (.c 153)) (.u [4125,4143,26166,8779,27962,2587,22392,11349,20756,257,16990,12925,29826,14473,14479,33402,11863,30540,9305,9315] (.c 160))))) (.u [807,23602,7201,23888,10359,38801,15238,26416,5647,32100,10835,20500,257,16732,12391,16990,12925] (.b 4 (.b 9 (.u [17248,13439,19860,16535,30804,11385,33160,14467,14479,29770,8759,24150,11899] (.c 130)) (.u [6725,27706,2587,22912,13931] (.b 11 (.u [21540,8265,28732,3373,25390,4125,22392,11349,30870,33822,4619,34635,29826,14473,14479,33402,36479] (.c 148)) (.b 14 (.u [3886,22392,11349,30870,16533,39570,16013,23076,8265,28732,34635,29826,14473,14479,33402,11863,30540,9305,9315] (.c 158)) (.u [4143,25388,3389,28258,9293,9305,28744,34635,29826,14473,14479,33402,11863,30612,16535,19978,4639,23442,16013,30804,11385] (.c 158)))))) (.u [4125,4143,25388,3389,28258,9293,28744,8229,23180,16019,23326,4619,20118,16533,30550,11899,33422,14467,14473,29770,8759,32896,13931,21526,1833,24672,13439,33144,11349] (.c 154))))) (.u [16533,16535,19978,4639,23442,16013,30804,11385,38737,10102,38801,15238,26416,32100,39518,12925] (.b 4 (.u [19730,6725,27706,2587,22300,4143,22650,11863,30540,9305,9315,31328,13439,33160,14467,14479] (.c 158)) (.u [4125,22298,2619,27716,37499,33422] (.c 146))))) (.u [12895,12925,16896,277,20820,11385,31634,16013,38737,23846,771,38801,26416,5647,38809,31058,10853,39574,16533] (.b 4 (.u [19730,6725,27706,28476,34633,34635,29826,14473,14479,33150,13409,31320,9293] (.c 147)) (.u [4125,22298,2619,23076,8265,27716,6675,18026,13953] (.b 5 (.u [17510,12381,27978,34621,28258,9293,9305,30550,11899,31328,13439,33160,14467,14479] (.c 130)) (.u [4639,21270,1833] (.b 16 (.u [6962,38247,28732,34635,29826,14473,33150] (.c 149)) (.u [7219] (.b 22 (.u [25982,13409,24630,8779,27996,29826] (.c 153)) (.u [3389,28258,9293,9305,28774,12381] (.c 137))))))))))))) (.u [35949,35951,35955,32650,14981,32372] (.c 140)))) (.u [7751,29552,35949,35951,35955,32650,14981,32372] (.c 140))) (.u [7733,7751,29552,35949,35951,35955,32650,14981,32372] (.c 140))))

set_option maxRecDepth 2048 in
lemma check_orbit1 :
    checkPTree (ofList (buildConstraints [0, 1, 5, 6] [0, 2, 5, 6] [(0, 1), (0, 5), (2, 6)])) (const4 none) tree_orbit1 = true := rfl

lemma refute_orbit1 (c : CanonOrbit [0, 1, 5, 6] [0, 2, 5, 6] [(0, 1), (0, 5), (2, 6)]) : False :=
  refute_of_tree (by decide) (by decide) (by decide) (by decide) tree_orbit1 check_orbit1 c

def tree_orbit2 : PTree :=
  (.u [1028,1048,1286,1306,4115,6951,8248,8522] (.b 75 (.b 74 (.u [16024,19464,1833,1851,23324,4655,4673] (.b 54 (.b 71 (.b 5 (.u [2090,19728,3903,28784,10065,27460,6693,23582,5169,24154,10599,32132,14719] (.b 1 (.u [17282,14205,14217,17798,15757,15763,26678,8009,28476,3343,16384,277,20564,12641,12663,30802,12127,12139,32360,11637] (.c 129)) (.u [791,21602,13679,31844,9551,27202,6179] (.b 0 (.u [17024,15243] (.b 6 (.b 7 (.u [3132,35177,32362] (.c 137)) (.u [3389,28488,7991,26764,15751,15763,30802,12127,12139,32360,11637,36745,33142,12629] (.c 153))) (.u [2861,25714,11101,24370,5665,21344] (.c 150)))) (.u [277,20306,12127,12139,20564,12641,20822,13177,21280,5683,29254,7477,27026,15751,15757,26678,8009,28476,32360] (.c 137)))))) (.u [2347,24934,10587,24112,5151,23588,6725,27472,10097,28734,3857] (.b 1 (.u [17798,15757,15763] (.b 0 (.u [16766,14725,17024,15243,15249,17420,2861,25714,11101,30022,7477,26234,13667,13679,25398,8009,28476,3343,16508,14211,14217,31328,12629,12663,31582,12115,12139,32360,11637] (.c 129)) (.u [277,20822,13177] (.b 7 (.u [3132] (.b 16 (.u [5426] (.b 17 (.u [20306,12127,12139,32360,35173,35183,31870,14725,17420,2861,25714,11101,31632] (.c 145)) (.u [6211,27214,9573] (.b 6 (.u [2604,17540,14719,31854,13667,13691,32636,14211,32882,35177,11380] (.c 139)) (.u [2861] (.b 26 (.u [26234,13667,13679,25398,8009,29834,15233] (.c 155)) (.u [7495,30096,15233,15243,29768,7991,25454,13667] (.c 155)))))))) (.u [5683,24412,25192,26932,7495,30096] (.c 145)))) (.u [3389,28004,9551,27202,6179,20306,12127,12139,28264,28488,7991,25454] (.c 137)))))) (.u [791,21086,12115,12139,21602,13679,13691,32360,11637,32636,14211,14217,33142,12629,12641,21280,5683,24412,11123,31370,15233,16896,277,20822,13177] (.c 128))))) (.u [14719,14725,32102,10587,24112,5151,23588,6725,27472,10097,28734,3857,16640,277,20822,13177] (.b 1 (.u [17420,2861,17798,15757,15763,25714,11101,24370,37225,11380,35703,35707,26164,7495,30096] (.c 145)) (.u [791,21086,12115,20258,6211,21602,13679,27214,9573] (.c 124))))) (.u [13143,13177,20756,257,17024,15243,15249,39778,13679,13691,39814,15757,15763] (.b 5 (.u [2090,19728,3903,28784,10065,27460,6693,23582,5169,24154,10599,29254,7477,26156,2829,26930,5665,30802,12127,12139,31580,11123,32898,14205,16398,3389,28004,9551,30548,12641,21270,771,17540,14719,14735,32360] (.c 137)) (.u [2347,24934,10587,24112,5151,23588,6725,25398,8009,27472,10097,28734,3857,16766,14725,29762,6179,30022,7477,26156,2829,17410,791,21086,12115,26930,5665,21344,12629,30542,9573,27964,3343] (.c 151)))))) (.u [16281] (.b 54 (.b 55 (.b 6 (.u [2604,19982,3389,28488,7991,25386,2315,19728,3903] (.b 1 (.u [17798,15757,15763,26672,5151,23588,6725,28264,11637,28994,6179,23840,5683,26932,7495,29304,13143,20756,257,17024,15243,15249] (.c 117)) (.u [791,21602,13691] (.b 15 (.u [4912,21086,12115,23588,6725,28264,11637,28994,6179,20244,257,17024,15243,15249,23840,5683,30022,7477,27026,15751,15757,38780,14211,14217,33142,12629,12641,30542,31322] (.c 143)) (.u [5169,26764,15751,15763] (.b 0 (.u [17024,15243,15249,40023,12920] (.b 4 (.b 14 (.b 16 (.u [5426,21344,12629,12663,23842,6211,29044,11625,28228,35697,9808,35699,10844] (.c 145)) (.u [5683,26932,7495,30020,6693] (.b 17 (.u [5954] (.b 20 (.u [24154,10599,32132,14719,31844,9551,36725,36745,33142,12629] (.c 153)) (.b 23 (.b 39 (.u [9316] (.b 40 (.u [9840,30802,12127,12139,31580,11123,35701,11368,35175,10330,35703,33160] (.c 143)) (.u [10097,32636,14211,14217,37726,12115,12139] (.b 42 (.u [39294,14725,14735,32102,10587,31328,12663] (.c 146)) (.u [12641,12663,31322,10599,32132,14719,14735] (.c 146)))))) (.u [9573,31870,14725,32102,10587,31328,12629,12663,36725,33160] (.c 143))) (.u [4673,28004,9551,28784,10065,30802,12127,12139,31580,11123,35701,11368,35175,10330,35703,33160] (.c 143))))) (.u [6211,29044,35697,32636] (.c 152))))) (.u [4655,4673,28004,9551,28784,10065,30802,12127,12139,31580,11123,35701,11368,28994,35175,10330,35703,33160] (.c 143))) (.u [1833,1851,24154,10599,32132,14719,31844,9551,27202,6179,23840,5683,26932,7495,30020,6693,36725,36745,33142,12629] (.c 153)))) (.u [277,20822,13177,29254,7477,26930,5665,21344,12629,20516,6725,23842,6211,28264,11637] (.c 113)))))))) (.u [2861] (.b 26 (.u [7238,26234,13667,21526,771,17798,15757,15763,26930,5665,23842,6211] (.b 0 (.u [17024,15243,29768,7991,25386,2315,17282,14205,16398,3389,19728,3903,26672,5151,23588,6725,28264,11637] (.c 113)) (.u [277,20822,13177,40065] (.b 7 (.u [3132] (.b 5 (.u [2090,17282,14205,19728,3903,29044,11625,38738,12127,12139,32398,14719,14725,31844,32102] (.c 137)) (.u [2347,25398,8009,29834,15249] (.b 4 (.b 14 (.b 15 (.u [4912,23588,6725] (.b 8 (.u [3646] (.b 20 (.b 23 (.u [24934,10587,25714,11101,31582,12115,12139,30800,10097,35701,11368,35173,9294,35703,33160] (.c 143)) (.b 39 (.u [30548,12641,12663,38276,14719,14735] (.b 40 (.u [30802,12127,12139,31580,11123,32360,11637,32898,14205,14217] (.c 129)) (.b 41 (.u [38780,14211,14217,32882,11101,31582,12139] (.c 146)) (.u [12127,12139,31580,32360] (.c 145))))) (.u [9573,31870,14725,32102,10587,36725,36745,33142,12629,12641] (.c 149)))) (.u [1851,27214,9573,31870,14725,32102,10587,36725,36745,33142,12629,12641] (.c 149)))) (.u [3903,29044,36687,30548] (.c 154)))) (.u [37983,31580,11123,32898] (.c 148))) (.u [4655,4673,24934,10587,25714,11101,31582,12115,12139,30800,10097,28734,35701,11368,25904,35173,9294,35703,33160] (.c 143))) (.u [1833,1851,27214,9573,31870,14725,32102,10587,24112,36725,36745,33142,12629,12641] (.c 149)))))) (.u [3389,28488,7991,25386,2315,19728,3903,26672,5151,23588,6725,28264,11637] (.c 113)))))) (.u [7495] (.b 15 (.u [4912,23588,6725,30096,15233,15243,16896,277,20822,13177,29246,3857,19722,2347,25398,8009,29762,6179,20306,12127,21014,771,17798,15757,23840,5683,25192,11637,37762,14205,14217,33142,12629,12641,30542,31322] (.c 143)) (.u [5169,25972,11625] (.b 0 (.u [17024,15243,15249] (.b 1 (.u [17798,15757,26678,8009,28476,3343,16508,14211,17162,2347,25138,5665,23842,6211] (.c 116)) (.u [791,21602,13691,40023,12920,40071] (.b 4 (.b 5 (.u [2090,19728,3903] (.b 7 (.u [3132,16508,14211,37726,12115,12139,32398,14719,14725,31844,32102] (.c 137)) (.u [3389,28488] (.b 14 (.b 16 (.u [21344,23842,6211,38533,32102,10587,24104,1851,27214,9573,27968,4655,25714,11101,31582,12115,12139] (.c 136)) (.u [38497,31322,10599,32132] (.c 150))) (.u [4655,4673,25714,28784] (.c 139)))))) (.u [2347,25138,5665,23842,6211,25398,8009] (.c 116))) (.u [1833,1851,24154,10599,32132,14719,14735,16656,3903,31844,9551,27202,6179,23840,5683,24412,11123,25130,25646,4637,4673,28784,10065,32362,12115,30866,15757,26678,8009,28476] (.c 137)))))) (.u [277,20822,13177,29246,3857,19722,2347,25138,5665,23842,6211,25398,8009,29834,15233,15249,30020,6693,20564,12641,21270,771,17798,15757,38276,14719] (.c 153))))))))) (.u [13667,13691,21526,771,17798,15757,15763] (.b 26 (.u [26156,2829,17540,14719,19982,3389,26930,5665,23842,6211,28488,7991,26672,5151,23588,6725,28264,11637,28990,3857,16640,277,20822,13177,39252,12641,12663,33160,14205,14211,32624,32882] (.c 139)) (.u [7495] (.b 0 (.u [17024,15243,15249,30020,6693,23582,5169,26678,8009,28476,3343,16508,14211,17162,2347,19980,2861,25972,11625,25138,5665,23842,6211] (.c 116)) (.u [277,20822,13177,29246,3857,19722,2347,40065] (.b 6 (.u [17540,14719,19982,3389,28488,7991,26672,5151,23588,6725,28264,11637,30096,39252,12641,12663,33160,14205,14211,32624,10065,30802,12127] (.c 147)) (.u [2861] (.b 15 (.u [4912,23588,6725,30096,15243] (.b 4 (.b 14 (.b 17 (.u [20306,12127,23840,5683,25192,11637,37762,14205,14217,32624,10065,27450,1833,24412,11123,25646,4673,33142,12629,30542,9573,27964,3343] (.c 151)) (.u [6211,29768,7991] (.b 7 (.u [3132] (.b 16 (.u [5426] (.b 20 (.b 23 (.u [24934,10587,31328,12629,30542,9573,35177,35179,32398,14719] (.c 153)) (.b 39 (.u [9316,30548,12641,31322,10599,32132,14719,14735,35177,32362] (.c 137)) (.u [9573] (.b 40 (.u [30802,12127,12139,37762,14205,14217] (.b 42 (.u [39294,14725,14735,32102,10587,31328,12663] (.c 146)) (.u [12641,12663,31322,10599,32132,14719,14735] (.c 146)))) (.u [10097,32636,14211,14217,32882,11101,37225,11380,36699,10342,35179,32398] (.c 145)))))) (.u [1851,27214,9573,27472,10097,32636,14211,14217,32882,11101,37225,11380,36699,10342,35179,32398] (.c 145)))) (.u [5683,25192,35173,35175,32132] (.c 150)))) (.u [38995,30800,10097,32636] (.c 152))))) (.u [4655,4673,24934,10587,31328,12629,30542,9573,27964,35177,25138,5665,23842,6211,29768,7991,35179,32398,14719] (.c 153))) (.u [1833,1851,27472,10097,32636,14211,14217,32882,11101,24370,5665,23842,6211,27214,9573,37225,11380,28220,36699,10342,35179,32398] (.c 145)))) (.u [5169,25972,11625,25138,5665,23842,6211,26678,8009,29834,15249,30020,6693,20564,12641,38276,14719,14735,32362,12115,12127,30800,31580] (.c 145))))))))))) (.u [13143,13177,20756,257,17024,15243,15249] (.b 26 (.u [7238] (.b 6 (.u [2604,19982,3389] (.b 1 (.u [17540,14719,16656,3903,17798,15757,15763,26930,5665,23842,6211,29044,11625,28228,6693,23582,5169,26678,8009] (.c 116)) (.u [791,21602,13679,13691,40071] (.b 8 (.u [3646,16766,14725,19722,2347,25398,8009,29762,6179,23840,5683,25192,11637,38240,12629,12663,33160,14205,14211,32624,32882] (.c 139)) (.u [3903] (.b 15 (.u [4912,21086,12115,23588,6725,28264,11637,28994,6179,23840,5683,27026,15757,38780,14211,14217,33142,12629,12641,30542,31322] (.c 143)) (.u [5169] (.b 5 (.u [2090] (.b 14 (.b 16 (.u [5426,21344,12629,23842,6211,29044,11625,28228,6693,29768,7991,26764,15763,38533,39294,14735,32362,12115,12127,30800,31580] (.c 145)) (.u [5683,27026,15757,26678,8009,29762,6179] (.b 4 (.b 18 (.u [6468] (.b 20 (.u [24154,10599,24412,11123,32898,14205,14217,32624,10065,37225,11380,36687,9316,35179,32398] (.c 145)) (.b 23 (.b 39 (.u [9316,30548,12641,31322,10599,35177,35179,32398,14719,14725] (.c 149)) (.u [9573,31870,14725,14735,38240,12629,12663] (.b 40 (.b 41 (.u [38780,14211,14217,32882,11101,31582,12139] (.c 146)) (.u [12127,12139,31580,32360] (.c 145))) (.u [10097,32636,14211,14217,32882,11101,31582,12115,12139] (.c 146))))) (.u [4673,28004,9551,30548,12641,31322,10599,35177,35179,32398,14719,14725] (.c 149))))) (.u [6725,28264,35173,31870] (.c 154))) (.u [1833,1851,24154,10599,24412,11123,32898,14205,14217,32624,10065,27460,37225,11380,36687,9316,35179,32398] (.c 145))))) (.u [4655,4673,28004,28784,10065,35175,35177,11380,28228,35179,32398,35699,10844,37171,27026] (.c 145)))) (.u [37983,31580,11123,32898] (.c 148)))))))))) (.u [2861,26234,13667,13679,21526,771,17798,15757,15763,26930,5665,23842,6211,29768,7991,25386,2315,17282,14205,16398,3389,19728,3903,26672,5151,23588,6725,28264,11637] (.c 113)))) (.u [7495,29246,3857,16766,14725,19722,2347,30020,6693,23582,5169] (.b 1 (.u [17420,2861,17798,15757,25972,11625,25138,5665,23842,6211,26678,8009] (.c 116)) (.u [791,21602,13679,13691,25398,8009,29762,6179,23840,5683,25192,11637,25900,2829,38240,12629,12663,33160,14205,14211,32624,32882] (.c 139))))))))) (.u [16277,16281,19464,1833,1851,23324,4655,4673] (.b 54 (.b 27 (.b 5 (.u [2090] (.b 15 (.b 53 (.b 55 (.b 6 (.u [19982,3389,28004,9551,27202,6179,23840,5683,24412] (.b 0 (.u [17024,15243,15249] (.b 1 (.u [17282,14205,14217,17540,14719,14735,17798,15757,30548,12641,12663,32360,11637] (.c 129)) (.u [791,21086,12115] (.b 8 (.u [16766,14725,14735,32102,32360] (.c 137)) (.u [3903,28784,10065,27460,30866,15751,15757,30548,12641,31322,10599,32132,14719,14735,32360] (.c 145)))))) (.u [277,20306,12127,21014,771,17282,14205,14217,17540,14719,14735,17798,15757,30548,12641,12663,32360,11637] (.c 129)))) (.u [2861,25714,11101,24370,5665,23842,6211,27214,9573,27964,31870,14725,14735,32102,32360] (.c 137))) (.u [13667,13691,21526,771,17282,14205,17798,15757,15763,32624,10065,30802,12127,39766,13177,39808,15243,15249,31580,11123,25644,2829,19982,3389,28004,9551,27202,6179,23840,5683,26932,7495] (.c 147))) (.u [12115,12127,21014,771,17282,14205,17798,15757,15763,30800,10097,28734,3857,32634,13667,39766,39808,15243,15249,31580,11123,25644,2829,17540,14719,16640,277,19982,3389,20258,6211,27214,9573] (.c 109))) (.u [5169,24154,10599,26764,15751,15763,17666,791,21602,13679,32132,14719,14735,31844,9551,27202,6179,23840,5683,24412,26932,7495,36725,11368,36745,33142,12629,39766,13177,29246,3857,16640,277,20516,6725,27472,30096] (.c 145)))) (.u [2347,24934,10587,25454,13667,13691,21526,771,17798,15757,39766,13177,39808,15243,15249,31328,12629,30542,9573,27964,3343,19980,2861,25714,11101,26164,7495,29246,3857,30020,6693,20500,257,16766,14725,14735,31582,12115,12139,32360] (.c 137))) (.u [8009,28476,3343,19980,2861,25714,11101,24370,5665,23842,6211,27214,9573,29834,15233,15249,16896,277,20822,13177,39778,13679,13691,26164,7495,29246,3857,30020,6693,20564,12641,21270,771,17798,15757,31870] (.c 154))) (.u [13143,13177,20756,257,17024,15243,15249,39778,13679,13691,39814,15757,15763] (.b 5 (.b 1 (.u [17282,14205,16398,3389,28004,9551,27202,6179,23840,5683,24412,11123,25644,2829,17540,14719,16656,3903,26932,7495] (.c 114)) (.u [791] (.b 6 (.u [19982,3389,28004,9551,27202,6179,23840,5683,24412,11123,26932,7495,29246,3857,16766,30020,6693,30548,32898,14205,32624,10065,30802,12127,21022,5169,26678] (.c 154)) (.u [2861,25714,11101,24370,5665,21344,23842,6211,26164,7495,29246,3857,16766,14725,29768] (.c 150))))) (.u [2347,24934,25398,8009,29762,6179,23840,5683,24412,11123,25192,25644,2829,19982,3389,28004] (.c 137))))))))

set_option maxRecDepth 2048 in
lemma check_orbit2 :
    checkPTree (ofList (buildConstraints [0, 1, 5, 6] [0, 2, 5, 6] [(0, 5), (0, 6), (1, 2)])) (const4 none) tree_orbit2 = true := rfl

lemma refute_orbit2 (c : CanonOrbit [0, 1, 5, 6] [0, 2, 5, 6] [(0, 5), (0, 6), (1, 2)]) : False :=
  refute_of_tree (by decide) (by decide) (by decide) (by decide) tree_orbit2 check_orbit2 c

def tree_orbit3 : PTree :=
  (.u [1028,1076,2840,2888,4155,4173] (.b 6 (.u [5950] (.b 56 (.b 0 (.u [17254,12923,31314,8225] (.b 46 (.u [11126] (.b 25 (.b 40 (.b 57 (.b 1 (.u [17930,5181,18192,7233,27774,10853,26678,2583,22140,14471,19462,1607,29526,9285,28554,15507,28738,33912,35641,3112] (.c 146)) (.u [805,23648,12409,33938,15499] (.b 3 (.u [19590,14461,22038,33652,10331,23344,7711,7747,28290,13417,17422,6703,24616] (.c 146)) (.u [1607,29526,9285,28476] (.b 7 (.u [17512,13443,28226,7711,7729,23386,10357,30798,5661,21782,2615,33660,35641,3112] (.c 146)) (.u [6703,24616,3385] (.b 4 (.b 8 (.u [6976,35639,26984,13443,28226] (.c 139)) (.u [7233,27502,11871,11905] (.b 10 (.u [21282,8789,29274,10357,30538,30798] (.c 141)) (.u [2087,23908,10879,24170,13957,34446,14985,34182,14461,22038,2615,26984,13443,28226,7711,7729,23386,10357] (.c 131))))) (.u [4635,4653,25484,16021,25648,7711,7747,28290,13417,26934,2583,21788,5711,22140,30836] (.c 146))))))))) (.u [14461,14471,19462,1607,22038,2615,29526,9285,26984,13443,28226,7711,7729] (.b 1 (.u [17930,5181,27774,10853,26688,28554,15507,33912,35641,3112] (.c 146)) (.u [805,23386,10357,23648,12409,33674,15507] (.c 132))))) (.u [6671,6703,17512,13443,28226,7711,7729,25748,16013,25388,4617,18950,1607,29526,36171,30548] (.c 141))) (.u [9285,9303,29510,1543,19590,14451,14461,22038,2615,26984,13443,18952,4635,28226,7711,7729] (.b 1 (.u [17930,5181,18192,7233,26724,10879] (.c 108)) (.u [805,23386,10357,30798,5661,23190,16529,22818,8789,30538] (.c 141)))))) (.u [11383,31056,6671,6703,17512,13443,28226,7711,7729,25748,16013] (.b 1 (.u [548,17930,5181,27774,10853,23846,2069] (.b 3 (.u [18952,4635,19590,14451,18192,7233,21526,2615] (.c 104)) (.u [1607] (.b 4 (.u [34576,7233,26678,2583,21530,4653,22140,14451,21282,8789,25394,29274,10357,24360,3385,27244,27502,30538,3883] (.c 163)) (.u [4635,4653,21526,2615,25394,9285,9303,26688,7185,17770,13957,25130,3915,28554,15507,30548,8739,22928,16535,23068,5711,30316,9817,30836,10331,31624,14991,33912,12385,32152,17051] (.c 154)))))) (.u [805,23386,10357,30798,36167,36171,30548] (.c 141)))))) (.u [275] (.b 52 (.u [13186] (.b 7 (.b 51 (.u [12666] (.b 72 (.u [16278] (.b 21 (.u [3658] (.b 33 (.b 50 (.u [10622] (.b 3 (.u [1350,19590,14451,38017,38021,25136,7711,20316,11383,31056,6703,23846,2069,21282,8789,34446,14985,36175,31574] (.c 141)) (.u [1607,38017,38021,25136,7711,20316,11383,31056,34446,14985,38023,40022,9267,9285,26934,2583,21530,4617,4653,25484,16021,33390,11871,20512,8275,36175,30836,10331,29268] (.c 141)))) (.u [10879,24876,4617,4635,22818,8789,27708,5131,17922,805,20122,17049,19728,7233,28818,15499] (.b 3 (.u [19332,13931,19590,14451,14461,32610,9817,9837,32096,33164,33652,10331,23344,7711,20316,11383,21526,2615,26948,9267] (.c 160)) (.u [1607,29274,10357,30798,33660,14451,14471,34184,14991,31824,36179,7968,29016,9827,32618,13957,25136,7711,20316,11383,21526,2615,26948] (.c 159))))) (.u [7711,7729,20316,11383,25220,13931,31056,6703,25748,16013,32610,9817,9837,33138,14461,14471,19462,1607,29010,8225,20574,11887,22038,2615,26948,9267,24102,2069,21020,5711,25388,4617,4635,22818,8789,29274,10357] (.c 120)))) (.b 1 (.u [17930,5181,27774,37895,19590] (.c 148)) (.b 3 (.u [19590,38015,27708,5131,19332] (.c 148)) (.u [38015,38017,38021,34446,14985,34182] (.c 148)))))) (.u [16535,32868,10879,27708,5131,17922,805,20122] (.b 8 (.u [6976,35639,26948] (.c 139)) (.u [7233] (.b 11 (.u [2358,35641,3112,27502,11871,20512,35651,28818,15499,35653,40572,37493,30798,5661,21880] (.c 146)) (.u [2615,26948,9267,23648,12409,35641,3112,35651,28818,15499,37493,33660] (.c 146)))))))) (.u [12923,31314,8225,20574,11887,11905,33428,16013] (.b 4 (.b 5 (.u [4924,20122,17049,19728,7233,27448,35639,26948] (.c 139)) (.u [5181,27774,10853] (.b 3 (.u [19590,14451,14461,22038,2615,26688,7185,18178,805,19864,17051,26948,9267,23648,12409,33938,15499] (.c 158)) (.u [1607,37931,3658,38021,25136,7711,20316,11383,31056,6703,23846,2069,21020,5711,30836,10331,29268] (.c 141))))) (.u [4635,4653,25394,9285,9303,26934,2583,21622,11357,22140,14451,14471,19462,1607] (.c 115))))) (.u [6703,6737,31094,11357,20254,7729,7747,25748,16013] (.b 49 (.b 62 (.b 5 (.u [4924,17922,805,23386,10357,33674,15507,28736,35639,26948] (.c 139)) (.u [5181,27774,10853,23846,2069] (.b 1 (.b 3 (.u [19590,14451,21282,8789,30538,3883,25220] (.c 148)) (.u [1607,29526,9267,9285,26934,2583,22048,8275,28554,15507,28736,29016,9837,27192] (.c 139))) (.u [805,23386,10357,30798,5661,21102,11871,11905,20512,8275,31354,12903,32918,16529,32618,13957,25130,3915,30548,8739,21362,14471,19462] (.c 148))))) (.u [14451,14471,19462,1607,29526,9267,9285,26934,2583,33132,9817,29010,8225,20574,40843,28476,5131,17922,805,23386,10357,23648,12409,21788,5711] (.c 120))) (.u [9817,9837,33138,14461,14471,19462,1607,29010,8225,22038,2615,26948,9267,9303] (.c 115)))))) (.u [13443,28226,7711,7729,20316,11383,31056,6671,6703,25748,16013] (.b 5 (.u [4924,17922,805,20122,23386,10357,35639,2326,35641,3112,35649,27502,11871,20512,8275,31354,35653,37497,37501,33674] (.c 159)) (.u [5181,27774,10853,23846,2069] (.b 3 (.u [18952,4635,4653,19590,14451,21282,8789,21526,2615,25394,26688,7185,18178,805,23386,10357,24360,3385,27244,30538,3883] (.c 163)) (.u [1607] (.b 1 (.b 4 (.b 8 (.u [6976,18290,14461,35639,2326,35641,3112,27244,9817,29010,8225,20574,11887,21020,5711,30836,10331,29268,8739,20832,12409,34842,4653,25394,9285,28554,15507,33914] (.c 146)) (.u [7233,26678,2583,21530,4653,25394,9285,35641,27244,9817,27502,11871,20512,8275] (.c 113))) (.u [4635,4653,21526,2615,25394,9285,26688,35641,27244,9817,29010,8225,20574,11887,21020,5711,30836,10331,29268,8739] (.c 136))) (.u [805,23386,10357,30798,5661,21102,11871,20512,8275,29016,9827,9837,27192,3369,24364,4617,4635,21526,2615,24696,12385,23602,9285,26688] (.c 139))))))))))) (.u [12903,12923,17152,275,31314,8225,20574,11887] (.b 52 (.b 25 (.b 33 (.b 69 (.b 34 (.u [26934,28476,35641,27456] (.c 139)) (.u [9303] (.b 5 (.u [4924,35639,35641,27456] (.c 139)) (.u [5181,27774,10853,32918,16529] (.b 3 (.u [19590,14451,14461,22038,2615,26688,7185,18178,805,33652,10331,23344,7711,20316,11383,31056,6671,6703,23846,2069,21020,5711,31624] (.c 157)) (.u [1607,29532,11383,31056,6671,6703,23846,2069,21020,5711,30836,10331,29268,8739,21362,14461,22038,2615,22810,4617,26688,7185,19864,17051] (.c 158))))))) (.u [15507,28736,7185,33912,12385,20770,8789,23588,771,18290,14461,14471,19462,1607,22038,2615,26948,9303,29274,10357,29532,11383,30798,5661,21012,2087,31056,6671,6703,23908,10879,27708] (.c 139))) (.u [7711,7729,20316,11383,31056,6671,6703,25748,16013,25388,4617,4635,21526,2615,26948,35641,27456] (.c 139))) (.u [9285,9303,26934,2583,22140,14451,14471,19462,1607,29532,11383,21530,4617,4653,31056,6671,6703] (.b 1 (.u [18192,7233,27448,3369,24436,10331,24696,12385,20770,8789] (.c 114)) (.b 5 (.u [4924,20122,17049,19728,7233,27448] (.c 139)) (.u [5181,27774,10853,23846,2069,21020,5711,21282,8789,29274,10357] (.c 120)))))) (.u [13443,28226,7711,7729,20316,11383,31056,6671,6703,25748,16013] (.b 1 (.b 3 (.u [18952,4635,4653,19590,14451,18192,7233,21526,2615,25394,9285,26724,10879,27448,27708] (.c 139)) (.u [1607] (.b 5 (.u [4924,35639,35641,27456] (.c 139)) (.u [5181,27774,10853,23846,2069,21020,5711,30836,10331,29268,8739,20832,12409,32918,16529,22810,4617,4653,25394,9285,28554,15507] (.c 132))))) (.u [805,23386,10357,30798,5661,21012,2087,23908,10879,27708,35639,35641,27456] (.c 139)))))))) (.u [6207,28032,11871,11887] (.b 0 (.u [18] (.b 46 (.u [11126] (.b 15 (.b 76 (.u [16794] (.b 54 (.b 51 (.b 67 (.b 72 (.u [16278] (.b 3 (.b 4 (.u [19074,13417,17422,6703,6737,19728,7233,27448,3369,24696,12385,32088,9827,32618,13957,19210,5181,27774,10853,23846,2069,21020,5711,30282,3883,25136,7747,28818,15499,28484,9267,9303,31624,14991,31828,8739] (.c 160)) (.u [4635,4653,22818,8789] (.b 5 (.u [4924,19332,13931,17680,7233,27448,3369,32610,9817,32096,12409,24622,6671,6737,17512,13443,28226,31886,14985,34174,10853,26678] (.c 139)) (.u [5181,27192,3369,24436,10331,27774,10853] (.b 1 (.u [548] (.b 7 (.u [17512,13443,28226,7729] (.b 8 (.u [6976,17770,13957,18290,14461,25130,3915,30576,12923,31314,8225,22038,2615,26466,9817,32096,12409,33938,15499,28484] (.c 139)) (.u [7233,26678,2583,35653,28554,40737,22140] (.c 159)))) (.u [6703,6737,23846,2069,21020,5711,30282,3883,31886,14985,31574,9267] (.c 163)))) (.u [805,23344,7747,28290,13417,17422,6703,6737,23846,2069,21020,5711,24696,12385,23602,9285,9303,31624,14991] (.c 124))))))) (.u [1607,29526,40329,34174,37931,38019,28226,7729,25220] (.c 148)))) (.u [16535,23068,5711,30282,3883,30836,10331,32868,10879,24876,4617,19728,7233,27448,3369,27708,5131,34184,40022,9267] (.b 1 (.u [18032,12923,31314,36167,29268] (.c 141)) (.u [805,23344,7747,23648,12409,24622,6671,17512,13443] (.c 110))))) (.u [14451,14461,33164,16021,33392,12923,31314,8225,22038,2615,26466,9817,32096,12409,33938,15499,33652,10331,37417,3128,24622,6671,17512,13443,28226,7729,23332,771,18192,7233,26724,10879,27708,35653] (.c 158))) (.u [12913,12923,31314,8225,33428,16013,33138,14461,22038,2615,26466,9817,32096,12409,33938,15499,33652,10331,37417,24622,6671,17512,13443,28226,7729,23332,771,17930,5181,27774,10853,26688,7185,19720,4635,4653,25394,9285] (.c 111))) (.u [9817,9827,26422,2583,32096,12409,21788,5711,30836,10331] (.b 1 (.b 3 (.b 4 (.u [19074,13417,17422,6703,19728,7233,24616,3385] (.c 107)) (.u [4635] (.b 5 (.u [4924,19332,13931,17680,7233,27448,3369,24622,6671,17512,13443,28226] (.c 139)) (.u [5181,27774,10853] (.b 7 (.u [17512,13443,28226,7729] (.b 8 (.u [17770,13957,18290,14461,22048,8275,25130,3915,31354,12903,12913,30548,8739,22928,16535] (.c 128)) (.u [7233,27448,35653,28554,15507,33914,12903,12913,32918,16529,22818,8789,30538,3883,25220,13931] (.c 127)))) (.u [6703,24616,3385,27456,7185,18290,14461,22048,8275,31354] (.c 146))))))) (.u [1607,29010,8225,22140,14451,14471,18192,7233,27448,3369,24622,6671,17512,13443,28226,7729,29268,8739,21268,2087,29526,9267,9285,24170,13957,25130,35645,27774] (.c 148))) (.u [805,23344,7747,28290,13417,17422,6703,6737,24616,3385,27456,7185,17770,13957,36422,1543,19210,5181,27774,10853,23846,2069,35396,9267,9303,31624,14991,31828,8739,21362,14461,22048] (.c 159)))))) (.u [17051,32346,10357,30798,5661,21012,2087,23190,16529] (.b 3 (.b 4 (.u [19074,13417,17422,6703,6737,23908,10879,27708,5131,19332,13931,17680,7233,27448,3369,24364,4635,22818,8789,31886,14985,34182] (.c 148)) (.u [4635,4653,22818,8789,24360,3385,27456,7185,17770,13957,19210,5181,27244,9817,9827,26422,2583,21880,27774,10853,23854,6671,17512,13443,28226,7729,25130,3915,30576,12903,12923,31314,8225,22140] (.c 146))) (.u [1607,29526,9267,24170,13957,40295,40327,40329,34174,10853,23854,6671,17512,13443,28226,7729,25130] (.c 148))))) (.u [7729,7747,28290,13417,17422,6703,6737,25748,16013] (.b 3 (.u [1350] (.b 1 (.b 5 (.u [18032,12903,12923,19332,13931,17680,7233,27448,3369,24696,12385,31314,8225,37931,3658,36175,30836,10331,32410,17049,32088,9827,26422,2583,22140] (.c 146)) (.u [5181,27774,37931,25220] (.c 148))) (.u [805,23386,10357,30798,5661,21012,2087,23908,10879,27708,5131,19332,13931,17680,7233,24114,9285,26934,2583,21880,12385,28818,15499,33660,14451,14471,33132,9817,9827,32152,32656,34184,14991,31828,8739] (.c 160)))) (.u [37931,25220] (.c 148)))))) (.u [11383,31056,6671,6703,17512,13443,28226,7711,7729,25748,16013] (.b 1 (.u [548] (.b 14 (.u [5454,21012,2087,23190,23908,10879,27708,5131,18032,12903,12923,31314,36167,1286,36171,3626,36181,36183,38021,38023,34184] (.c 157)) (.u [5711,30836,10331,32410,17049] (.b 3 (.u [18952,4635,4653,21526,2615,26466,9817,9837,30282,3883,24958,10853,25220,13931,17680,7233] (.c 104)) (.u [1607,29268] (.b 4 (.u [19728,7233,27448,3369,24696,12385,32088,9827,9837,26422,2583,21530,4653,25394,30282,3883,24958,10853,23846,2069] (.c 163)) (.u [4635,4653,21526,2615,25394,9285,9303,26466,9817,9837,29010,30282] (.c 141)))))))) (.u [805,23386,10357,30798,5661,21012,2087,23190,23908,10879,40279,40295,40327,34184] (.c 157)))))) (.u [275,20512,8275,31354,12903,12913,33428,16013] (.b 3 (.u [1350] (.b 43 (.b 52 (.u [13186] (.b 1 (.u [17930,5181,27774,10853,32918,37931,38021,25136,7711,20316,11383,31056,6671,6703,23846,2069,21020,5711,31624] (.c 157)) (.u [805] (.b 4 (.b 5 (.u [19332,13931,37931,3658,38015,24876,4635,38023,34184,14991] (.b 7 (.u [20122,17049,19728,7233,27448,3369] (.b 10 (.u [21020,5711,30836,10331,23344,7711,20316,11383,21526,2615,26948,9267,23648,12409,24622,6737] (.c 121)) (.u [2087,24114,9285,26934,2583,21622,11357,20254,7729,23386,10357,30798,5661,21880,12385,20770,8789,31824] (.c 141)))) (.u [6703,6737,31094,11357,20254,7729,23386,10357,30798,5661,21012,2087,24114,9285,26934,2583,21880,12385,20770,8789] (.c 124)))) (.u [5181,27774,10853,32918,37931,38021,25136,7711,20316,11383,31056,6671,6703,23846,2069,21020,5711,31624] (.c 157))) (.u [4635,4653,25394,9285,26934,2583,21622,11357,20254,7729,23386,10357,24360,30798,5661,21880] (.c 146)))))) (.u [13443,18952,4635,4653,25394,28226,7711,7729,20316,11383,21526,2615,26466,9817,9837,31056,6671,6703,33138,14461] (.b 1 (.u [17930,5181,27192,3369,24436,24696] (.c 146)) (.u [805,23386,10357,24360,3385,30798,5661,21012,2087] (.c 163))))) (.u [9267,9285,25388,4617,4635,19074,13417,26934,2583,21622,11357,20254,40327,40329,34174,10853,32918] (.c 157)))) (.u [1607,29016,9827,9837,26422,2583,33138,14461,14471] (.b 1 (.u [17930,5181,27774,10853,32918,16529,32618,13957,37931,25136,7711,7747,28290] (.c 148)) (.u [805] (.b 4 (.b 5 (.u [4924] (.b 7 (.u [20122,17049,19728,7233,27448,35651,28290,13417,28818,15499,33652,10331,23344,7711,20316,11383,21530,4653,25394,9285] (.c 158)) (.u [6703,6737,31094,11357,20254,7729,23386,10357,29526,9267,23648,12409,21788,5711] (.c 120)))) (.u [5181,27774,10853,32918,16529,32618,13957,37931,25136,7711,7747,28290] (.c 148))) (.u [4635,4653,21622,11357,25394,9285,9303] (.c 115))))))))))))

set_option maxRecDepth 2048 in
lemma check_orbit3 :
    checkPTree (ofList (buildConstraints [0, 1, 5, 6] [2, 3, 5, 6] [(0, 1), (2, 5), (3, 6)])) (const4 none) tree_orbit3 = true := rfl

lemma refute_orbit3 (c : CanonOrbit [0, 1, 5, 6] [2, 3, 5, 6] [(0, 1), (2, 5), (3, 6)]) : False :=
  refute_of_tree (by decide) (by decide) (by decide) (by decide) tree_orbit3 check_orbit3 c

def tree_orbit4 : PTree :=
  (.u [1028,1076,4369,4411,5660,5708,13676,13696,15497,15509,17152,275] (.b 16 (.u [20062,11891,11899,27454,6189,33140,12905] (.b 1 (.u [17804,16017,16023,22298,5437,27256,10855] (.c 127)) (.u [805] (.b 7 (.b 5 (.u [18694,1607,19610,16537,19208,2069,2087,23396,10331,22832,28756] (.c 153)) (.u [2615] (.b 4 (.u [19352,16539] (.b 10 (.b 11 (.u [21272,4907,24882,9285,26474,13439,27714,7711,7729,21890,14199,21026,8789,22874,25134,6735,31114] (.c 153)) (.u [3145,29782,9267,9285,26474,13439,27714,7711,7729,19804,11377,20506,5437,22874,10341,27256,10855,26176,7249] (.c 115))) (.u [2087,23396,10331,22832,7711,7747,27774,13419,26436,9267,9303,24874,4889,21270,3145] (.c 116)))) (.u [2069,2087,23396,10331,22832,7711,7747,19804,11377,20506,5437,27256,10855,26176,7249,27774,13419,26436,9267,23136,12413,24360,4171] (.c 118))))) (.u [4137,24444,12385,20258,8789,23090,9285,9303,29768,3095,21272,4907,24184,10855,32662,16013,16017,22298,5437,28038,40299,26422,2571,18694,1607,28762,10341] (.c 126)))))) (.u [8275] (.b 59 (.u [13954,32878,9817,9827,28486,1543,18698,2615,25918,6189] (.b 6 (.u [19094,16013,17666,805,40482,40498,9285,26474,13439,27714,7711,7729,19804,11377,22874,10341,23334,2057,2069,18578,15239,20506,5437] (.c 109)) (.u [3641] (.b 7 (.b 11 (.b 10 (.u [21026,8789] (.b 12 (.u [21370,11871,11891,26944,7249,31374,14725,14731,31054,6703,25136,7711,7747,19804,11377,20506,5437,27256,27774] (.c 144)) (.u [4907,24882,9285,26474,13439,27714,7711,7729,19804,11377,20506,5437,25134,6735,27256,10855,26176,7249,31114,14725,14735] (.c 122)))) (.u [2057,2087,18578,15239,19352,16539,23396,10331,31838,11891,11899,21272,4907,24882,9285,26474,13439,26944,27714,27964] (.c 137))) (.u [3145,29262,6703,25136,7711,7747,19804,27774,13419,26436,9267,9303,29800] (.c 155))) (.u [4137,4171,24444,12385,20258,31640,40498,9285,26474,13439,27714,7711,7729,19804,11377,25134,6735,29256,3095,30288,7233,26214,10873,24106,4889,21370,11871,11891] (.c 105)))))) (.u [14211] (.b 53 (.u [13182] (.b 33 (.b 69 (.b 48 (.u [12156,20258,8789,31054,6703,25136,7711,19804,11377,21782,36905,36985,27196,5403,20500,2057,2087,19352,16539,33412,14735,31312,7233,36987,27454,6189,23396,10331,28742,1543,18698,2615,26436,9267,23076,771,17804,16017,16023,18956,3641,26994,11871] (.c 124)) (.u [12413] (.b 55 (.b 12 (.b 11 (.u [21370,21530,5437,21790,7729,25134,6735,26680,3597,27256,31060,8739,22156,16017,16023,18950,1607,28504,9827,32356,10331,22820,771,17418,2615,25918,6189,24360] (.c 144)) (.u [3145] (.b 1 (.u [17418,2615,17804,16017,26436,9267,9303,29800,12917,32356,10331,33138,11871,11899,27454,6189,24360,4111,4171,30548,8739,31898,16537] (.c 158)) (.u [805] (.b 3 (.u [18698,2615,26436,9267,9303,29800,12917,33138,11871,11899,27454,6189,24360,4111,4171,30548,8739,22156,16017,16023,18956,3641,26684,5403,32356,10331,22832,7711,19804,11377,20500,2057,19352,16539] (.c 124)) (.u [1607,28504,9827,29262,6703,25136,7711,19804,11377] (.b 4 (.u [19352,16539] (.b 5 (.u [2358,19470,4137,4171,24364,6207,27514,11871,30288,7233,28306,15239,31834,10341,32400,16013,22050,8789,30580,12905,29782,9267,9285,27964,5403,20500,2087] (.c 141)) (.u [2615,25918,6189,24360,4111,4171,26436,9267,9303,29800,12917,30288,7233,26214,10873,27196,5403,20500,2087,23396,10331,31838,11891] (.c 129)))) (.u [2069,2087,20506,5437,23654,10873] (.c 106))))))))) (.u [4907,24882,9285,9303,26422,2571,17410,805,18694,1607,28504,9827,29020,11377] (.b 4 (.u [19352,16539,19470,4137,4171,24184,24364,6207,27514,30288,7233,28306,15239,27964,5403,21526] (.c 144)) (.u [2069,2087,20506,5437,27256,10855,23598,6735,28038,15251,28224,7249,29256,3095,21790,7729,22874,10341,23340,31374,32400] (.c 148))))) (.u [9817,9827,28486,1543,18698,2615,25918,6189,24360,4111,4171,26436,9267,9303,24874,4889] (.b 6 (.u [19094,16013,16017,17666,805,22050,8789,30580,12905,29768,3095,21790,7729,22874,10341] (.c 126)) (.u [3641] (.b 10 (.b 11 (.u [21370,21530,5437,27256] (.c 144)) (.u [3145,29262,6703,25136,7711,19804,11377,20506,5437,27256] (.c 144))) (.u [2057,2087,19352,16539,23396,10331,31838,11891,11899,21270,3145,26944,7249,29262,6703,25136,7711,19804,11377] (.c 118))))))))) (.u [14725,14735,31312,7233,28306,15239,33400,10855,26166,2571,18694,1607,28504,9827,9839] (.b 1 (.u [17804,16017,16023,32356,10331,28756,8739,20320,12413,32616,12917,33138,11871,11899,27454,6189,24360,4111,19610,16537,19208,2069,2087,23598] (.c 150)) (.u [805] (.b 4 (.u [19352,16539,19470,4137,4171] (.b 6 (.b 10 (.b 11 (.u [21790,7729,22874,10341,32400,16013,16023,32616,12917,30548,8739,20320,12413,21530,5437,22040,4907] (.c 145)) (.u [3145,29262,6703,25136,7711,19804,11377,20506,5437,27972,9267,23136,12413,24364,6207,27514] (.c 144))) (.u [2087,23598,6735,29256,3095,21790,7729,22874,10341,23340,6207,27514,11871,11891,32400,16013,16023,32616,12917] (.c 129))) (.u [3641,26684,5403,26994,11871,11899,27454,6189,24444,12385,20258,8789,23090,9285,9303,28762,10341,23334,2069,20592,11357] (.c 113)))) (.u [2069,2087,23598,6735,29256,3095,21790,7729,22874,10341,23340,6207,27514,11871,11891,32400,16013,16023,32616,12917] (.c 129))))))) (.u [7711,7729,21782,3145,25134,6735,29282,9817,9839,28486,1543,18698,2615,26436,9267,9303,29800,12917,33138,11871,11899,27454,35129,26684] (.c 137)))) (.u [13439,27714,7711,7729,19804,11377,21782,3145,25134,6735,29282,9817,9839,28486,1543,18698,2615] (.b 1 (.u [17804,16017,16023,18956,3641,26684,5403,20500,2057,18578,15239,19352,16539] (.b 7 (.b 12 (.b 17 (.u [20320,12413,33934,14725,33400,10855,26176,7249,29540,10331,30282,4137,24364,6207,27514,11871] (.c 124)) (.u [8789,31114,14725,14735,31312,7233,26214,10873] (.c 130))) (.u [4907,24882,9285,9303,29800,12917,33138,11871] (.c 156))) (.u [4137,4171,30288,7233,26214,26994] (.c 150)))) (.u [805,22874,10341,29520,7233,26214,10873,27196,5403,20500,2057,2087,18578,23340,6207,27514,11871,11891,26936,3597,19094] (.c 150))))))))))

set_option maxRecDepth 2048 in
lemma check_orbit4 :
    checkPTree (ofList (buildConstraints [0, 1, 5, 6] [2, 3, 5, 6] [(0, 2), (1, 5), (3, 6)])) (const4 none) tree_orbit4 = true := rfl

lemma refute_orbit4 (c : CanonOrbit [0, 1, 5, 6] [2, 3, 5, 6] [(0, 2), (1, 5), (3, 6)]) : False :=
  refute_of_tree (by decide) (by decide) (by decide) (by decide) tree_orbit4 check_orbit4 c

end Refutations

end Ramsey38H2

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H3_R1.H2 := by
  intro G P hTri hCard hDisj hHall hV2 hInj hSumLo hSumHi
  classical
  obtain ⟨o, ho, ⟨c⟩⟩ := Ramsey38H2.to_canon_orbit G P hTri hCard hDisj hHall hV2 hInj hSumLo hSumHi
  simp only [Ramsey38H2.canonOrbitList, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact Ramsey38H2.refute_orbit0 c
  · exact Ramsey38H2.refute_orbit1 c
  · exact Ramsey38H2.refute_orbit2 c
  · exact Ramsey38H2.refute_orbit3 c
  · exact Ramsey38H2.refute_orbit4 c
