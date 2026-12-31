import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
/- 
源自 anthropics/formal-math 的 vp-vnp 目录，版本 6bb031d7ecd6f25331359cd20e5d4333f389da9b。
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
保留精确 Hamilton 圈下界所需部分，将实例标记改写为实例声明，展开局部矩阵化简，
对给定的域直接应用两种情形的估计，再与任意给定次数比较。
-/

-- Nc.Tape.Hat
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Z Γ : Type*} [Fintype Z] [DecidableEq Z] [Fintype Γ] [DecidableEq Γ]
def proj (o : List (Z × Γ)) : Z → List Γ := fun z => (o.filter fun a => a.1 = z).map Prod.snd
@[simp] theorem proj_nil : proj ([] : List (Z × Γ)) = fun _ => [] := rfl
theorem proj_append (o₁ o₂ : List (Z × Γ)) (z : Z) : proj (o₁ ++ o₂) z = proj o₁ z ++ proj o₂ z := by
  simp [proj]
theorem proj_cons (a : Z × Γ) (o : List (Z × Γ)) (z : Z) :
    proj (a :: o) z = if a.1 = z then a.2 :: proj o z else proj o z := by
  by_cases h : a.1 = z <;> simp [proj, h]
theorem sum_length_proj (o : List (Z × Γ)) : ∑ z, (proj o z).length = o.length := by
  induction o with
  | nil => simp
  | cons a o ih =>
    have : ∀ z, (proj (a :: o) z).length = (proj o z).length + if a.1 = z then 1 else 0 := by
      intro z
      rw [proj_cons]
      by_cases h : a.1 = z <;> simp [h]
    simp only [this, Finset.sum_add_distrib, ih]
    simp
end Nc
end
-- Nc.Tape.Task
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
def Ch (S J : Type*) := (S × Bool) ⊕ J
namespace Ch
instance : Fintype (Ch S J) := inferInstanceAs (Fintype ((S × Bool) ⊕ J))
instance : DecidableEq (Ch S J) := inferInstanceAs (DecidableEq ((S × Bool) ⊕ J))
abbrev tp (s : S) (b : Bool) : Ch S J := Sum.inl (s,b)
abbrev inp (j : J) : Ch S J := Sum.inr j
theorem splitCh {motive : Ch S J → Prop} (z : Ch S J) (tp : ∀ s b, motive (.tp s b))
    (inp : ∀ j, motive (.inp j)) : motive z := by
  rcases z with ⟨s,b⟩ | j
  · exact tp s b
  · exact inp j
end Ch
end Nc
end
-- Nc.Tape.Run
section
namespace Nc
variable {F : Type*} [CommRing F] {Γ S J Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype J] [DecidableEq J] [Fintype Q] [DecidableEq Q]
abbrev Letter (S J Γ : Type*) := Option (Ch S J × Γ)
def emit (o : List (Letter S J Γ)) : Ch S J → List Γ := proj o.reduceOption
def Matched (o : List (Letter S J Γ)) (u : J → List Γ) : Prop :=
  (∀ s, emit o (.tp s false) = emit o (.tp s true)) ∧ ∀ j, emit o (.inp j) = u j
instance (o : List (Letter S J Γ)) (u : J → List Γ) : Decidable (Matched o u) := by
  unfold Matched; infer_instance
def runVal (mu : Letter S J Γ → Matrix Q Q F) (i e : Q) (t : ℕ) (u : J → List Γ) : F :=
  ∑ o : Fin t → Letter S J Γ, if Matched (List.ofFn o) u then ((List.ofFn o).map mu).prod i e else 0
end Nc
end

-- Nc.Tape.Refine
section
namespace Nc
variable {Γ : Type*} {K : ℕ}
def cat (A : Fin K → List Γ) : List Γ := (List.ofFn A).flatten
theorem cat_succ (A : Fin (K + 1) → List Γ) : cat A = A 0 ++ cat fun i => A i.succ := by
  simp [cat, List.ofFn_succ]
theorem cat_eq_nil {A : Fin K → List Γ} : cat A = [] ↔ ∀ i, A i = [] := by
  induction K with
  | zero => simp [cat]
  | succ K ih =>
    rw [cat_succ, List.append_eq_nil_iff, ih, Fin.forall_fin_succ]
end Nc
end
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Γ S J Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype J] [DecidableEq J] [Fintype Q] [DecidableEq Q]
theorem length_emit_le (o : List (Letter S J Γ)) (z : Ch S J) : (emit o z).length ≤ o.length := by
  have h1 := sum_length_proj o.reduceOption
  have h2 := List.reduceOption_length_le o
  exact (Finset.single_le_sum (f := fun z => (proj o.reduceOption z).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ z)).trans (h1.le.trans h2)
noncomputable def blockW (mu : Letter S J Γ → Matrix Q Q F) (T : ℕ) (q q' : Q) (v : Ch S J → List Γ) : F :=
  ∑ o : Fin T → Letter S J Γ, if emit (List.ofFn o) = v then ((List.ofFn o).map mu).prod q q' else 0
noncomputable def wordsLe (Γ : Type*) [Fintype Γ] (T : ℕ) : Finset (List Γ) :=
  (List.finite_length_le Γ T).toFinset
theorem mem_wordsLe {T : ℕ} {w : List Γ} : w ∈ wordsLe Γ T ↔ w.length ≤ T := by simp [wordsLe]
end Nc
-- Nc.Cut.Units
section
namespace Nc
variable (ub : ℕ)
abbrev UW := Option (Fin ub → Bool)
def ucount (L : List Bool) : ℕ := L.length / ub + 1
def uword (L : List Bool) (k : ℕ) : Fin ub → Bool := fun b => (L ++ [true]).getD (k * ub + b) false
def unitsOf (L : List Bool) (k : ℕ) : UW ub := if k < ucount ub L then some (uword ub L k) else none
variable {ub}
theorem unitsOf_eq_none {L : List Bool} {k : ℕ} : unitsOf ub L k = none ↔ ucount ub L ≤ k := by
  simp [unitsOf]
section Segments
variable {Γ : Type*} {c : ℕ}
def bitsOf (cb : Γ → Fin c → Bool) (X : List Γ) : List Bool := X.flatMap fun a => List.ofFn (cb a)
theorem length_bitsOf (cb : Γ → Fin c → Bool) (X : List Γ) : (bitsOf cb X).length = X.length * c := by
  induction X with
  | nil => simp [bitsOf]
  | cons a X ih =>
    simp only [bitsOf, List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons] at *
    rw [ih]; ring
end Segments
end Nc
end
-- Nc.Cut.Play
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {A U W O : Type*} [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U]
  [Fintype W] [DecidableEq W] [Fintype O]
def Holds (h0 h1 : U → A) (a : A) (id : U) : Prop := a = h0 id ∨ a = h1 id
instance (h0 h1 : U → A) (a : A) (id : U) : Decidable (Holds h0 h1 a id) := by
  unfold Holds; infer_instance
def Common (e : W) (New : Finset U) : Finset (U → W) := univ.filter fun z => ∀ id, id ∉ New → z id = e
end Nc
end
-- Nc.Cut.Defs
section
namespace Nc.Cut
open Finset
variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {A K U0 E U1 : ℕ}
section Start
variable (mu : Letter S Unit Γ → Matrix Q Q F) (T ub : ℕ) {c : ℕ} (cb : Option Γ → Fin c → Bool)
noncomputable def joinSeg (X : Option S → List Γ) : List (Option Γ) :=
  (univ : Finset (Option S)).toList.flatMap fun s => (X s).map some ++ [none]
noncomputable def strOf (X : Option S → List Γ) : List Bool := bitsOf cb (joinSeg X)
def vec (R C : Option S → Fin A → List Γ) : Ch S Unit → List Γ
  | .inl (s,b) => if b then cat (C (some s)) else cat (R (some s))
  | .inr _ => cat (C none)
open Classical in
noncomputable def partyW (q : Fin (K + 1) → Q) (x : Fin K → List Γ) (p : Fin (K + K))
    (R C : Option S → Fin (K + K) → List Γ) : F :=
  Fin.addCases (motive := fun _ => F)
    (fun κ => if ∀ b, R none b = [] then blockW mu T (q κ.castSucc) (q κ.succ) (vec R C) else 0)
    (fun κ => if (∀ s b, R (some s) b = []) ∧ (∀ s b, C s b = []) ∧ cat (R none) = x κ then 1 else 0) p
abbrev RowData (A : ℕ) := Bool × Fin A × Fin A
def RowOk (d : RowData A) (X : Fin A → List Γ) : Prop :=
  if d.1 then ∀ b, X b = [] else X d.2.1 ≠ [] ∧ X d.2.2 ≠ [] ∧ ∀ b, X b ≠ [] → d.2.1 ≤ b ∧ b ≤ d.2.2
def prevHi (ρ : Fin A → RowData A) (p : Fin A) : ℕ :=
  if h : p.1 = 0 then 0 else (ρ ⟨p.1 - 1, by omega⟩).2.2.1
def ValidRows (ρ : Option S → Fin A → RowData A) : Prop :=
  ∀ s p, if (ρ s p).1 then (ρ s p).2.1.1 = prevHi (ρ s) p ∧ (ρ s p).2.2.1 = prevHi (ρ s) p
    else prevHi (ρ s) p ≤ (ρ s p).2.1.1 ∧ (ρ s p).2.1 ≤ (ρ s p).2.2
def parts (ℓ : ℕ) (u : List Γ) (κ : Fin K) : List Γ := (u.drop (κ.1 * ℓ)).take ℓ
end Start
section Moves
variable {I : Type} {lam : ℕ} (lab : I → Fin lam → Bool)
def sideString {B : ℕ} (len : I → ℕ) (i : Fin B → I) (g : ∀ k, Fin (len (i k)) → Bool) : List Bool :=
  (List.ofFn fun k => List.ofFn (lab (i k)) ++ List.ofFn (g k)).flatten
end Moves
end Nc.Cut
end

-- Nc.Cut.Rows
section
namespace Nc.Cut
open Finset
section Rows
variable {Γ : Type} {A : ℕ}
def ValidRow (ρ : Fin A → RowData A) (p : Fin A) : Prop :=
  if (ρ p).1 then (ρ p).2.1.1 = prevHi ρ p ∧ (ρ p).2.2.1 = prevHi ρ p
  else prevHi ρ p ≤ (ρ p).2.1.1 ∧ (ρ p).2.1 ≤ (ρ p).2.2
end Rows
section Strings
variable {Γ S : Type} [Fintype S] [DecidableEq S]
theorem length_joinSeg (X : Option S → List Γ) :
    (joinSeg X).length = ∑ s, (X s).length + (Fintype.card S + 1) := by
  have : ∀ l : List (Option S), (l.flatMap fun s => (X s).map some ++ [none]).length =
      (l.map fun s => (X s).length).sum + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_nil,
        List.map_cons, List.sum_cons, List.length_cons]
      omega
  rw [joinSeg, this, Finset.length_toList, Finset.card_univ, Fintype.card_option]
  congr 1
  exact Finset.sum_map_toList _ _
variable {c : ℕ} {cb : Option Γ → Fin c → Bool}
theorem length_strOf (X : Option S → List Γ) :
    (strOf cb X).length = (∑ s, (X s).length + (Fintype.card S + 1)) * c := by
  rw [strOf, length_bitsOf, length_joinSeg]
end Strings
end Nc.Cut
end
-- Nc.Cut.StartA
section
namespace Nc.Cut
open Finset
section Cat
variable {Γ : Type}
theorem length_parts_le {K : ℕ} (ℓ : ℕ) (u : List Γ) (κ : Fin K) : (parts ℓ u κ).length ≤ ℓ := by
  simp [parts]
end Cat
variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {K : ℕ} (mu : Letter S Unit Γ → Matrix Q Q F) (T : ℕ)
section Party
variable {T} {q : Fin (K + 1) → Q} {x : Fin K → List Γ} {R C : Option S → Fin (K + K) → List Γ}
open Classical in
theorem partyW_block (κ : Fin K) : partyW mu T q x (Fin.castAdd K κ) R C =
    if ∀ b, R none b = [] then blockW mu T (q κ.castSucc) (q κ.succ) (vec R C) else 0 := by
  rw [partyW, Fin.addCases_left]
open Classical in
theorem partyW_input (κ : Fin K) : partyW mu T q x (Fin.natAdd K κ) R C =
    if (∀ s b, R (some s) b = []) ∧ (∀ s b, C s b = []) ∧ cat (R none) = x κ then 1 else 0 := by
  rw [partyW, Fin.addCases_right]
end Party
end Nc.Cut
end
namespace Nc.Cut
section Strings
variable {I : Type} {lam : ℕ} (lab : I → Fin lam → Bool)
theorem sideString_succ {B : ℕ} (len : I → ℕ) (i : Fin (B + 1) → I) (g : ∀ k, Fin (len (i k)) → Bool) :
    sideString lab len i g = List.ofFn (lab (i 0)) ++ (List.ofFn (g 0) ++
      sideString lab len (fun k => i k.succ) fun k => g k.succ) := by
  simp [sideString, List.ofFn_succ]
theorem length_sideString {B : ℕ} (len : I → ℕ) (i : Fin B → I) (g : ∀ k, Fin (len (i k)) → Bool) :
    (sideString lab len i g).length = ∑ k, (lam + len (i k)) := by
  induction B with
  | zero => simp [sideString]
  | succ B ih =>
    rw [sideString_succ, List.length_append, List.length_append, ih, Fin.sum_univ_succ]
    simp [add_assoc]
end Strings
end Nc.Cut
-- Nc.Cut.Groups
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {A U W G : Type*} [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U]
  [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G]
def cutUnits (h0 h1 : U → A) (grp : A → G) (Cur : Finset U) : Finset U :=
  Cur.filter fun id => grp (h0 id) ≠ grp (h1 id)
def GContents (h0 h1 : U → A) (e : W) (Seen : Finset U) (grp : A → G) (g : G) : Finset (A → U → W) :=
  univ.filter fun y => ∀ a id, ¬ (grp a = g ∧ id ∈ Seen ∧ Holds h0 h1 a id) → y a id = e
def GAgree (h0 h1 : U → A) (grp : A → G) (g : G) (Cur : Finset U) (b : U → W) (y : A → U → W) : Prop :=
  (∀ id ∈ Cur, grp (h0 id) = g → grp (h1 id) = g → y (h0 id) id = y (h1 id) id) ∧
  (∀ id ∈ Cur, grp (h0 id) = g → grp (h1 id) ≠ g → y (h0 id) id = b id) ∧
  (∀ id ∈ Cur, grp (h0 id) ≠ g → grp (h1 id) = g → y (h1 id) id = b id)
theorem mem_common_iff {e : W} {New : Finset U} {z : U → W} :
    z ∈ Common e New ↔ ∀ id, id ∉ New → z id = e := by simp [Common]
theorem mem_gcontents_iff {h0 h1 : U → A} {e : W} {Seen : Finset U} {grp : A → G} {g : G} {y : A → U → W} :
    y ∈ GContents h0 h1 e Seen grp g ↔
      ∀ a id, ¬ (grp a = g ∧ id ∈ Seen ∧ Holds h0 h1 a id) → y a id = e := by
  simp [GContents]
open Classical in
noncomputable def groupVal (h0 h1 : U → A) (e : W) (Seen Cur : Finset U) (grp : A → G) (φ : A → (U → W) → F)
    (g : G) (b : U → W) : F :=
  ∑ y ∈ GContents h0 h1 e Seen grp g, if GAgree h0 h1 grp g Cur b y then
    ∏ a ∈ univ.filter (fun a => grp a = g), φ a (y a) else 0
end Nc
end
-- Nc.Plus.UnitBits
section
namespace Nc
def uwBits {ub : ℕ} : UW ub → List Bool
  | none => []
  | some w => List.ofFn w
end Nc
end

-- Nc.G.Defs
section
namespace Nc.G
open Finset
structure Law (F : Type) [CommRing F] where
  Ro : Type
  Sl : Type
  Cn : Type
  I : Type
  [fRo : Fintype Ro]
  [dRo : DecidableEq Ro]
  [fSl : Fintype Sl]
  [dSl : DecidableEq Sl]
  [fCn : Fintype Cn]
  [dCn : DecidableEq Cn]
  [fI : Fintype I]
  [dI : DecidableEq I]
  a : Sl → Ro
  b : Sl → Ro
  ab : ∀ e, a e ≠ b e
  c : Cn → Ro
  d : Cn → Ro
  cd : ∀ ν, c ν ≠ d ν
  lam : ℕ
  lab : I → Fin lam → Bool
  lab_inj : Function.Injective lab
  len : I → Cn → ℕ
  tab : (p : Ro) → (i : I) → ({e // a e = p ∨ b e = p} → Bool) →
    ((ν : {ν // c ν = p ∨ d ν = p}) → Fin (len i ν) → Bool) → F
  law : ∀ X : Ro → Sl → Bool, (if ∀ e, X (a e) e = X (b e) e then (1 : F) else 0) =
    ∑ i, ∑ g : ∀ ν, Fin (len i ν) → Bool, ∏ p, tab p i (fun e => X p e) (fun ν => g ν)
  conn : ∀ ι : Ro → I, (∀ ν, ι (c ν) = ι (d ν)) → ∀ p q, ι p = ι q
instance Law.inst_fRo {A : Type} [CommRing A] (t : Law A) : Fintype t.Ro := t.fRo
instance Law.inst_dRo {A : Type} [CommRing A] (t : Law A) : DecidableEq t.Ro := t.dRo
instance Law.inst_fSl {A : Type} [CommRing A] (t : Law A) : Fintype t.Sl := t.fSl
instance Law.inst_dSl {A : Type} [CommRing A] (t : Law A) : DecidableEq t.Sl := t.dSl
instance Law.inst_fCn {A : Type} [CommRing A] (t : Law A) : Fintype t.Cn := t.fCn
instance Law.inst_dCn {A : Type} [CommRing A] (t : Law A) : DecidableEq t.Cn := t.dCn
instance Law.inst_fI {A : Type} [CommRing A] (t : Law A) : Fintype t.I := t.fI
instance Law.inst_dI {A : Type} [CommRing A] (t : Law A) : DecidableEq t.I := t.dI
namespace Law
variable {F : Type} [CommRing F] (L : Law F)
abbrev SlAt (p : L.Ro) := {e : L.Sl // L.a e = p ∨ L.b e = p}
abbrev CnAt (p : L.Ro) := {ν : L.Cn // L.c ν = p ∨ L.d ν = p}
def slEnd (e : L.Sl) (d : Bool) : L.Ro := if d then L.b e else L.a e
def cnEnd (ν : L.Cn) (d : Bool) : L.Ro := if d then L.d ν else L.c ν
end Law
structure Sys (F : Type) [CommRing F] (A E : ℕ) where
  kind : Fin E → Law F
  part : ∀ x, (kind x).Ro → Fin A
  inj : ∀ x, Function.Injective (part x)
namespace Sys
variable {F : Type} [CommRing F] {A E : ℕ} (M : Sys F A E)
abbrev R := Σ x, (M.kind x).Ro
abbrev Z := Σ x, (M.kind x).Sl
abbrev N := Σ x, (M.kind x).Cn
def rp (r : M.R) : Fin A := M.part r.1 r.2
def zr (z : M.Z) (d : Bool) : M.R := ⟨z.1, (M.kind z.1).slEnd z.2 d⟩
def nr (ν : M.N) (d : Bool) : M.R := ⟨ν.1, (M.kind ν.1).cnEnd ν.2 d⟩
def zp (z : M.Z) (d : Bool) : Fin A := M.rp (M.zr z d)
def np (ν : M.N) (d : Bool) : Fin A := M.rp (M.nr ν d)
end Sys
def Uid (A U0 : ℕ) (N : Type) (U1 : ℕ) := (Fin A × Fin A × Fin U0) ⊕ (N × Fin U1)
namespace Uid
variable {A U0 : ℕ} {N : Type} {U1 : ℕ}
instance [Fintype N] : Fintype (Uid A U0 N U1) :=
  inferInstanceAs (Fintype ((Fin A × Fin A × Fin U0) ⊕ (N × Fin U1)))
instance [DecidableEq N] : DecidableEq (Uid A U0 N U1) :=
  inferInstanceAs (DecidableEq ((Fin A × Fin A × Fin U0) ⊕ (N × Fin U1)))
abbrev init (a b : Fin A) (k : Fin U0) : Uid A U0 N U1 := Sum.inl (a,b,k)
abbrev new (ν : N) (k : Fin U1) : Uid A U0 N U1 := Sum.inr (ν,k)
theorem splitId {motive : Uid A U0 N U1 → Prop} (u : Uid A U0 N U1)
    (init : ∀ a b k, motive (.init a b k)) (new : ∀ ν k, motive (.new ν k)) : motive u := by
  rcases u with ⟨a,b,k⟩ | ⟨ν,k⟩
  · exact init a b k
  · exact new ν k
@[simp] theorem init.injEq (a b : Fin A) (k : Fin U0) (c d : Fin A) (j : Fin U0) :
    ((init a b k : Uid A U0 N U1) = init c d j) = (a = c ∧ b = d ∧ k = j) := by
  simp [init, Uid]
@[simp] theorem new.injEq (ν : N) (k : Fin U1) (μ : N) (j : Fin U1) :
    ((new ν k : Uid A U0 N U1) = new μ j) = (ν = μ ∧ k = j) := by
  simp [new, Uid]
theorem new.inj {ν : N} {k : Fin U1} {μ : N} {j : Fin U1}
    (h : (new ν k : Uid A U0 N U1) = new μ j) : ν = μ ∧ k = j := by
  rwa [new.injEq] at h
end Uid
variable {F : Type} [CommRing F] {A A' E U0 U1 : ℕ} {N : Type} [Fintype N] [DecidableEq N]
def cparty (np : N → Bool → Fin (A + A')) : Uid A U0 N U1 → Bool → Fin (A + A')
  | .inl (a,b,_), d => Fin.castAdd A' (if d then b else a)
  | .inr (ν,_), d => np ν d
def hold0 (np : N → Bool → Fin (A + A')) (id : Uid A U0 N U1) : Fin (A + A') := cparty np id false
def hold1 (np : N → Bool → Fin (A + A')) (id : Uid A U0 N U1) : Fin (A + A') := cparty np id true
noncomputable def allIds (A U0 : ℕ) (N : Type) [Fintype N] [DecidableEq N] (U1 : ℕ) : List (Uid A U0 N U1) :=
  (univ : Finset (Uid A U0 N U1)).toList
def unum : Uid A U0 N U1 → ℕ
  | .inl (_,_,k) => k
  | .inr (_,k) => k
def ucnt (n : Fin A → Fin A → Fin (U0 + 1)) (o : N → Fin U1) : Uid A U0 N U1 → ℕ
  | .inl (a,b,_) => n a b
  | .inr (ν,_) => (o ν).1 + 1
def seen0 (n : Fin A → Fin A → Fin (U0 + 1)) : Finset (Uid A U0 N U1) :=
  univ.filter fun id => (match id with
    | .inl (a,b,k) => decide (k.1 < (n a b).1)
    | .inr (_,_) => false) = true
section Moves
variable (M : Sys F (A + A') E) {ub : ℕ}
def newUnits (x : Fin E) (o : M.N → Fin U1) : Finset (Uid A U0 M.N U1) :=
  univ.filter fun id => (match id with
    | .inl (_,_,_) => false
    | .inr (ν,k) => decide (ν.1 = x ∧ k ≤ o ν)) = true
def slotBits (t : ℕ) (ids : List (Uid A U0 N U1)) (y : Uid A U0 N U1 → UW ub) : List Bool :=
  (ids.flatMap fun id => uwBits (y id)) ++ List.replicate ((t - ids.length) * ub) false
def chString {I : Type} {lam B : ℕ} (lb : I → Fin lam → Bool) (len : I → ℕ) (i : Fin B → I)
    (g : ∀ k, Fin (len (i k)) → Bool) : List Bool :=
  (List.ofFn fun k => List.ofFn (lb (i k)) ++ List.ofFn (g k)).flatten
def ChOk (ν : N) (J : ℕ) (str : List Bool) (y : Uid A U0 N U1 → UW ub) : Prop :=
  ucount ub str = J + 1 ∧ ∀ k : Fin U1, y (.new ν k) = unitsOf ub str k
open Classical in
noncomputable def role (x : Fin E) (p : (M.kind x).Ro) (t : ℕ)
    (ids : (M.kind x).SlAt p → List (Uid A U0 M.N U1)) (o : M.N → Fin U1)
    (y : Uid A U0 M.N U1 → UW ub) : F :=
  if ∀ e, ∀ id ∈ ids e, y id ≠ none then
    ∑ i : Fin (t * ub) → (M.kind x).I,
      ∑ g : ∀ k, ∀ ν : (M.kind x).CnAt p, Fin ((M.kind x).len (i k) ν) → Bool,
        if ∀ ν : (M.kind x).CnAt p, ChOk ⟨x, ν.1⟩ (o ⟨x, ν.1⟩).1
          (chString (M.kind x).lab (fun j => (M.kind x).len j ν) i fun k => g k ν) y
        then ∏ k : Fin (t * ub), (M.kind x).tab p (i k) (fun e => (slotBits t (ids e) y).getD k false) (g k) else 0
  else 0
end Moves
section Plans
variable (M : Sys F (A + A') E)
structure Plan (M : Sys F (A + A') E) (U0 U1 : ℕ) where
  cons : (Fin A → Fin A → Fin (U0 + 1)) → (M.N → Fin U1) → M.Z → Finset (Uid A U0 M.N U1)
  num : (Fin A → Fin A → Fin (U0 + 1)) → (M.N → Fin U1) → Fin E → ℕ
  good : (Fin A → Fin A → Fin (U0 + 1)) → (M.N → Fin U1) → Fin E → Prop
namespace Plan
variable {M} (P : Plan M U0 U1) (n : Fin A → Fin A → Fin (U0 + 1)) (o : M.N → Fin U1)
def seenAt (n : Fin A → Fin A → Fin (U0 + 1)) (o : M.N → Fin U1) (x : ℕ) : Finset (Uid A U0 M.N U1) :=
  seen0 n ∪ (univ.filter fun x' : Fin E => x'.1 < x).biUnion fun x' => newUnits M x' o
def used (x : ℕ) : Finset (Uid A U0 M.N U1) :=
  (univ.filter fun z : M.Z => z.1.1 < x).biUnion fun z => P.cons n o z
def cur (x : ℕ) : Finset (Uid A U0 M.N U1) := seenAt n o x \ P.used n o x
def Poss (ub : ℕ) (x : Fin E) : Prop := ∃ ι : Fin (P.num n o x * ub) → (M.kind x).I, ∀ ν : (M.kind x).Cn,
  (o ⟨x, ν⟩).1 = (∑ k, ((M.kind x).lam + (M.kind x).len (ι k) ν)) / ub
structure Ok (cap : ℕ) : Prop where
  causal : ∀ n o o' z, (∀ ν : M.N, ν.1 < z.1 → o ν = o' ν) → P.cons n o z = P.cons n o' z
  causal' : ∀ n o o' x, (∀ ν : M.N, ν.1 < x → o ν = o' ν) → P.num n o x = P.num n o' x
  causal'' : ∀ n o o' x, (∀ ν : M.N, ν.1 ≤ x → o ν = o' ν) → (P.good n o x ↔ P.good n o' x)
  sub : ∀ n o z, P.cons n o z ⊆ P.cur n o z.1
  hold : ∀ n o z, ∀ id ∈ P.cons n o z,
    (hold0 M.np id = M.zp z false ∧ hold1 M.np id = M.zp z true) ∨
    (hold1 M.np id = M.zp z false ∧ hold0 M.np id = M.zp z true)
  disj : ∀ n o (x : Fin E) e e', e ≠ e' → Disjoint (P.cons n o ⟨x, e⟩) (P.cons n o ⟨x, e'⟩)
  card : ∀ n o z, (P.cons n o z).card ≤ P.num n o z.1
  cap : ∀ n o x, P.num n o x ≤ cap
noncomputable def ids (z : M.Z) : List (Uid A U0 M.N U1) :=
  (allIds A U0 M.N U1).filter fun id => id ∈ P.cons n o z
end Plan
variable {M} {ub : ℕ}
noncomputable def roleAt (P : Plan M U0 U1) (n : Fin A → Fin A → Fin (U0 + 1)) (o : M.N → Fin U1) (r : M.R)
    (y : Uid A U0 M.N U1 → UW ub) : F :=
  role M r.1 r.2 (P.num n o r.1) (fun e => P.ids n o ⟨r.1, e.1⟩) o y
noncomputable def partyTab (P : Plan M U0 U1) (n : Fin A → Fin A → Fin (U0 + 1)) (o : M.N → Fin U1)
    (init : (Uid A U0 M.N U1 → UW ub) → F) (a : Fin (A + A')) (y : Uid A U0 M.N U1 → UW ub) : F :=
  init y * ∏ r : M.R, if M.rp r = a then roleAt P n o r y else 1
end Plans
section Start
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
  {K c ub : ℕ} (mu : Letter S Unit Γ → Matrix Q Q F) (T : ℕ) (cb : Option Γ → Fin c → Bool)
open Classical in
noncomputable def tabInit (q : Fin (K + 1) → Q) (x : Fin K → List Γ) (ρ : Option S → Cut.RowData (K + K))
    (n : Fin (K + K) → Fin (K + K) → ℕ) (p : Fin (K + K)) (y : Uid (K + K) U0 N U1 → UW ub) : F :=
  ∑ R ∈ Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) => wordsLe Γ T,
    ∑ C ∈ Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) => wordsLe Γ T,
      if (∀ s, Cut.RowOk (ρ s) (R s)) ∧ (∀ b, ucount ub (Cut.strOf cb fun s => R s b) = n p b ∧
          ∀ k : Fin U0, y (.init p b k) = unitsOf ub (Cut.strOf cb fun s => R s b) k) ∧
        (∀ b, ucount ub (Cut.strOf cb fun s => C s b) = n b p ∧
          ∀ k : Fin U0, y (.init b p k) = unitsOf ub (Cut.strOf cb fun s => C s b) k)
      then Cut.partyW mu T q x p R C else 0
noncomputable def tabFinal {M : Sys F (K + K + A') E}
    (P : Plan M U0 U1) (q : Fin (K + 1) → Q) (x : Fin K → List Γ)
    (ρ : Option S → Fin (K + K) → Cut.RowData (K + K)) (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1))
    (o : M.N → Fin U1) (p : Fin (K + K + A')) : (Uid (K + K) U0 M.N U1 → UW ub) → F :=
  Fin.addCases (motive := fun _ => (Uid (K + K) U0 M.N U1 → UW ub) → F)
    (fun p => partyTab P n o (tabInit mu T cb q x (fun s => ρ s p) (fun a b => (n a b).1) p) (Fin.castAdd A' p))
    (fun e => partyTab P n o (fun _ => 1) (Fin.natAdd (K + K) e)) p
noncomputable def grpVal {G : Type} [DecidableEq G] {M : Sys F (K + K + A') E}
    (P : Plan M U0 U1) (q : Fin (K + 1) → Q) (x : Fin K → List Γ)
    (ρ : Option S → Fin (K + K) → Cut.RowData (K + K)) (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1))
    (o : M.N → Fin U1) (grp : Fin (K + K + A') → G) (g : G) (b : Uid (K + K) U0 M.N U1 → UW ub) : F :=
  groupVal (hold0 M.np) (hold1 M.np) none (Plan.seenAt n o E) (P.cur n o E) grp
    (tabFinal mu T cb P q x ρ n o) g b
end Start
end Nc.G
end
-- Nc.G.Move
section
namespace Nc.G
open Finset Nc.Cut
variable {F : Type} [CommRing F] {A A' E U0 U1 ub : ℕ} {M : Sys F (A + A') E}
section Slots
variable {N : Type} [Fintype N] [DecidableEq N]
theorem length_uwBits {w : UW ub} (h : w ≠ none) : (uwBits w).length = ub := by
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 h
  simp [uwBits]
theorem uwBits_inj {w w' : UW ub} (h : w ≠ none) (h' : w' ≠ none) (e : uwBits w = uwBits w') : w = w' := by
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨v', rfl⟩ := Option.ne_none_iff_exists'.1 h'
  rw [List.ofFn_injective e]
end Slots
section Role
theorem role_ne_zero {x : Fin E} {p : (M.kind x).Ro} {t : ℕ} {ids : (M.kind x).SlAt p → List (Uid A U0 M.N U1)}
    {o : M.N → Fin U1} {y : Uid A U0 M.N U1 → UW ub} (h : role M x p t ids o y ≠ 0) :
    (∀ e, ∀ id ∈ ids e, y id ≠ none) ∧ ∃ (i : Fin (t * ub) → (M.kind x).I)
      (g : ∀ k, ∀ ν : (M.kind x).CnAt p, Fin ((M.kind x).len (i k) ν) → Bool),
      (∀ ν : (M.kind x).CnAt p, ChOk ⟨x, ν.1⟩ (o ⟨x, ν.1⟩).1
        (chString (M.kind x).lab (fun j => (M.kind x).len j ν) i fun k => g k ν) y) ∧
      ∏ k : Fin (t * ub), (M.kind x).tab p (i k) (fun e => (slotBits t (ids e) y).getD k false) (g k) ≠ 0 := by
  classical
  rw [role] at h
  split_ifs at h with hy
  swap
  · exact absurd rfl h
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨g, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at h with hc
  · exact ⟨hy, i, g, hc, h⟩
  · exact absurd rfl h
theorem ChOk.ne_none {N : Type} {ν : N} {J : ℕ} {str : List Bool} {y : Uid A U0 N U1 → UW ub} (h : ChOk ν J str y)
    {k : Fin U1} (hk : k.1 ≤ J) : y (.new ν k) ≠ none := by
  rw [h.2 k, Ne, unitsOf_eq_none, h.1]
  omega
theorem role_new_ne_none {x : Fin E} {p : (M.kind x).Ro} {t : ℕ} {ids : (M.kind x).SlAt p → List (Uid A U0 M.N U1)}
    {o : M.N → Fin U1} {y : Uid A U0 M.N U1 → UW ub} (h : role M x p t ids o y ≠ 0) {ν : (M.kind x).Cn}
    (hν : (M.kind x).c ν = p ∨ (M.kind x).d ν = p) {k : Fin U1} (hk : k ≤ o ⟨x, ν⟩) : y (.new ⟨x, ν⟩ k) ≠ none := by
  obtain ⟨-, i, g, hg, -⟩ := role_ne_zero h
  exact (hg ⟨ν, hν⟩).ne_none hk
end Role
theorem length_chString {I : Type} {lam B : ℕ} (lb : I → Fin lam → Bool) (len : I → ℕ) (i : Fin B → I)
    (g : ∀ k, Fin (len (i k)) → Bool) : (chString lb len i g).length = ∑ k, (lam + len (i k)) :=
  length_sideString lb len i g
theorem new_mem_newUnits {x : Fin E} {o : M.N → Fin U1} {ν : M.N} {k : Fin U1} :
    (Uid.new ν k : Uid A U0 M.N U1) ∈ newUnits M x o ↔ ν.1 = x ∧ k ≤ o ν := by
  simp [newUnits]
theorem init_not_mem_newUnits {x : Fin E} {o : M.N → Fin U1} {a b : Fin A} {k : Fin U0} :
    (Uid.init a b k : Uid A U0 M.N U1) ∉ newUnits M x o := by
  simp [newUnits]
end Nc.G
end
-- Nc.G.PlayThm
section
namespace Nc.G
open Finset Nc.Cut
variable {F : Type} [CommRing F] {A A' E U0 U1 ub : ℕ} {M : Sys F (A + A') E}
theorem init_mem_seen0 {N : Type} [Fintype N] [DecidableEq N] {n : Fin A → Fin A → Fin (U0 + 1)} {a b : Fin A}
    {k : Fin U0} : (Uid.init a b k : Uid A U0 N U1) ∈ seen0 n ↔ k.1 < (n a b).1 := by
  simp [seen0]
theorem new_not_mem_seen0 {N : Type} [Fintype N] [DecidableEq N] {n : Fin A → Fin A → Fin (U0 + 1)} {ν : N}
    {k : Fin U1} : (Uid.new ν k : Uid A U0 N U1) ∉ seen0 n := by
  simp [seen0]
namespace Plan
variable {P : Plan M U0 U1} {n : Fin A → Fin A → Fin (U0 + 1)} {o o' : M.N → Fin U1}
theorem mem_seenAt {x : ℕ} {id : Uid A U0 M.N U1} : id ∈ seenAt n o x ↔
    id ∈ seen0 n ∨ ∃ x' : Fin E, x'.1 < x ∧ id ∈ newUnits M x' o := by
  simp [seenAt]
theorem new_mem_seenAt {x : ℕ} {ν : M.N} {k : Fin U1} :
    (Uid.new ν k : Uid A U0 M.N U1) ∈ seenAt n o x ↔ ν.1.1 < x ∧ k ≤ o ν := by
  rw [mem_seenAt]
  constructor
  · rintro (h | ⟨x', hx', h⟩)
    · exact absurd h new_not_mem_seen0
    · obtain ⟨rfl, h2⟩ := new_mem_newUnits.1 h
      exact ⟨hx', h2⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨ν.1, h1, new_mem_newUnits.2 ⟨rfl, h2⟩⟩
theorem init_mem_seenAt {x : ℕ} {a b : Fin A} {k : Fin U0} :
    (Uid.init a b k : Uid A U0 M.N U1) ∈ seenAt n o x ↔ k.1 < (n a b).1 := by
  rw [mem_seenAt, init_mem_seen0]
  refine or_iff_left ?_
  rintro ⟨x', -, h⟩
  exact init_not_mem_newUnits h
theorem mem_seenAt_end {id : Uid A U0 M.N U1} : id ∈ seenAt n o E ↔ unum id < ucnt n o id := by
  cases id using Nc.G.Uid.splitId with
  | init a b k => exact init_mem_seenAt
  | new ν k =>
    rw [new_mem_seenAt]
    simp only [unum, ucnt, Nat.lt_succ_iff, ν.1.2, true_and]
    exact Iff.rfl
theorem mem_used {x : ℕ} {id : Uid A U0 M.N U1} : id ∈ P.used n o x ↔ ∃ z : M.Z, z.1.1 < x ∧ id ∈ P.cons n o z := by
  simp [used]
theorem mem_cur {x : ℕ} {id : Uid A U0 M.N U1} : id ∈ P.cur n o x ↔ id ∈ seenAt n o x ∧
    ∀ z : M.Z, z.1.1 < x → id ∉ P.cons n o z := by
  rw [cur, Finset.mem_sdiff, mem_used]
  push Not
  exact Iff.rfl
theorem mem_ids {z : M.Z} {id : Uid A U0 M.N U1} : id ∈ P.ids n o z ↔ id ∈ P.cons n o z := by
  simp [ids, allIds]
theorem length_ids {z : M.Z} : (P.ids n o z).length = (P.cons n o z).card := by
  rw [← List.toFinset_card_of_nodup]
  · congr 1
    ext id
    rw [List.mem_toFinset, mem_ids]
  · exact (Finset.nodup_toList _).filter _
end Plan
end Nc.G
end
-- NS1.Machine
section
namespace NS1
inductive Tree where
  | nil
  | cons (a b : Tree)
  deriving DecidableEq
namespace Tree
def hd : Tree → Tree
  | nil => nil
  | cons a _ => a
def tl : Tree → Tree
  | nil => nil
  | cons _ b => b
def size : Tree → ℕ
  | nil => 1
  | cons a b => a.size + b.size + 1
def len : Tree → ℕ
  | nil => 0
  | cons _ b => b.len + 1
def path : Tree → List Bool
  | nil => []
  | cons a b => decide (a ≠ nil) :: b.path
def toList : Tree → List Tree
  | nil => []
  | cons a b => a :: b.toList
def num : ℕ → Tree
  | 0 => nil
  | k + 1 => cons nil (num k)
def one : Tree := cons nil nil
def bit (b : Bool) : Tree := if b then one else nil
def ofBits : List Bool → Tree
  | [] => nil
  | b :: w => cons (bit b) (ofBits w)
@[simp] theorem hd_cons (a b : Tree) : (cons a b).hd = a := rfl
@[simp] theorem tl_cons (a b : Tree) : (cons a b).tl = b := rfl
@[simp] theorem hd_nil : nil.hd = nil := rfl
@[simp] theorem tl_nil : nil.tl = nil := rfl
@[simp] theorem len_num (k : ℕ) : (num k).len = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [num, len, ih]
theorem size_pos (x : Tree) : 0 < x.size := by cases x <;> simp [size]
theorem size_hd_le (x : Tree) : x.hd.size ≤ x.size := by
  cases x with
  | nil => exact le_rfl
  | cons a b => simp only [hd, size]; omega
theorem size_tl_le (x : Tree) : x.tl.size ≤ x.size := by
  cases x with
  | nil => exact le_rfl
  | cons a b => simp only [tl, size]; omega
@[simp] theorem path_ofBits (w : List Bool) : (ofBits w).path = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [ofBits, path, ih]
    cases b <;> simp [bit, one]
theorem bit_ne_nil {b : Bool} : bit b ≠ nil ↔ b = true := by cases b <;> simp [bit, one]
theorem size_ofBits (w : List Bool) : (ofBits w).size ≤ 4 * w.length + 1 := by
  induction w with
  | nil => simp [ofBits, size]
  | cons b w ih =>
    have : (bit b).size ≤ 3 := by cases b <;> simp [bit, one, size]
    simp only [ofBits, size, List.length_cons]
    omega
end Tree
open _root_.NS1.Tree
inductive Fm where
  | quote (c : Tree)
  | id
  | hd (a : Fm)
  | tl (a : Fm)
  | cons (a b : Fm)
  | ite (a b c : Fm)
  | run (a b : Fm)
  | guess
  | fail
  | theta (a : Fm)
  | mul (a : Fm)
namespace Fm
def code : Fm → Tree
  | quote c => .cons (num 0) c
  | id => .cons (num 1) .nil
  | hd a => .cons (num 2) a.code
  | tl a => .cons (num 3) a.code
  | cons a b => .cons (num 4) (.cons a.code b.code)
  | ite a b c => .cons (num 5) (.cons a.code (.cons b.code c.code))
  | run a b => .cons (num 6) (.cons a.code b.code)
  | guess => .cons (num 7) .nil
  | fail => .cons (num 8) .nil
  | theta a => .cons (num 9) a.code
  | mul a => .cons (num 10) a.code
def ofTree : Tree → Fm
  | .nil => quote .nil
  | .cons o a =>
    match o.len with
    | 0 => quote a
    | 1 => id
    | 2 => hd (ofTree a)
    | 3 => tl (ofTree a)
    | 4 => cons (ofTree a.hd) (ofTree a.tl)
    | 5 => ite (ofTree a.hd) (ofTree a.tl.hd) (ofTree a.tl.tl)
    | 6 => run (ofTree a.hd) (ofTree a.tl)
    | 7 => guess
    | 8 => fail
    | 9 => theta (ofTree a)
    | 10 => mul (ofTree a)
    | _ => fail
  termination_by x => x.size
  decreasing_by
    all_goals
      have h1 := size_hd_le a
      have h2 := size_tl_le a
      have h3 := size_hd_le a.tl
      have h4 := size_tl_le a.tl
      simp only [Tree.size]
      omega
theorem ofTree_code (F : Fm) : ofTree F.code = F := by
  induction F with
  | quote c => rw [code, ofTree]; rfl
  | id => rw [code, ofTree]; rfl
  | hd a ih => rw [code, ofTree]; simp [ih]
  | tl a ih => rw [code, ofTree]; simp [ih]
  | cons a b iha ihb => rw [code, ofTree]; simp [iha, ihb]
  | ite a b c iha ihb ihc => rw [code, ofTree]; simp [iha, ihb, ihc]
  | run a b iha ihb => rw [code, ofTree]; simp [iha, ihb]
  | guess => rw [code, ofTree]; simp
  | fail => rw [code, ofTree]; simp
  | theta a ih => rw [code, ofTree]; simp [ih]
  | mul a ih => rw [code, ofTree]; simp [ih]
end Fm
variable {A : Type} [CommRing A]
structure Run (A : Type) where
  cost : ℕ
  th : A
  bill : List (List Bool)
  out : Tree
namespace Run
def seq (r s : Run A) : Run A := ⟨r.cost + s.cost, r.th * s.th, r.bill ++ s.bill, s.out⟩
def tick (r : Run A) (o : Tree) : Run A := ⟨r.cost + 1, r.th, r.bill, o⟩
def det (k : ℕ) (o : Tree) : Run A := ⟨k, 1, [], o⟩
end Run
inductive Ev (θ : List Bool → A) : Fm → Tree → List (Run A) → Prop
  | quote (c x : Tree) : Ev θ (.quote c) x [.det 1 c]
  | id (x : Tree) : Ev θ .id x [.det 1 x]
  | hd {a : Fm} {x : Tree} {l : List (Run A)} : Ev θ a x l → Ev θ (.hd a) x (l.map fun r => r.tick r.out.hd)
  | tl {a : Fm} {x : Tree} {l : List (Run A)} : Ev θ a x l → Ev θ (.tl a) x (l.map fun r => r.tick r.out.tl)
  | cons {a b : Fm} {x : Tree} {la lb : List (Run A)} : Ev θ a x la → Ev θ b x lb →
      Ev θ (.cons a b) x (la.flatMap fun r => lb.map fun s => (r.seq s).tick (.cons r.out s.out))
  | ite {a b c : Fm} {x : Tree} {la : List (Run A)} {L : Run A → List (Run A)} : Ev θ a x la →
      (∀ r ∈ la, r.out ≠ .nil → Ev θ b x (L r)) → (∀ r ∈ la, r.out = .nil → Ev θ c x (L r)) →
      Ev θ (.ite a b c) x (la.flatMap fun r => (L r).map fun s => (r.seq s).tick s.out)
  | run {a b : Fm} {x : Tree} {la lb : List (Run A)} {L : Run A → Run A → List (Run A)} : Ev θ a x la → Ev θ b x lb →
      (∀ r ∈ la, ∀ s ∈ lb, Ev θ (Fm.ofTree r.out) s.out (L r s)) →
      Ev θ (.run a b) x (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out)
  | guess (x : Tree) : Ev θ .guess x [.det 1 .nil, .det 1 Tree.one]
  | fail (x : Tree) : Ev θ .fail x []
  | theta {a : Fm} {x : Tree} {l : List (Run A)} : Ev θ a x l →
      Ev θ (.theta a) x (l.map fun r => ⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩)
  | mul {a : Fm} {x : Tree} {l : List (Run A)} : Ev θ a x l →
      Ev θ (.mul a) x (l.map fun r => ⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩)
variable {θ : List Bool → A}
theorem Ev.unique {F : Fm} {x : Tree} {l l' : List (Run A)} (h : Ev θ F x l) (h' : Ev θ F x l') : l = l' := by
  induction h generalizing l' with
  | quote c x => cases h'; rfl
  | id x => cases h'; rfl
  | hd _ ih => cases h' with | hd h => rw [ih h]
  | tl _ ih => cases h' with | tl h => rw [ih h]
  | cons _ _ iha ihb => cases h' with | cons ha hb => rw [iha ha, ihb hb]
  | ite _ _ _ iha ihb ihc =>
    cases h' with
    | ite ha hb hc =>
      obtain rfl := iha ha
      refine List.flatMap_congr fun r hr => ?_
      by_cases h : r.out = .nil
      · rw [ihc r hr h (hc r hr h)]
      · rw [ihb r hr h (hb r hr h)]
  | run _ _ _ iha ihb ih =>
    cases h' with
    | run ha hb h =>
      obtain rfl := iha ha
      obtain rfl := ihb hb
      refine List.flatMap_congr fun r hr => List.flatMap_congr fun s hs => ?_
      rw [ih r hr s hs (h r hr s hs)]
  | guess x => cases h'; rfl
  | fail x => cases h'; rfl
  | theta _ ih => cases h' with | theta h => rw [ih h]
  | mul _ ih => cases h' with | mul h => rw [ih h]
variable (θ) in
def Hl (F : Fm) (x : Tree) : Prop := ∃ l, Ev θ F x l
open Classical in
variable (θ) in
noncomputable def evl (F : Fm) (x : Tree) : List (Run A) := if h : Hl θ F x then h.choose else []
theorem Hl.ev {F : Fm} {x : Tree} (h : Hl θ F x) : Ev θ F x (evl θ F x) := by
  rw [evl, dif_pos h]
  exact h.choose_spec
theorem Ev.hl {F : Fm} {x : Tree} {l : List (Run A)} (h : Ev θ F x l) : Hl θ F x := ⟨l, h⟩
theorem Ev.evl {F : Fm} {x : Tree} {l : List (Run A)} (h : Ev θ F x l) : evl θ F x = l := h.hl.ev.unique h
theorem Ev.run' {a b : Fm} {x : Tree} {la lb : List (Run A)} (ha : Ev θ a x la) (hb : Ev θ b x lb)
    (h : ∀ r ∈ la, ∀ s ∈ lb, Hl θ (Fm.ofTree r.out) s.out) : Ev θ (.run a b) x
      (la.flatMap fun r => lb.flatMap fun s => (NS1.evl θ (Fm.ofTree r.out) s.out).map fun t =>
        ((r.seq s).seq t).tick t.out) :=
  .run ha hb fun r hr s hs => (h r hr s hs).ev
def Dt (θ : List Bool → A) (F : Fm) (x o : Tree) (k : ℕ) : Prop := Ev θ F x [.det k o]
theorem Dt.quote (c x : Tree) : Dt θ (.quote c) x c 1 := Ev.quote c x
theorem Dt.id (x : Tree) : Dt θ .id x x 1 := Ev.id x
theorem Dt.hd {a : Fm} {x o : Tree} {k : ℕ} (h : Dt θ a x o k) : Dt θ (.hd a) x o.hd (k + 1) := Ev.hd h
theorem Dt.tl {a : Fm} {x o : Tree} {k : ℕ} (h : Dt θ a x o k) : Dt θ (.tl a) x o.tl (k + 1) := Ev.tl h
theorem Dt.cons {a b : Fm} {x o p : Tree} {k j : ℕ} (ha : Dt θ a x o k) (hb : Dt θ b x p j) :
    Dt θ (.cons a b) x (.cons o p) (k + j + 1) := by
  have := Ev.cons ha hb
  simpa [Dt, Run.det, Run.seq, Run.tick] using this
def Run.delay (k : ℕ) (r : Run A) : Run A := ⟨k + r.cost, r.th, r.bill, r.out⟩
theorem Ev.ite_true {a b c : Fm} {x o : Tree} {k : ℕ} {l : List (Run A)} (ha : Dt θ a x o k) (ho : o ≠ .nil)
    (hb : Ev θ b x l) : Ev θ (.ite a b c) x (l.map (Run.delay (k + 1))) := by
  have := Ev.ite (c := c) (L := fun _ => l) ha (fun r _ _ => hb) (fun r hr h => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact absurd h ho)
  convert this using 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine List.map_congr_left fun r _ => ?_
  simp [Run.delay, Run.det, Run.seq, Run.tick]
  omega
theorem Ev.ite_false {a b c : Fm} {x : Tree} {k : ℕ} {l : List (Run A)} (ha : Dt θ a x .nil k)
    (hc : Ev θ c x l) : Ev θ (.ite a b c) x (l.map (Run.delay (k + 1))) := by
  have := Ev.ite (b := b) (L := fun _ => l) ha (fun r hr h => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact absurd rfl h) (fun r _ _ => hc)
  convert this using 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine List.map_congr_left fun r _ => ?_
  simp [Run.delay, Run.det, Run.seq, Run.tick]
  omega
theorem Ev.run_det {a b : Fm} {x p d : Tree} {k j : ℕ} {l : List (Run A)} (ha : Dt θ a x p k) (hb : Dt θ b x d j)
    (h : Ev θ (Fm.ofTree p) d l) : Ev θ (.run a b) x (l.map (Run.delay (k + j + 1))) := by
  have := Ev.run (L := fun _ _ => l) ha hb (fun r hr s hs => by
    simp only [List.mem_singleton] at hr hs
    subst hr hs
    exact h)
  convert this using 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine List.map_congr_left fun r _ => ?_
  simp [Run.delay, Run.det, Run.seq, Run.tick]
  omega
def lett (e body : Fm) : Fm := .run (.quote body.code) e
theorem Ev.lett {e body : Fm} {x : Tree} {le : List (Run A)} (he : Ev θ e x le)
    (h : ∀ s ∈ le, Hl θ body s.out) : Ev θ (lett e body) x
      (le.flatMap fun s => (NS1.evl θ body s.out).map fun t => ⟨s.cost + t.cost + 2, s.th * t.th, s.bill ++ t.bill, t.out⟩) := by
  have := Ev.run' (Dt.quote (θ := θ) body.code x) he (fun r hr s hs => by
    simp only [List.mem_singleton] at hr
    subst hr
    simp only [Run.det, Fm.ofTree_code]
    exact h s hs)
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
  refine Eq.mp ?_ this
  unfold NS1.lett
  congr 1
  refine List.flatMap_congr fun s _ => ?_
  simp only [Run.det, Fm.ofTree_code]
  refine List.map_congr_left fun r _ => ?_
  simp only [Run.seq, Run.tick, one_mul, List.nil_append, Run.mk.injEq, and_true]
  omega
end NS1
end

-- NS1.Interp
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
variable {R : Type} [CommRing R]
def decw : List Bool → Option (List Bool)
  | [] => Option.none
  | true :: w => some (false :: w)
  | false :: w => (decw w).map (true :: ·)
theorem length_decw {w w' : List Bool} (h : decw w = some w') : w'.length = w.length := by
  induction w generalizing w' with
  | nil => simp [decw] at h
  | cons b w ih =>
    cases b with
    | true =>
      simp only [decw, Option.some.injEq] at h
      subst h
      rfl
    | false =>
      simp only [decw, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      simp [ih hv]
theorem Dt.ite_true {a b c : Fm} {x o p : Tree} {k j : ℕ} (ha : Dt θ a x o k) (ho : o ≠ .nil) (hb : Dt θ b x p j) :
    Dt θ (.ite a b c) x p (k + 1 + j) := Ev.ite_true (c := c) ha ho hb
theorem Dt.ite_false {a b c : Fm} {x p : Tree} {k j : ℕ} (ha : Dt θ a x .nil k) (hc : Dt θ c x p j) :
    Dt θ (.ite a b c) x p (k + 1 + j) := Ev.ite_false (b := b) ha hc
theorem Dt.run {a b : Fm} {x p d o : Tree} {k j i : ℕ} (ha : Dt θ a x p k) (hb : Dt θ b x d j)
    (h : Dt θ (Fm.ofTree p) d o i) : Dt θ (.run a b) x o (k + j + 1 + i) := Ev.run_det ha hb h
def DW : Fm := .ite (.tl .id)
  (.ite (.hd (.tl .id)) (.cons (.quote .nil) (.tl (.tl .id)))
    (.cons (.quote one) (.run (.hd .id) (.cons (.hd .id) (.tl (.tl .id)))))) .fail
theorem DW_some {w w' : List Bool} (h : decw w = some w') :
    ∃ k ≤ 20 * w.length, Dt θ DW (.cons DW.code (ofBits w)) (ofBits w') k := by
  induction w generalizing w' with
  | nil => simp [decw] at h
  | cons b w ih =>
    cases b with
    | true =>
      simp only [decw, Option.some.injEq] at h
      subst h
      refine ⟨_, ?_, Dt.ite_true (.tl (.id _)) (by simp [ofBits]) (Dt.ite_true (.hd (.tl (.id _)))
        (by simp [ofBits, bit, one]) (.cons (.quote _ _) (.tl (.tl (.id _)))))⟩
      simp only [List.length_cons]
      omega
    | false =>
      simp only [decw, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      obtain ⟨k, hk, hd⟩ := ih hv
      have hd' : Dt θ (Fm.ofTree DW.code) (.cons DW.code (ofBits w)) (ofBits v) k := by rwa [Fm.ofTree_code]
      refine ⟨_, ?_, Dt.ite_true (.tl (.id _)) (by simp [ofBits]) (Dt.ite_false (.hd (.tl (.id _)))
        (.cons (.quote _ _) (.run (.hd (.id _)) (.cons (.hd (.id _)) (.tl (.tl (.id _)))) hd')))⟩
      simp only [List.length_cons]
      omega
theorem flatMap_single {α β : Type*} (l : List α) (g : α → β) : (l.flatMap fun a => [g a]) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]
namespace KT
def val : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * val w
end KT
theorem decw_val (w : List Bool) : (decw w = none ∧ KT.val w = 0) ∨ ∃ w', decw w = some w' ∧ KT.val w = KT.val w' + 1 := by
  induction w with
  | nil => left; simp [decw, KT.val]
  | cons b w ih =>
    cases b with
    | true => right; exact ⟨false :: w, rfl, by simp [KT.val]; omega⟩
    | false =>
      rcases ih with ⟨h1, h2⟩ | ⟨w', h1, h2⟩
      · left; simp [decw, h1, KT.val, h2]
      · right
        refine ⟨true :: w', by simp [decw, h1], ?_⟩
        simp only [KT.val, h2]
        simp
        omega
theorem sum_flatMap_map {α β : Type*} (l : List α) (f : α → List β) (g : β → R) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]
def pval (l : List (Run A)) : A := (l.map Run.th).sum
theorem size_num (k : ℕ) : (num k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [num, Tree.size, ih]; omega
def app (p : Tree) (e : Fm) : Fm := .run (.quote p) e
theorem Ev.app {p x : Tree} {e : Fm} {le : List (Run A)} (he : Ev θ e x le)
    (h : ∀ s ∈ le, Hl θ (Fm.ofTree p) s.out) : Ev θ (app p e) x
      (le.flatMap fun s => (NS1.evl θ (Fm.ofTree p) s.out).map fun t => ((Run.det 1 p).seq s).seq t |>.tick t.out) := by
  have := Ev.run' (Dt.quote (θ := θ) p x) he (fun r hr s hs => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact h s hs)
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
  exact this
theorem mem_app {p : Tree} {le : List (Run A)} {u : Run A}
    (h : u ∈ le.flatMap fun s => (NS1.evl θ (Fm.ofTree p) s.out).map fun t =>
      ((Run.det 1 p).seq s).seq t |>.tick t.out) :
    ∃ s ∈ le, ∃ t ∈ NS1.evl θ (Fm.ofTree p) s.out, u.cost = s.cost + t.cost + 2 ∧ u.bill = s.bill ++ t.bill ∧
      u.out = t.out ∧ u.th = s.th * t.th := by
  rw [List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  rw [List.mem_map] at h
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨s, hs, t, ht, ?_, ?_, rfl, ?_⟩
  · simp only [Run.seq, Run.tick, Run.det]
    omega
  · simp [Run.seq, Run.tick, Run.det]
  · simp [Run.seq, Run.tick, Run.det]
def lg (n : ℕ) : ℕ := Nat.log 2 n + 1
def Plain (θ : List Bool → A) (T : ℕ) (z : Tree) : Prop :=
  Hl θ (Fm.ofTree z.hd) z.tl ∧ ∀ r ∈ evl θ (Fm.ofTree z.hd) z.tl, r.bill = [] ∧ r.cost ≤ T
noncomputable def pv (θ : List Bool → A) (z : Tree) : A := pval (evl θ (Fm.ofTree z.hd) z.tl)
structure CutProg (θ : List Bool → A) (H v τ s : ℕ) (G : Tree) : Prop where
  size : G.size ≤ v ^ H
  list : ∀ z, z.size ≤ s → Hl θ (Fm.ofTree G) z ∧ ∀ r ∈ evl θ (Fm.ofTree G) z, r.bill = [] ∧ r.cost * v ^ 24 ≤ τ ∧
    r.out.toList.length * v ^ H ≤ τ * v ^ 2 ∧ ∀ y ∈ r.out.toList, y.size ≤ v ^ (H - 32)
  val : ∀ z, z.size ≤ s → Plain θ τ z →
    (∀ r ∈ evl θ (Fm.ofTree G) z, ∀ y ∈ r.out.toList, Plain θ (v ^ H) y) ∧
    pv θ z = ((evl θ (Fm.ofTree G) z).map fun r => r.th * (r.out.toList.map (pv θ)).prod).sum
def CutHyp (θ : List Bool → A) (H C₀ v₀ : ℕ) : Prop :=
  ∀ v, v₀ ≤ v → ∀ α τ s, lg v ^ (C₀ * α) ≤ v → v ^ H ≤ τ → τ ≤ v ^ (H * α) → s * v ^ 48 ≤ τ →
    ∃ G, CutProg θ H v τ s G
section Logs
theorem lt_two_pow_lg (n : ℕ) : n < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) n
theorem lg_mono {a b : ℕ} (h : a ≤ b) : lg a ≤ lg b := Nat.succ_le_succ (Nat.log_mono_right h)
theorem lg_pow_le {n k : ℕ} (hk : 1 ≤ k) : lg (n ^ k) ≤ k * lg n := by
  have h1 : n ^ k < 2 ^ (k * lg n) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (lt_two_pow_lg n) (by omega)
  unfold lg at h1 ⊢
  refine Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow' ?_ h1)
  have : 1 * 1 ≤ k * (Nat.log 2 n + 1) := Nat.mul_le_mul hk (by omega)
  omega
theorem le_lg_pow {n k : ℕ} (hn : n ≠ 0) : k * (lg n - 1) + 1 ≤ lg (n ^ k) := by
  unfold lg
  rw [Nat.add_sub_cancel]
  refine Nat.succ_le_succ (Nat.le_log_of_pow_le (by norm_num) ?_)
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn) k
theorem le_lg_of_two_pow_le {n k : ℕ} (h : 2 ^ k ≤ n) : k + 1 ≤ lg n :=
  Nat.succ_le_succ (Nat.le_log_of_pow_le (by norm_num) h)
theorem two_pow_lg_le {n : ℕ} (hn : n ≠ 0) : 2 ^ (lg n - 1) ≤ n := by
  unfold lg
  rw [Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 hn
theorem poly_lg (c k : ℕ) : ∃ n₀, ∀ n, n₀ ≤ n → c * lg n ^ k ≤ n := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 2 by norm_num)
  have h2 : ∀ᶠ L : ℕ in Filter.atTop, (L : ℝ) ^ k / 2 ^ L < 1 / (2 * (c + 1)) :=
    h1.eventually (gt_mem_nhds (by positivity))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 h2
  refine ⟨2 ^ L₀ + 1, fun n hn => ?_⟩
  have hp : 1 ≤ 2 ^ L₀ := Nat.one_le_two_pow
  have hn0 : n ≠ 0 := by omega
  have hL : L₀ ≤ lg n := (Nat.le_succ _).trans (le_lg_of_two_pow_le (by omega))
  have h3 := hL₀ (lg n) hL
  have h4 := two_pow_lg_le hn0
  have hlg : 1 ≤ lg n := by unfold lg; omega
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h3
  have h5 : (c : ℝ) * (lg n : ℝ) ^ k ≤ 2 ^ (lg n - 1) := by
    have e : (2 : ℝ) ^ lg n = 2 * 2 ^ (lg n - 1) := by
      have : lg n = lg n - 1 + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [e] at h3
    have : (0 : ℝ) ≤ (lg n : ℝ) ^ k := by positivity
    nlinarith
  have h6 : c * lg n ^ k ≤ 2 ^ (lg n - 1) := by exact_mod_cast h5
  exact h6.trans h4
end Logs
theorem lg_ge_two {u : ℕ} (hu : 4 ≤ u) : 2 ≤ lg u := le_trans (by norm_num) (le_lg_of_two_pow_le (k := 2) (by omega))
end NS1
end
-- NS1.Comp
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
def wsum (Q : List (A × Tree)) (φ : Tree → A) : A := (Q.map fun q => q.1 * φ q.2).sum
@[simp] theorem wsum_nil (φ : Tree → A) : wsum ([] : List (A × Tree)) φ = 0 := rfl
@[simp] theorem wsum_cons (q : A × Tree) (Q : List (A × Tree)) (φ : Tree → A) :
    wsum (q :: Q) φ = q.1 * φ q.2 + wsum Q φ := by simp [wsum]
theorem wsum_append (Q Q' : List (A × Tree)) (φ : Tree → A) : wsum (Q ++ Q') φ = wsum Q φ + wsum Q' φ := by
  simp [wsum]
theorem wsum_congr {Q : List (A × Tree)} {φ φ' : Tree → A} (h : ∀ q ∈ Q, φ q.2 = φ' q.2) : wsum Q φ = wsum Q φ' := by
  unfold wsum
  congr 1
  exact List.map_congr_left fun q hq => by rw [h q hq]
def bindW (Q : List (A × Tree)) (R : Tree → List (A × Tree)) : List (A × Tree) :=
  Q.flatMap fun q => (R q.2).map fun p => (q.1 * p.1, p.2)
theorem wsum_bindW (Q : List (A × Tree)) (R : Tree → List (A × Tree)) (φ : Tree → A) :
    wsum (bindW Q R) φ = wsum Q fun o => wsum (R o) φ := by
  unfold wsum bindW
  rw [sum_flatMap_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, mul_assoc]
theorem mem_bindW {Q : List (A × Tree)} {R : Tree → List (A × Tree)} {p : A × Tree} (h : p ∈ bindW Q R) :
    ∃ q ∈ Q, ∃ r ∈ R q.2, p.2 = r.2 ∧ p.1 = q.1 * r.1 := by
  unfold bindW at h
  rw [List.mem_flatMap] at h
  obtain ⟨q, hq, h⟩ := h
  rw [List.mem_map] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨q, hq, r, hr, rfl, rfl⟩
theorem mem_bindW_of {Q : List (A × Tree)} {R : Tree → List (A × Tree)} {q r : A × Tree} (hq : q ∈ Q)
    (hr : r ∈ R q.2) : (q.1 * r.1, r.2) ∈ bindW Q R :=
  List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨r, hr, rfl⟩⟩
def Does (θ : List Bool → A) (F : Fm) (x : Tree) (Q : List (A × Tree)) (c : ℕ) : Prop :=
  ∃ l, Ev θ F x l ∧ (∀ r ∈ l, r.bill = [] ∧ r.cost ≤ c ∧ ∃ q ∈ Q, q.2 = r.out) ∧
    ∀ φ : Tree → A, (l.map fun r => r.th * φ r.out).sum = wsum Q φ
def Gives (θ : List Bool → A) (F : Fm) (x o : Tree) (c : ℕ) : Prop := Does θ F x [(1, o)] c
namespace Does
variable {F G H : Fm} {x : Tree} {Q : List (A × Tree)} {c d : ℕ}
theorem mono (h : Does θ F x Q c) (hc : c ≤ d) : Does θ F x Q d := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, fun r hr => ⟨(h2 r hr).1, (h2 r hr).2.1.trans hc, (h2 r hr).2.2⟩, h3⟩
theorem congr {Q' : List (A × Tree)} (h : Does θ F x Q c) (h1 : ∀ q ∈ Q, ∃ q' ∈ Q', q'.2 = q.2)
    (h2 : ∀ φ : Tree → A, wsum Q φ = wsum Q' φ) : Does θ F x Q' c := by
  obtain ⟨l, e1, e2, e3⟩ := h
  refine ⟨l, e1, fun r hr => ⟨(e2 r hr).1, (e2 r hr).2.1, ?_⟩, fun φ => (e3 φ).trans (h2 φ)⟩
  obtain ⟨q, hq, hqr⟩ := (e2 r hr).2.2
  obtain ⟨q', hq', e⟩ := h1 q hq
  exact ⟨q', hq', e.trans hqr⟩
theorem hl (h : Does θ F x Q c) : Hl θ F x := by
  obtain ⟨l, h1, -⟩ := h
  exact h1.hl
theorem evl (h : Does θ F x Q c) : (∀ r ∈ NS1.evl θ F x, r.bill = [] ∧ r.cost ≤ c ∧ ∃ q ∈ Q, q.2 = r.out) ∧
    ∀ φ : Tree → A, ((NS1.evl θ F x).map fun r => r.th * φ r.out).sum = wsum Q φ := by
  obtain ⟨l, h1, h2, h3⟩ := h
  rw [h1.evl]
  exact ⟨h2, h3⟩
theorem plain (h : Does θ F x Q c) : Plain θ c (.cons F.code x) ∧ pv θ (.cons F.code x) = (Q.map Prod.fst).sum := by
  obtain ⟨h1, h2⟩ := h.evl
  refine ⟨⟨?_, fun r hr => ?_⟩, ?_⟩
  · simp only [hd_cons, tl_cons, Fm.ofTree_code]
    exact h.hl
  · simp only [hd_cons, tl_cons, Fm.ofTree_code] at hr
    exact ⟨(h1 r hr).1, (h1 r hr).2.1⟩
  · simp only [pv, hd_cons, tl_cons, Fm.ofTree_code, pval]
    have := h2 fun _ => 1
    simpa [wsum] using this
theorem of_dt {o : Tree} (h : Dt θ F x o c) : Does θ F x [(1, o)] c := by
  refine ⟨_, h, ?_, fun φ => ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨rfl, le_rfl, (1, o), List.mem_singleton_self _, rfl⟩
  · simp [Run.det]
theorem cons {R : List (A × Tree)} (hF : Does θ F x Q c) (hG : Does θ G x R d) : Does θ (.cons F G) x
    (Q.flatMap fun q => R.map fun r => (q.1 * r.1, .cons q.2 r.2)) (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  refine ⟨_, Ev.cons e1 f1, ?_, fun φ => ?_⟩
  · intro r hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    obtain ⟨r1, h1, r2, h2, rfl⟩ := hr
    obtain ⟨a1, a2, q, hq, a3⟩ := e2 r1 h1
    obtain ⟨b1, b2, p, hp, b3⟩ := f2 r2 h2
    refine ⟨?_, ?_, (q.1 * p.1, .cons q.2 p.2), List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨p, hp, rfl⟩⟩, ?_⟩
    · simp [Run.seq, Run.tick, a1, b1]
    · simp only [Run.seq, Run.tick]
      omega
    · simp [Run.tick, a3, b3]
  · rw [sum_flatMap_map]
    have h1 : ∀ r : Run A, ((l'.map fun s => (r.seq s).tick (.cons r.out s.out)).map fun u => u.th * φ u.out).sum =
        r.th * wsum R fun o => φ (.cons r.out o) := by
      intro r
      rw [← f3, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, mul_assoc]
    simp only [h1]
    rw [e3 fun o => wsum R fun o' => φ (.cons o o'), wsum, wsum, sum_flatMap_map]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [wsum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, mul_assoc]
theorem app {p : Tree} {R : Tree → List (A × Tree)} (hF : Does θ F x Q c)
    (hG : ∀ q ∈ Q, Does θ (Fm.ofTree p) q.2 (R q.2) d) : Does θ (app p F) x (bindW Q R) (c + d + 2) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  have hG' : ∀ s ∈ l, Does θ (Fm.ofTree p) s.out (R s.out) d := by
    intro s hs
    obtain ⟨-, -, q, hq, h⟩ := e2 s hs
    rw [← h]
    exact hG q hq
  refine ⟨_, Ev.app e1 fun s hs => (hG' s hs).hl, ?_, fun φ => ?_⟩
  · intro u hu
    obtain ⟨s, hs, t, ht, h1, h2, h3, -⟩ := mem_app hu
    obtain ⟨a1, a2, q, hq, a3⟩ := e2 s hs
    obtain ⟨b1, b2, r, hr, b3⟩ := (hG' s hs).evl.1 t ht
    rw [← a3] at hr
    refine ⟨by rw [h2, a1, b1]; rfl, by omega, (q.1 * r.1, r.2), mem_bindW_of hq hr, ?_⟩
    rw [h3, ← b3]
  · rw [wsum_bindW, sum_flatMap_map, ← wsum_congr (φ := fun o => ((NS1.evl θ (Fm.ofTree p) o).map fun t =>
      t.th * φ t.out).sum) (fun q hq => (hG q hq).evl.2 φ), ← e3]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, Run.seq, Run.tick, Run.det, one_mul, mul_assoc]
theorem lett {R : Tree → List (A × Tree)} (hF : Does θ F x Q c) (hG : ∀ q ∈ Q, Does θ G q.2 (R q.2) d) :
    Does θ (lett F G) x (bindW Q R) (c + d + 2) :=
  app (p := G.code) hF (by rw [Fm.ofTree_code]; exact hG)
theorem letk {R : Tree → List (A × Tree)} (hF : Does θ F x Q c) (hG : ∀ q ∈ Q, Does θ G (.cons x q.2) (R q.2) d) :
    Does θ (NS1.lett (.cons .id F) G) x (bindW Q R) (c + d + 4) := by
  have h1 := (of_dt (Dt.id x)).cons hF
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul] at h1
  have h2 := h1.lett (G := G) (R := fun o => R o.tl) (d := d) (by
    intro q hq
    rw [List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact hG q' hq')
  refine (h2.congr ?_ fun φ => ?_).mono (by omega)
  · intro p hp
    obtain ⟨q, hq, r, hr, h3, h4⟩ := mem_bindW hp
    rw [List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact ⟨_, mem_bindW_of hq' hr, h3.symm⟩
  · rw [wsum_bindW, wsum_bindW]
    simp [wsum, Function.comp_def]
theorem run {p y : Tree} {R : List (A × Tree)} {e : ℕ} (hF : Gives θ F x p c) (hG : Gives θ G x y d)
    (h : Does θ (Fm.ofTree p) y R e) : Does θ (.run F G) x R (c + d + e + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  have ho : ∀ r ∈ l, r.out = p := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  have ho' : ∀ r ∈ l', r.out = y := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := f2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.run' e1 f1 fun r hr s hs => by rw [ho r hr, ho' s hs]; exact h.hl, ?_, fun φ => ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, t, ht, rfl⟩ := hu
    rw [ho r hr, ho' s hs] at ht
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, -⟩ := f2 s hs
    obtain ⟨c1, c2, c3⟩ := h.evl.1 t ht
    refine ⟨by simp [Run.seq, Run.tick, a1, b1, c1], ?_, c3⟩
    simp only [Run.seq, Run.tick]
    omega
  · rw [sum_flatMap_map]
    have h1 : ∀ r ∈ l, ((l'.flatMap fun s => (NS1.evl θ (Fm.ofTree r.out) s.out).map fun t =>
        ((r.seq s).seq t).tick t.out).map fun u => u.th * φ u.out).sum = r.th * wsum R φ := by
      intro r hr
      rw [sum_flatMap_map]
      have h2 : ∀ s ∈ l', (((NS1.evl θ (Fm.ofTree r.out) s.out).map fun t =>
          ((r.seq s).seq t).tick t.out).map fun u => u.th * φ u.out).sum = s.th * (r.th * wsum R φ) := by
        intro s hs
        rw [ho r hr, ho' s hs, List.map_map, ← h.evl.2 φ, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp_apply, Run.seq, Run.tick]
        ring
      rw [List.map_congr_left h2]
      have := f3 fun _ => r.th * wsum R φ
      rw [this]
      simp [wsum]
    rw [List.map_congr_left h1]
    have := e3 fun _ => wsum R φ
    rw [this]
    simp [wsum]
theorem ite_true {o : Tree} (hF : Gives θ F x o c) (ho : o ≠ .nil) (hG : Does θ G x Q d) :
    Does θ (.ite F G H) x Q (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  have hout : ∀ r ∈ l, r.out = o := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.ite (L := fun _ => l') e1 (fun r _ _ => f1) (fun r hr h => absurd ((hout r hr).symm.trans h) ho), ?_,
    fun φ => ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, b3⟩ := f2 s hs
    refine ⟨by simp [Run.seq, Run.tick, a1, b1], ?_, b3⟩
    simp only [Run.seq, Run.tick]
    omega
  · rw [sum_flatMap_map]
    have h1 : ∀ r ∈ l, ((l'.map fun s => (r.seq s).tick s.out).map fun u => u.th * φ u.out).sum = r.th * wsum Q φ := by
      intro r _
      rw [List.map_map, ← f3 φ, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, mul_assoc]
    rw [List.map_congr_left h1]
    have := e3 fun _ => wsum Q φ
    rw [this]
    simp [wsum]
theorem ite_false (hF : Gives θ F x .nil c) (hH : Does θ H x Q d) : Does θ (.ite F G H) x Q (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hH
  have hout : ∀ r ∈ l, r.out = .nil := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.ite (L := fun _ => l') e1 (fun r hr h => absurd (hout r hr) h) (fun r _ _ => f1), ?_, fun φ => ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, b3⟩ := f2 s hs
    refine ⟨by simp [Run.seq, Run.tick, a1, b1], ?_, b3⟩
    simp only [Run.seq, Run.tick]
    omega
  · rw [sum_flatMap_map]
    have h1 : ∀ r ∈ l, ((l'.map fun s => (r.seq s).tick s.out).map fun u => u.th * φ u.out).sum = r.th * wsum Q φ := by
      intro r _
      rw [List.map_map, ← f3 φ, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, mul_assoc]
    rw [List.map_congr_left h1]
    have := e3 fun _ => wsum Q φ
    rw [this]
    simp [wsum]
theorem either {R : List (A × Tree)} (hG : Does θ G x Q c) (hH : Does θ H x R d) :
    Does θ (.ite .guess G H) x (Q ++ R) (max c d + 2) := by
  obtain ⟨l, e1, e2, e3⟩ := hG
  obtain ⟨l', f1, f2, f3⟩ := hH
  refine ⟨_, Ev.ite (L := fun r => if r.out = .nil then l' else l) (Ev.guess x) (fun r _ h => by rw [if_neg h]; exact e1)
    (fun r _ h => by rw [if_pos h]; exact f1), ?_, fun φ => ?_⟩
  · intro u hu
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, Run.det, Tree.one,
      if_true, reduceCtorEq, if_false] at hu
    rcases hu with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨a1, a2, q, hq, a3⟩ := f2 s hs
      refine ⟨by simp [Run.seq, Run.tick, a1], ?_, q, List.mem_append_right _ hq, a3⟩
      simp only [Run.seq, Run.tick]
      omega
    · obtain ⟨a1, a2, q, hq, a3⟩ := e2 s hs
      refine ⟨by simp [Run.seq, Run.tick, a1], ?_, q, List.mem_append_left _ hq, a3⟩
      simp only [Run.seq, Run.tick]
      omega
  · rw [wsum_append, ← e3 φ, ← f3 φ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_map,
      Run.det, Tree.one, if_true, reduceCtorEq, if_false]
    rw [add_comm]
    congr 1
    · congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, one_mul]
    · congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, one_mul]
theorem fail (x : Tree) : Does θ .fail x [] 0 := ⟨[], .fail x, by simp, by simp⟩
theorem theta {o : Tree} (h : Gives θ F x o c) : Does θ (.theta F) x [(θ o.path, .nil)] (c + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := h
  have hout : ∀ r ∈ l, r.out = o := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.theta e1, ?_, fun φ => ?_⟩
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    exact ⟨a1, by simpa using a2, _, List.mem_singleton_self _, rfl⟩
  · rw [List.map_map]
    have h1 : ∀ r ∈ l, ((fun r : Run A => r.th * φ r.out) ∘ fun r : Run A =>
        (⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩ : Run A)) r = r.th * (θ o.path * φ .nil) := by
      intro r hr
      simp only [Function.comp_apply, hout r hr, mul_assoc]
    rw [List.map_congr_left h1]
    have := e3 fun _ => θ o.path * φ .nil
    rw [this]
    simp [wsum]
theorem hd {o : Tree} (h : Gives θ F x o c) : Gives θ (.hd F) x o.hd (c + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := h
  have hout : ∀ r ∈ l, r.out = o := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.hd e1, ?_, fun φ => ?_⟩
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    refine ⟨a1, by simpa [Run.tick] using a2, _, List.mem_singleton_self _, ?_⟩
    simp [Run.tick, hout r hr]
  · rw [List.map_map]
    have h1 : ∀ r ∈ l, ((fun r : Run A => r.th * φ r.out) ∘ fun r : Run A => r.tick r.out.hd) r = r.th * φ o.hd := by
      intro r hr
      simp only [Function.comp_apply, Run.tick, hout r hr]
    rw [List.map_congr_left h1]
    have := e3 fun _ => φ o.hd
    rw [this]
    simp [wsum]
theorem tl {o : Tree} (h : Gives θ F x o c) : Gives θ (.tl F) x o.tl (c + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := h
  have hout : ∀ r ∈ l, r.out = o := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.tl e1, ?_, fun φ => ?_⟩
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    refine ⟨a1, by simpa [Run.tick] using a2, _, List.mem_singleton_self _, ?_⟩
    simp [Run.tick, hout r hr]
  · rw [List.map_map]
    have h1 : ∀ r ∈ l, ((fun r : Run A => r.th * φ r.out) ∘ fun r : Run A => r.tick r.out.tl) r = r.th * φ o.tl := by
      intro r hr
      simp only [Function.comp_apply, Run.tick, hout r hr]
    rw [List.map_congr_left h1]
    have := e3 fun _ => φ o.tl
    rw [this]
    simp [wsum]
end Does
namespace Gives
variable {F G H : Fm} {x o o' : Tree} {c d : ℕ}
theorem mono (h : Gives θ F x o c) (hc : c ≤ d) : Gives θ F x o d := Does.mono h hc
theorem id (x : Tree) : Gives θ .id x x 1 := Does.of_dt (Dt.id x)
theorem quote (a x : Tree) : Gives θ (.quote a) x a 1 := Does.of_dt (Dt.quote a x)
theorem hd (h : Gives θ F x o c) : Gives θ (.hd F) x o.hd (c + 1) := Does.hd h
theorem tl (h : Gives θ F x o c) : Gives θ (.tl F) x o.tl (c + 1) := Does.tl h
theorem cons (h : Gives θ F x o c) (h' : Gives θ G x o' d) : Gives θ (.cons F G) x (.cons o o') (c + d + 1) := by
  have := Does.cons h h'
  simpa [Gives] using this
theorem app {p : Tree} (h : Gives θ F x o c) (h' : Gives θ (Fm.ofTree p) o o' d) :
    Gives θ (NS1.app p F) x o' (c + d + 2) := by
  have := Does.app (p := p) (R := fun _ => [(1, o')]) h (d := d) (by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact h')
  simpa [Gives, bindW] using this
theorem lett (h : Gives θ F x o c) (h' : Gives θ G o o' d) : Gives θ (NS1.lett F G) x o' (c + d + 2) :=
  app (p := G.code) h (by rw [Fm.ofTree_code]; exact h')
theorem letk (h : Gives θ F x o c) (h' : Gives θ G (.cons x o) o' d) :
    Gives θ (NS1.lett (.cons .id F) G) x o' (c + d + 4) :=
  (((id x).cons h).lett h').mono (by omega)
theorem run {p y : Tree} {e : ℕ} (hF : Gives θ F x p c) (hG : Gives θ G x y d) (h : Gives θ (Fm.ofTree p) y o e) :
    Gives θ (.run F G) x o (c + d + e + 1) := Does.run hF hG h
theorem ite_true (hF : Gives θ F x o c) (ho : o ≠ .nil) (hG : Gives θ G x o' d) :
    Gives θ (.ite F G H) x o' (c + d + 1) := Does.ite_true hF ho hG
theorem ite_false (hF : Gives θ F x .nil c) (hH : Gives θ H x o' d) : Gives θ (.ite F G H) x o' (c + d + 1) :=
  Does.ite_false hF hH
theorem after {Q : List (A × Tree)} (h : Does θ F x Q c) {f : Tree → Tree} (h' : ∀ q ∈ Q, Gives θ G q.2 (f q.2) d) :
    Does θ (NS1.lett F G) x (Q.map fun q => (q.1, f q.2)) (c + d + 2) := by
  have := h.lett (R := fun o => [(1, f o)]) h'
  simpa [bindW, flatMap_single] using this
end Gives
theorem Does.of_gives {F G : Fm} {x o : Tree} {Q : List (A × Tree)} {c d : ℕ} (h : Gives θ F x o c)
    (h' : Does θ G o Q d) : Does θ (NS1.lett F G) x Q (c + d + 2) := by
  have := Does.lett (R := fun _ => Q) h (G := G) (d := d) (by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact h')
  simpa [bindW] using this
end NS1
end

-- NS1.Lists
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
def listT : List Tree → Tree
  | [] => .nil
  | x :: xs => .cons x (listT xs)
@[simp] theorem toList_listT (xs : List Tree) : (listT xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listT, toList, ih]
theorem listT_toList (x : Tree) : listT x.toList = x := by
  induction x with
  | nil => rfl
  | cons a b _ ih => simp [listT, toList, ih]
theorem listT_ofBits (w : List Bool) : listT (w.map bit) = ofBits w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [listT, ofBits, ih]
theorem Does.runW {F G : Fm} {x p : Tree} {Q : List (A × Tree)} {R : Tree → List (A × Tree)} {c d e : ℕ}
    (hF : Gives θ F x p c) (hG : Does θ G x Q d) (h : ∀ q ∈ Q, Does θ (Fm.ofTree p) q.2 (R q.2) e) :
    Does θ (.run F G) x (bindW Q R) (c + d + e + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  have ho : ∀ r ∈ l, r.out = p := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  have hG' : ∀ s ∈ l', Does θ (Fm.ofTree p) s.out (R s.out) e := by
    intro s hs
    obtain ⟨-, -, q, hq, h'⟩ := f2 s hs
    rw [← h']
    exact h q hq
  refine ⟨_, Ev.run' e1 f1 fun r hr s hs => by rw [ho r hr]; exact (hG' s hs).hl, ?_, fun φ => ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, t, ht, rfl⟩ := hu
    rw [ho r hr] at ht
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, q, hq, b3⟩ := f2 s hs
    obtain ⟨c1, c2, q', hq', c3⟩ := (hG' s hs).evl.1 t ht
    rw [← b3] at hq'
    refine ⟨by simp [Run.seq, Run.tick, a1, b1, c1], ?_, (q.1 * q'.1, q'.2), mem_bindW_of hq hq', c3⟩
    simp only [Run.seq, Run.tick]
    omega
  · rw [sum_flatMap_map, wsum_bindW]
    have h1 : ∀ r ∈ l, ((l'.flatMap fun s => (NS1.evl θ (Fm.ofTree r.out) s.out).map fun t =>
        ((r.seq s).seq t).tick t.out).map fun u => u.th * φ u.out).sum = r.th * wsum Q fun o => wsum (R o) φ := by
      intro r hr
      rw [sum_flatMap_map, ← f3 fun o => wsum (R o) φ, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun s hs => ?_
      rw [ho r hr, List.map_map, ← (hG' s hs).evl.2 φ, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick]
      ring
    rw [List.map_congr_left h1]
    have := e3 fun _ => wsum Q fun o => wsum (R o) φ
    rw [this]
    simp [wsum]
section Fold
def foldB (step : Fm) : Fm := .ite (.tl (.tl .id))
  (.run (.hd .id) (.cons (.hd .id) (.cons (lett (.cons (.hd (.tl (.tl .id))) (.hd (.tl .id))) step)
    (.tl (.tl (.tl .id)))))) (.hd (.tl .id))
def foldF (step s l : Fm) : Fm := app (foldB step).code (.cons (.quote (foldB step).code) (.cons s l))
def foldW (f : Tree → Tree → List (A × Tree)) : List Tree → Tree → List (A × Tree)
  | [], σ => [(1, σ)]
  | x :: xs, σ => bindW (f x σ) (foldW f xs)
theorem foldB_does {step : Fm} {f : Tree → Tree → List (A × Tree)} {Inv : List Tree → Tree → Prop} {d : Tree → ℕ}
    {xs : List Tree} (h : ∀ x ys σ, x ∈ xs → Inv (x :: ys) σ → Does θ step (.cons x σ) (f x σ) (d x) ∧
      ∀ q ∈ f x σ, Inv ys q.2) {σ : Tree} (hσ : Inv xs σ) :
    Does θ (foldB step) (.cons (foldB step).code (.cons σ (listT xs))) (foldW f xs σ)
      ((xs.map fun x => d x + 30).sum + 10) := by
  induction xs generalizing σ with
  | nil => exact (Does.ite_false (Gives.id _).tl.tl (Gives.id _).tl.hd).mono (by simp)
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := h x xs σ List.mem_cons_self hσ
    have e1 : Does θ (lett (.cons (.hd (.tl (.tl .id))) (.hd (.tl .id))) step)
        (.cons (foldB step).code (.cons σ (listT (x :: xs)))) (f x σ) (8 + d x + 2) :=
      Does.of_gives (Gives.cons (Gives.id _).tl.tl.hd (Gives.id _).tl.hd) h1
    have e2 := Does.cons (Gives.id (θ := θ) (.cons (foldB step).code (.cons σ (listT (x :: xs))))).hd
      (Does.cons e1 (Gives.id (.cons (foldB step).code (.cons σ (listT (x :: xs))))).tl.tl.tl)
    have e3 := Does.runW (R := fun o => foldW f xs o.tl.hd) (e := (xs.map fun x => d x + 30).sum + 10)
      (Gives.id (θ := θ) (.cons (foldB step).code (.cons σ (listT (x :: xs))))).hd e2 (by
      intro q hq
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map, List.mem_flatMap,
        List.map_cons, List.map_nil, List.mem_singleton] at hq
      obtain ⟨q1, ⟨q2, hq2, rfl⟩, rfl⟩ := hq
      show Does θ (Fm.ofTree (foldB step).code) (.cons (foldB step).code (.cons q2.2 (listT xs))) _ _
      rw [Fm.ofTree_code]
      exact ih (fun y ys σ hy => h y ys σ (List.mem_cons_of_mem _ hy)) (h2 q2 hq2))
    refine ((Does.ite_true (Gives.id _).tl.tl (by simp [listT]) e3).congr ?_ fun φ => ?_).mono ?_
    · intro p hp
      obtain ⟨q, hq, r, hr, h3, h4⟩ := mem_bindW hp
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map, List.mem_flatMap,
        List.map_cons, List.map_nil, List.mem_singleton] at hq
      obtain ⟨q1, ⟨q2, hq2, rfl⟩, rfl⟩ := hq
      exact ⟨_, mem_bindW_of hq2 hr, h3.symm⟩
    · rw [foldW, wsum_bindW, wsum_bindW]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
      simp only [wsum, List.map_map, one_mul, mul_one, flatMap_single, Function.comp_def, hd_cons, tl_cons]
    · simp only [List.map_cons, List.sum_cons]
      omega
theorem foldF_does {step s l : Fm} {x σ : Tree} {cs cl : ℕ} {f : Tree → Tree → List (A × Tree)}
    {Inv : List Tree → Tree → Prop} {d : Tree → ℕ} {xs : List Tree} (hs : Gives θ s x σ cs)
    (hl : Gives θ l x (listT xs) cl) (h : ∀ x ys σ, x ∈ xs → Inv (x :: ys) σ →
      Does θ step (.cons x σ) (f x σ) (d x) ∧ ∀ q ∈ f x σ, Inv ys q.2) (hσ : Inv xs σ) :
    Does θ (foldF step s l) x (foldW f xs σ) (cs + cl + (xs.map fun x => d x + 30).sum + 20) := by
  have h1 := Gives.cons (Gives.quote (θ := θ) (foldB step).code x) (Gives.cons hs hl)
  have h2 := Does.app (p := (foldB step).code) (R := fun _ => foldW f xs σ) h1 (by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    rw [Fm.ofTree_code]
    exact foldB_does h hσ)
  refine (h2.congr ?_ fun φ => ?_).mono (by omega)
  · intro p hp
    obtain ⟨q, hq, r, hr, h3, h4⟩ := mem_bindW hp
    exact ⟨r, hr, h3.symm⟩
  · rw [wsum_bindW]
    simp [wsum]
theorem foldW_det (g : Tree → Tree → Tree) (xs : List Tree) (σ : Tree) :
    foldW (A := A) (fun x σ => [(1, g x σ)]) xs σ = [(1, xs.foldl (fun σ x => g x σ) σ)] := by
  induction xs generalizing σ with
  | nil => rfl
  | cons x xs ih => simp [foldW, bindW, ih]
theorem foldF_gives {step s l : Fm} {x σ : Tree} {cs cl : ℕ} {g : Tree → Tree → Tree}
    {Inv : List Tree → Tree → Prop} {d : Tree → ℕ} {xs : List Tree} (hs : Gives θ s x σ cs)
    (hl : Gives θ l x (listT xs) cl) (h : ∀ x ys σ, x ∈ xs → Inv (x :: ys) σ →
      Gives θ step (.cons x σ) (g x σ) (d x) ∧ Inv ys (g x σ)) (hσ : Inv xs σ) :
    Gives θ (foldF step s l) x (xs.foldl (fun σ x => g x σ) σ) (cs + cl + (xs.map fun x => d x + 30).sum + 20) := by
  have := foldF_does (f := fun x σ => [(1, g x σ)]) hs hl (fun x ys σ hx hσ => by
    obtain ⟨h1, h2⟩ := h x ys σ hx hσ
    refine ⟨h1, fun q hq => ?_⟩
    rw [List.mem_singleton] at hq
    subst hq
    exact h2) hσ
  rwa [foldW_det] at this
theorem foldl_rev (xs : List Tree) (ys : List Tree) :
    xs.foldl (fun σ x => Tree.cons x σ) (listT ys) = listT (xs.reverse ++ ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, show Tree.cons x (listT ys) = listT (x :: ys) from rfl, ih]
    simp
theorem rev_gives {s l : Fm} {x : Tree} {cs cl : ℕ} {xs ys : List Tree} (hs : Gives θ s x (listT ys) cs)
    (hl : Gives θ l x (listT xs) cl) :
    Gives θ (foldF .id s l) x (listT (xs.reverse ++ ys)) (cs + cl + xs.length * 31 + 20) := by
  have := foldF_gives (step := .id) (g := fun x σ => .cons x σ) (Inv := fun _ _ => True) (d := fun _ => 1) hs hl
    (fun x _ σ _ _ => ⟨Gives.id _, trivial⟩) trivial
  rw [foldl_rev] at this
  simpa using this
def appF (a b : Fm) : Fm := foldF .id b (foldF .id (.quote .nil) a)
theorem appF_gives {a b : Fm} {x : Tree} {ca cb : ℕ} {xs ys : List Tree} (ha : Gives θ a x (listT xs) ca)
    (hb : Gives θ b x (listT ys) cb) :
    Gives θ (appF a b) x (listT (xs ++ ys)) (ca + cb + xs.length * 62 + 41) := by
  have h1 := rev_gives (Gives.quote (θ := θ) (listT []) x) ha
  rw [List.append_nil] at h1
  have h2 := rev_gives hb h1
  rw [List.reverse_reverse, List.length_reverse] at h2
  exact h2.mono (by omega)
end Fold
section Map
def mapB (step : Fm) : Fm := .ite (.tl (.tl .id))
  (.cons (lett (.cons (.hd (.tl .id)) (.hd (.tl (.tl .id)))) step)
    (.run (.hd .id) (.cons (.hd .id) (.cons (.hd (.tl .id)) (.tl (.tl (.tl .id))))))) (.quote .nil)
def mapF (step e l : Fm) : Fm := app (mapB step).code (.cons (.quote (mapB step).code) (.cons e l))
theorem mapB_gives {step : Fm} {e : Tree} {g : Tree → Tree} {d : Tree → ℕ} {xs : List Tree}
    (h : ∀ x ∈ xs, Gives θ step (.cons e x) (g x) (d x)) :
    Gives θ (mapB step) (.cons (mapB step).code (.cons e (listT xs))) (listT (xs.map g))
      ((xs.map fun x => d x + 40).sum + 10) := by
  induction xs with
  | nil => exact ((Gives.id _).tl.tl.ite_false (Gives.quote _ _)).mono (by simp)
  | cons x xs ih =>
    have e1 : Gives θ (lett (.cons (.hd (.tl .id)) (.hd (.tl (.tl .id)))) step)
        (.cons (mapB step).code (.cons e (listT (x :: xs)))) (g x) (8 + d x + 2) :=
      Gives.lett (Gives.cons (Gives.id _).tl.hd (Gives.id _).tl.tl.hd) (h x List.mem_cons_self)
    have ih' : Gives θ (Fm.ofTree (mapB step).code) (.cons (mapB step).code (.cons e (listT xs))) (listT (xs.map g))
        ((xs.map fun x => d x + 40).sum + 10) := by
      rw [Fm.ofTree_code]
      exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have e2 := Gives.run (Gives.id (θ := θ) (.cons (mapB step).code (.cons e (listT (x :: xs))))).hd
      (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd (Gives.id _).tl.tl.tl)) ih'
    refine (Gives.ite_true (Gives.id _).tl.tl (by simp [listT]) (Gives.cons e1 e2)).mono ?_
    simp only [List.map_cons, List.sum_cons]
    omega
theorem mapF_gives {step ef l : Fm} {x e : Tree} {ce cl : ℕ} {g : Tree → Tree} {d : Tree → ℕ} {xs : List Tree}
    (he : Gives θ ef x e ce) (hl : Gives θ l x (listT xs) cl) (h : ∀ x ∈ xs, Gives θ step (.cons e x) (g x) (d x)) :
    Gives θ (mapF step ef l) x (listT (xs.map g)) (ce + cl + (xs.map fun x => d x + 40).sum + 20) := by
  refine (Gives.app (p := (mapB step).code) (Gives.cons (Gives.quote _ _) (Gives.cons he hl)) (by
    rw [Fm.ofTree_code]
    exact mapB_gives h)).mono (by omega)
end Map
section Eq
def eqB : Fm := .ite (.hd (.tl .id))
  (.ite (.tl (.tl .id))
    (.ite (.run (.hd .id) (.cons (.hd .id) (.cons (.hd (.hd (.tl .id))) (.hd (.tl (.tl .id))))))
      (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.tl (.tl (.tl .id))))))
      (.quote .nil))
    (.quote .nil))
  (.ite (.tl (.tl .id)) (.quote .nil) (.quote one))
def eqF (a b : Fm) : Fm := app eqB.code (.cons (.quote eqB.code) (.cons a b))
theorem eqB_gives (a b : Tree) : Gives θ eqB (.cons eqB.code (.cons a b)) (bit (decide (a = b))) (60 * a.size) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      refine ((Gives.id _).tl.hd.ite_false ((Gives.id _).tl.tl.ite_false (Gives.quote one _))).mono ?_
      simp [size]
    | cons b1 b2 =>
      refine ((Gives.id _).tl.hd.ite_false ((Gives.id _).tl.tl.ite_true (by simp) (Gives.quote .nil _))).mono ?_
      simp [size]
  | cons a1 a2 ih1 ih2 =>
    cases b with
    | nil =>
      refine ((Gives.id _).tl.hd.ite_true (by simp) ((Gives.id _).tl.tl.ite_false (Gives.quote .nil _))).mono ?_
      simp only [size]
      omega
    | cons b1 b2 =>
      have h1 : Gives θ (Fm.ofTree eqB.code) (.cons eqB.code (.cons a1 b1)) (bit (decide (a1 = b1))) (60 * a1.size) := by
        rw [Fm.ofTree_code]; exact ih1 b1
      have h2 : Gives θ (Fm.ofTree eqB.code) (.cons eqB.code (.cons a2 b2)) (bit (decide (a2 = b2))) (60 * a2.size) := by
        rw [Fm.ofTree_code]; exact ih2 b2
      have r1 := Gives.run (Gives.id (θ := θ) (.cons eqB.code (.cons (.cons a1 a2) (.cons b1 b2)))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.hd (Gives.id _).tl.tl.hd)) h1
      have r2 := Gives.run (Gives.id (θ := θ) (.cons eqB.code (.cons (.cons a1 a2) (.cons b1 b2)))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.id _).tl.tl.tl)) h2
      by_cases hab : a1 = b1
      · have hb : bit (decide (a1 = b1)) ≠ .nil := by simp [hab, bit, one]
        have e : decide (Tree.cons a1 a2 = Tree.cons b1 b2) = decide (a2 = b2) := by simp [hab]
        rw [e]
        refine ((Gives.id _).tl.hd.ite_true (by simp) ((Gives.id _).tl.tl.ite_true (by simp)
          (Gives.ite_true r1 hb r2))).mono ?_
        simp only [size]
        omega
      · have hb : bit (decide (a1 = b1)) = .nil := by simp [hab, bit]
        rw [hb] at r1
        have e : bit (decide (Tree.cons a1 a2 = Tree.cons b1 b2)) = .nil := by simp [hab, bit]
        rw [e]
        refine ((Gives.id _).tl.hd.ite_true (by simp) ((Gives.id _).tl.tl.ite_true (by simp)
          (Gives.ite_false r1 (Gives.quote .nil _)))).mono ?_
        simp only [size]
        omega
theorem eqF_gives {a b : Fm} {x u v : Tree} {ca cb : ℕ} (ha : Gives θ a x u ca) (hb : Gives θ b x v cb) :
    Gives θ (eqF a b) x (bit (decide (u = v))) (ca + cb + 60 * u.size + 10) := by
  refine (Gives.app (p := eqB.code) (Gives.cons (Gives.quote _ _) (Gives.cons ha hb)) (by
    rw [Fm.ofTree_code]
    exact eqB_gives u v)).mono (by omega)
end Eq
section Choice
def pickB : Fm := .ite (.tl .id)
  (.ite .guess (.hd (.tl .id)) (.run (.hd .id) (.cons (.hd .id) (.tl (.tl .id))))) .fail
def pickF (l : Fm) : Fm := app pickB.code (.cons (.quote pickB.code) l)
theorem pickB_does (xs : List Tree) :
    Does θ pickB (.cons pickB.code (listT xs)) (xs.map fun x => (1, x)) (20 * xs.length + 10) := by
  induction xs with
  | nil => exact (Does.ite_false (Gives.id _).tl (Does.fail _)).mono (by simp)
  | cons x xs ih =>
    have ih' : Does θ (Fm.ofTree pickB.code) (.cons pickB.code (listT xs)) (xs.map fun x => (1, x)) (20 * xs.length + 10) := by
      rw [Fm.ofTree_code]; exact ih
    have r := Does.run (Gives.id (θ := θ) (.cons pickB.code (listT (x :: xs)))).hd
      (Gives.cons (Gives.id _).hd (Gives.id _).tl.tl) ih'
    refine (Does.ite_true (Gives.id _).tl (by simp [listT]) (Does.either (Gives.id _).tl.hd r)).mono ?_
    simp only [List.length_cons]
    omega
theorem pickF_does {l : Fm} {x : Tree} {cl : ℕ} {xs : List Tree} (hl : Gives θ l x (listT xs) cl) :
    Does θ (pickF l) x (xs.map fun x => (1, x)) (cl + 20 * xs.length + 20) := by
  have h1 := Gives.cons (Gives.quote (θ := θ) pickB.code x) hl
  have h2 := Does.app (p := pickB.code) (R := fun _ => xs.map fun x => ((1 : A), x)) h1 (by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    rw [Fm.ofTree_code]
    exact pickB_does xs)
  refine (h2.congr ?_ fun φ => ?_).mono (by omega)
  · intro p hp
    obtain ⟨q, hq, r, hr, h3, h4⟩ := mem_bindW hp
    exact ⟨r, hr, h3.symm⟩
  · rw [wsum_bindW]
    simp [wsum]
end Choice
section Tries
def tget : List Bool → Tree → Tree
  | [], t => t.hd
  | true :: p, t => tget p t.tl.tl
  | false :: p, t => tget p t.tl.hd
def tset : List Bool → Tree → Tree → Tree
  | [], v, t => .cons v t.tl
  | true :: p, v, t => .cons t.hd (.cons t.tl.hd (tset p v t.tl.tl))
  | false :: p, v, t => .cons t.hd (.cons (tset p v t.tl.hd) t.tl.tl)
theorem tget_nil (p : List Bool) : tget p .nil = .nil := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> exact ih
theorem tget_tset (p p' : List Bool) (v t : Tree) : tget p (tset p' v t) = if p = p' then v else tget p t := by
  induction p' generalizing p t with
  | nil =>
    cases p with
    | nil => rfl
    | cons b p => cases b <;> simp [tset, tget]
  | cons b' p' ih =>
    cases p with
    | nil => cases b' <;> simp [tset, tget]
    | cons b p =>
      cases b <;> cases b' <;> simp [tset, tget, ih]
def getB : Fm := .ite (.hd (.tl .id))
  (.ite (.hd (.hd (.tl .id)))
    (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.tl (.tl (.tl (.tl .id)))))))
    (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.hd (.tl (.tl (.tl .id))))))))
  (.hd (.tl (.tl .id)))
def getF (p t : Fm) : Fm := app getB.code (.cons (.quote getB.code) (.cons p t))
theorem getB_gives (p : Tree) (t : Tree) :
    Gives θ getB (.cons getB.code (.cons p t)) (tget p.path t) (30 * p.len + 10) := by
  induction p generalizing t with
  | nil => exact ((Gives.id _).tl.hd.ite_false (Gives.id _).tl.tl.hd).mono (by simp [len])
  | cons a p _ ih =>
    by_cases ha : a = .nil
    · subst ha
      have h1 : Gives θ (Fm.ofTree getB.code) (.cons getB.code (.cons p t.tl.hd)) (tget p.path t.tl.hd)
          (30 * p.len + 10) := by rw [Fm.ofTree_code]; exact ih _
      have r := Gives.run (Gives.id (θ := θ) (.cons getB.code (.cons (.cons .nil p) t))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.id _).tl.tl.tl.hd)) h1
      refine (Gives.ite_true (Gives.id _).tl.hd (by simp) (Gives.ite_false (Gives.id _).tl.hd.hd r)).mono ?_
      simp only [len]
      omega
    · have h1 : Gives θ (Fm.ofTree getB.code) (.cons getB.code (.cons p t.tl.tl)) (tget p.path t.tl.tl)
          (30 * p.len + 10) := by rw [Fm.ofTree_code]; exact ih _
      have r := Gives.run (Gives.id (θ := θ) (.cons getB.code (.cons (.cons a p) t))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.id _).tl.tl.tl.tl)) h1
      have e : tget (Tree.cons a p).path t = tget p.path t.tl.tl := by simp [path, ha, tget]
      rw [e]
      refine (Gives.ite_true (Gives.id _).tl.hd (by simp) (Gives.ite_true (Gives.id _).tl.hd.hd (by simpa using ha) r)).mono ?_
      simp only [len]
      omega
theorem getF_gives {pf tf : Fm} {x p t : Tree} {cp ct : ℕ} (hp : Gives θ pf x p cp) (ht : Gives θ tf x t ct) :
    Gives θ (getF pf tf) x (tget p.path t) (cp + ct + 30 * p.len + 20) := by
  refine (Gives.app (p := getB.code) (Gives.cons (Gives.quote _ _) (Gives.cons hp ht)) (by
    rw [Fm.ofTree_code]
    exact getB_gives p t)).mono (by omega)
def setB : Fm := .ite (.hd (.tl .id))
  (.ite (.hd (.hd (.tl .id)))
    (.cons (.hd (.tl (.tl (.tl .id)))) (.cons (.hd (.tl (.tl (.tl (.tl .id)))))
      (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.cons (.hd (.tl (.tl .id)))
        (.tl (.tl (.tl (.tl (.tl .id)))))))))))
    (.cons (.hd (.tl (.tl (.tl .id)))) (.cons
      (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.cons (.hd (.tl (.tl .id)))
        (.hd (.tl (.tl (.tl (.tl .id)))))))))
      (.tl (.tl (.tl (.tl (.tl .id))))))))
  (.cons (.hd (.tl (.tl .id))) (.tl (.tl (.tl (.tl .id)))))
def setF (p v t : Fm) : Fm := app setB.code (.cons (.quote setB.code) (.cons p (.cons v t)))
theorem setB_gives (p v t : Tree) :
    Gives θ setB (.cons setB.code (.cons p (.cons v t))) (tset p.path v t) (60 * p.len + 20) := by
  induction p generalizing t with
  | nil =>
    exact ((Gives.id _).tl.hd.ite_false (Gives.cons (Gives.id _).tl.tl.hd (Gives.id _).tl.tl.tl.tl)).mono (by simp [len])
  | cons a p _ ih =>
    by_cases ha : a = .nil
    · subst ha
      have h1 : Gives θ (Fm.ofTree setB.code) (.cons setB.code (.cons p (.cons v t.tl.hd))) (tset p.path v t.tl.hd)
          (60 * p.len + 20) := by rw [Fm.ofTree_code]; exact ih _
      have r := Gives.run (Gives.id (θ := θ) (.cons setB.code (.cons (.cons .nil p) (.cons v t)))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.cons (Gives.id _).tl.tl.hd
          (Gives.id _).tl.tl.tl.tl.hd))) h1
      refine (Gives.ite_true (Gives.id _).tl.hd (by simp) (Gives.ite_false (Gives.id _).tl.hd.hd
        (Gives.cons (Gives.id _).tl.tl.tl.hd (Gives.cons r (Gives.id _).tl.tl.tl.tl.tl)))).mono ?_
      simp only [len]
      omega
    · have h1 : Gives θ (Fm.ofTree setB.code) (.cons setB.code (.cons p (.cons v t.tl.tl))) (tset p.path v t.tl.tl)
          (60 * p.len + 20) := by rw [Fm.ofTree_code]; exact ih _
      have r := Gives.run (Gives.id (θ := θ) (.cons setB.code (.cons (.cons a p) (.cons v t)))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.cons (Gives.id _).tl.tl.hd
          (Gives.id _).tl.tl.tl.tl.tl))) h1
      have e : tset (Tree.cons a p).path v t = .cons t.hd (.cons t.tl.hd (tset p.path v t.tl.tl)) := by
        simp [path, ha, tset]
      rw [e]
      refine (Gives.ite_true (Gives.id _).tl.hd (by simp) (Gives.ite_true (Gives.id _).tl.hd.hd (by simpa using ha)
        (Gives.cons (Gives.id _).tl.tl.tl.hd (Gives.cons (Gives.id _).tl.tl.tl.tl.hd r)))).mono ?_
      simp only [len]
      omega
theorem setF_gives {pf vf tf : Fm} {x p v t : Tree} {cp cv ct : ℕ} (hp : Gives θ pf x p cp) (hv : Gives θ vf x v cv)
    (ht : Gives θ tf x t ct) : Gives θ (setF pf vf tf) x (tset p.path v t) (cp + cv + ct + 60 * p.len + 30) := by
  refine (Gives.app (p := setB.code) (Gives.cons (Gives.quote _ _) (Gives.cons hp (Gives.cons hv ht))) (by
    rw [Fm.ofTree_code]
    exact setB_gives p v t)).mono (by omega)
end Tries
section Weights
inductive WE where
  | zero
  | one
  | nm (p : List Bool)
  | add (a b : WE)
  | mul (a b : WE)
def WE.val (θ : List Bool → A) : WE → A
  | zero => 0
  | one => 1
  | nm p => θ p
  | add a b => a.val θ + b.val θ
  | mul a b => a.val θ * b.val θ
def WE.fm : WE → Fm
  | zero => .fail
  | one => .quote .nil
  | nm p => .theta (.quote (ofBits p))
  | add a b => .ite .guess a.fm b.fm
  | mul a b => lett a.fm (lett b.fm (.quote .nil))
def WE.cost : WE → ℕ
  | zero => 1
  | one => 1
  | nm _ => 2
  | add a b => max a.cost b.cost + 2
  | mul a b => a.cost + b.cost + 10
theorem WE.does (e : WE) (x : Tree) : Does θ e.fm x [(e.val θ, .nil)] e.cost := by
  induction e generalizing x with
  | zero =>
    refine ((Does.fail x).congr (by simp) fun φ => ?_).mono (Nat.zero_le _)
    simp [WE.val]
  | one => exact Gives.quote .nil x
  | nm p =>
    have := Does.theta (Gives.quote (θ := θ) (ofBits p) x)
    rwa [path_ofBits] at this
  | add a b iha ihb =>
    refine (Does.either (iha x) (ihb x)).congr ?_ fun φ => ?_
    · intro q hq
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl
    · simp [WE.val, add_mul]
  | mul a b iha ihb =>
    have h1 := Does.lett (R := fun _ => [(b.val θ, .nil)]) (G := lett b.fm (.quote .nil)) (iha x)
      (d := b.cost + 1 + 2) (by
        intro q hq
        have := Does.lett (R := fun _ => [((1 : A), Tree.nil)]) (G := .quote .nil) (ihb q.2) (d := 1)
          fun p _ => Gives.quote .nil p.2
        simpa [bindW] using this)
    refine (h1.congr ?_ fun φ => ?_).mono ?_
    · intro q hq
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [bindW, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
        List.mem_singleton] at hq
      subst hq
      rfl
    · simp [bindW, WE.val]
    · simp only [WE.cost]
      omega
theorem WE.exists_of_adjoin {p₀ : List Bool} (h : θ p₀ = -1) {a : A} (ha : a ∈ Subring.closure (Set.range θ)) :
    ∃ e : WE, e.val θ = a := by
  induction ha using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨.nm p, rfl⟩
  | zero => exact ⟨.zero, rfl⟩
  | one => exact ⟨.one, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨f, rfl⟩ := hy
    exact ⟨.add e f, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨f, rfl⟩ := hy
    exact ⟨.mul e f, rfl⟩
  | neg x _ hx =>
    obtain ⟨e, rfl⟩ := hx
    exact ⟨.mul (.nm p₀) e, by simp [WE.val, h]⟩
end Weights
end NS1
end

-- Nc.G.Exact
section
namespace Nc.G
open Finset Nc.Cut
variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {A A' K E U0 U1 ub c : ℕ}
section Exact
variable (mu : Letter S Unit Γ → Matrix Q Q F) (T : ℕ) (cb : Option Γ → Fin c → Bool) {M : Sys F (K + K + A') E}
noncomputable def initAll (A' : ℕ) {N : Type} [Fintype N] [DecidableEq N] {U0 U1 ub : ℕ} (q : Fin (K + 1) → Q)
    (x : Fin K → List Γ) (ρ : Option S → Fin (K + K) → RowData (K + K))
    (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (p : Fin (K + K + A')) : (Uid (K + K) U0 N U1 → UW ub) → F :=
  Fin.addCases (motive := fun _ => (Uid (K + K) U0 N U1 → UW ub) → F)
    (fun p => tabInit mu T cb q x (fun s => ρ s p) (fun a b => (n a b).1) p) (fun _ _ => 1) p
variable {mu T cb}
theorem tabFinal_eq {P : Plan M U0 U1} {q : Fin (K + 1) → Q} {x : Fin K → List Γ}
    {ρ : Option S → Fin (K + K) → RowData (K + K)} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
    {o : M.N → Fin U1} (p : Fin (K + K + A')) :
    (tabFinal mu T cb P q x ρ n o p : (Uid (K + K) U0 M.N U1 → UW ub) → F) =
      partyTab P n o (initAll mu T cb A' q x ρ n p) p := by
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  · rw [tabFinal, initAll, Fin.addCases_left, Fin.addCases_left]
  · rw [tabFinal, initAll, Fin.addCases_right, Fin.addCases_right]
end Exact
end Nc.G
end
-- Nc.Grp.Steps
section
namespace Nc.Grp
open Finset
variable {F : Type*} [CommRing F] {Ce W : Type*} [Fintype Ce] [DecidableEq Ce] [Fintype W] [DecidableEq W]
def ovr (wr : Finset Ce) (v σ : Ce → W) : Ce → W := fun c => if c ∈ wr then v c else σ c
structure WStep (F Ce W : Type*) where
  ι : Type
  Om : Finset ι
  wr : Finset Ce
  w : ι → (Ce → W) → F
  v : ι → (Ce → W) → Ce → W
  rd : Finset Ce
namespace WStep
def phi (s : WStep F Ce W) (y : Ce → W) : F :=
  ∑ ω ∈ s.Om, if ∀ c ∈ s.wr, y c = s.v ω y c then s.w ω y else 0
def wrs : List (WStep F Ce W) → Finset Ce
  | [] => ∅
  | s :: l => s.wr ∪ wrs l
def exec : List (WStep F Ce W) → ((Ce → W) → F) → (Ce → W) → F
  | [], G, σ => G σ
  | s :: l, G, σ => ∑ ω ∈ s.Om, s.w ω σ * exec l G (ovr s.wr (s.v ω σ) σ)
def Seq : List (WStep F Ce W) → Prop
  | [] => True
  | s :: l => Disjoint s.wr (wrs l) ∧ (∀ ω ∈ s.Om, ∀ y y' : Ce → W, (∀ c, c ∉ s.wr ∪ wrs l → y c = y' c) →
      s.w ω y = s.w ω y' ∧ ∀ c ∈ s.wr, s.v ω y c = s.v ω y' c) ∧ Seq l
theorem sum_eq_exec (l : List (WStep F Ce W)) (hl : Seq l) (G : (Ce → W) → F) (σ : Ce → W) :
    (∑ y ∈ univ.filter (fun y : Ce → W => ∀ c, c ∉ wrs l → y c = σ c), (l.map fun s => s.phi y).prod * G y) =
      exec l G σ := by
  induction l generalizing σ with
  | nil =>
    have : univ.filter (fun y : Ce → W => ∀ c, c ∉ wrs ([] : List (WStep F Ce W)) → y c = σ c) = {σ} := by
      ext y
      simp only [wrs, Finset.notMem_empty, not_false_eq_true, true_imp_iff, mem_filter, mem_univ, true_and,
        mem_singleton]
      exact funext_iff.symm
    rw [this, sum_singleton]
    simp [exec]
  | cons s l ih =>
    obtain ⟨hd, hr, hl⟩ := hl
    have h1 : ∀ y ∈ univ.filter (fun y : Ce → W => ∀ c, c ∉ wrs (s :: l) → y c = σ c),
        ((s :: l).map fun s => s.phi y).prod * G y = ∑ ω ∈ s.Om,
          if ∀ c ∈ s.wr, y c = s.v ω σ c then s.w ω σ * ((l.map fun s => s.phi y).prod * G y) else 0 := by
      intro y hy
      have hy' := (mem_filter.1 hy).2
      rw [List.map_cons, List.prod_cons, phi, mul_assoc, sum_mul]
      refine sum_congr rfl fun ω hω => ?_
      obtain ⟨e1, e2⟩ := hr ω hω y σ hy'
      have e3 : (∀ c ∈ s.wr, y c = s.v ω y c) ↔ ∀ c ∈ s.wr, y c = s.v ω σ c := by
        constructor
        · intro h c hc
          rw [← e2 c hc, h c hc]
        · intro h c hc
          rw [e2 c hc, h c hc]
      simp only [e3, e1, ite_mul, zero_mul]
    rw [sum_congr rfl h1, sum_comm, exec]
    refine sum_congr rfl fun ω _ => ?_
    rw [← ih hl, mul_sum, ← sum_filter, filter_filter]
    refine sum_congr ?_ fun y _ => rfl
    ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      by_cases hcs : c ∈ s.wr
      · rw [ovr, if_pos hcs, h2 c hcs]
      · rw [ovr, if_neg hcs]
        exact h1 c fun h => (mem_union.1 h).elim hcs hc
    · intro h
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · rw [wrs, mem_union, not_or] at hc
        rw [h c hc.2, ovr, if_neg hc.1]
      · rw [h c fun h' => (disjoint_left.1 hd hc h'), ovr, if_pos hc]
theorem mem_wrs {l : List (WStep F Ce W)} {c : Ce} : c ∈ wrs l ↔ ∃ s ∈ l, c ∈ s.wr := by
  induction l with
  | nil => simp [wrs]
  | cons s l ih => simp [wrs, ih]
theorem seq_of {l : List (WStep F Ce W)}
    (h1 : l.Pairwise fun s s' => Disjoint s.wr s'.wr ∧ Disjoint s.rd s'.wr)
    (h2 : ∀ s ∈ l, Disjoint s.rd s.wr ∧ ∀ ω ∈ s.Om, ∀ y y' : Ce → W, (∀ c ∈ s.rd, y c = y' c) →
      s.w ω y = s.w ω y' ∧ ∀ c ∈ s.wr, s.v ω y c = s.v ω y' c) : Seq l := by
  induction l with
  | nil => trivial
  | cons s l ih =>
    rw [List.pairwise_cons] at h1
    obtain ⟨h3, h4⟩ := h2 s List.mem_cons_self
    refine ⟨?_, fun ω hω y y' hy => h4 ω hω y y' fun c hc => hy c ?_, ih h1.2 fun s' hs' =>
      h2 s' (List.mem_cons_of_mem _ hs')⟩
    · rw [disjoint_left]
      intro c hc hc'
      obtain ⟨s', hs', hc''⟩ := mem_wrs.1 hc'
      exact disjoint_left.1 (h1.1 s' hs').1 hc hc''
    · rw [mem_union, not_or]
      refine ⟨disjoint_left.1 h3 hc, fun hc' => ?_⟩
      obtain ⟨s', hs', hc''⟩ := mem_wrs.1 hc'
      exact disjoint_left.1 (h1.1 s' hs').2 hc hc''
end WStep
end Nc.Grp
end

-- Nc.Grp.GrpSteps
section
namespace Nc.Grp
open Finset Nc.G Nc.Cut
variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {A' K E U0 U1 ub c cap : ℕ} {Gr : Type} [DecidableEq Gr]
def isInit {A U0 : ℕ} {N : Type} {U1 : ℕ} : G.Uid A U0 N U1 → Bool
  | .inl (_,_,_) => true
  | .inr (_,_) => false
def isNewOf {M : Sys F (K + K + A') E} (x : Fin E) : G.Uid (K + K) U0 M.N U1 → Bool
  | .inl (_,_,_) => false
  | .inr (ν,_) => decide (ν.1 = x)
section
variable (mu : Letter S Unit Γ → Matrix Q Q F) (T : ℕ) (cb : Option Γ → Fin c → Bool)
  {M : Sys F (K + K + A') E} (P : G.Plan M U0 U1) (q : Fin (K + 1) → Q) (x : Fin K → List Γ)
  (ρ : Option S → Fin (K + K) → RowData (K + K)) (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1))
  (o : M.N → Fin U1) (grp : Fin (K + K + A') → Gr) (g : Gr)
abbrev Cell (M : Sys F (K + K + A') E) (U0 U1 : ℕ) := Fin (K + K + A') × G.Uid (K + K) U0 M.N U1
def dom : Finset (Cell M U0 U1) := univ.filter fun c =>
  grp c.1 = g ∧ c.2 ∈ G.Plan.seenAt n o E ∧ Holds (G.hold0 M.np) (G.hold1 M.np) c.1 c.2
noncomputable def initV (ub : ℕ) (N : Type) (U0 U1 : ℕ) (R C : Option S → Fin (K + K) → List Γ) (p : Fin (K + K)) :
    G.Uid (K + K) U0 N U1 → UW ub
  | .inl (a,b,k) => if a = p then unitsOf ub (strOf cb fun s => R s b) k else unitsOf ub (strOf cb fun s => C s a) k
  | .inr (_,_) => none
def InitC (ub U0 : ℕ) (n : Fin (K + K) → Fin (K + K) → ℕ) (ρ : Option S → RowData (K + K)) (p : Fin (K + K))
    (R C : Option S → Fin (K + K) → List Γ) : Prop :=
  (∀ s, RowOk (ρ s) (R s)) ∧ (∀ b, ucount ub (strOf cb fun s => R s b) = n p b) ∧
    (∀ b, ucount ub (strOf cb fun s => C s b) = n b p) ∧
    ∀ k : Fin U0, unitsOf ub (strOf cb fun s => R s p) k = unitsOf ub (strOf cb fun s => C s p) k
open Classical in
noncomputable def baseStep (ub : ℕ) (p : Fin (K + K)) : WStep F (Cell M U0 U1) (UW ub) where
  ι := (Option S → Fin (K + K) → List Γ) × (Option S → Fin (K + K) → List Γ)
  Om := (Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) => wordsLe Γ T) ×ˢ
    (Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) => wordsLe Γ T)
  wr := (dom n o grp g).filter fun c => c.1 = Fin.castAdd A' p ∧ isInit c.2 = true
  w RC _ := if InitC cb ub U0 (fun a b => (n a b).1) (fun s => ρ s p) p RC.1 RC.2 then
    partyW mu T q x p RC.1 RC.2 else 0
  v RC _ c := initV cb ub M.N U0 U1 RC.1 RC.2 p c.2
  rd := ∅
abbrev Bk (L : Law F) (p : L.Ro) := Σ i : L.I, ∀ ν : L.CnAt p, Fin (L.len i ν) → Bool
def chS (L : Law F) (p : L.Ro) {B : ℕ} (f : Fin B → Bk L p) (ν : L.CnAt p) : List Bool :=
  chString L.lab (fun j => L.len j ν) (fun k => (f k).1) (fun k => (f k).2 ν)
open Classical in
noncomputable def roleV (ub : ℕ) {M : Sys F (K + K + A') E} (r : M.R) {B : ℕ} (f : Fin B → Bk (M.kind r.1) r.2) :
    G.Uid (K + K) U0 M.N U1 → UW ub
  | .inl (_,_,_) => none
  | .inr (ν,k) => if h : ∃ c : (M.kind r.1).CnAt r.2, (⟨r.1, c.1⟩ : M.N) = ν then
      unitsOf ub (chS (M.kind r.1) r.2 f h.choose) k else none
open Classical in
noncomputable def roleStep (ub : ℕ) (r : M.R) : WStep F (Cell M U0 U1) (UW ub) where
  ι := Fin (P.num n o r.1 * ub) → Bk (M.kind r.1) r.2
  Om := univ
  wr := (dom n o grp g).filter fun c => c.1 = M.rp r ∧ isNewOf r.1 c.2 = true
  w f σ := if (∀ e : (M.kind r.1).SlAt r.2, ∀ id ∈ P.ids n o ⟨r.1, e.1⟩, σ (M.rp r, id) ≠ none) ∧
      ∀ ν : (M.kind r.1).CnAt r.2, ucount ub (chS (M.kind r.1) r.2 f ν) = (o ⟨r.1, ν.1⟩).1 + 1 then
    ∏ k, (M.kind r.1).tab r.2 (f k).1 (fun e => (slotBits (P.num n o r.1) (P.ids n o ⟨r.1, e.1⟩)
      fun id => σ (M.rp r, id)).getD k false) (f k).2 else 0
  v f _ c := roleV ub r f c.2
  rd := univ.filter fun c => c.1 = M.rp r ∧ ∃ e : (M.kind r.1).SlAt r.2, c.2 ∈ P.ids n o ⟨r.1, e.1⟩
def baseList : List (Fin (K + K)) := (List.finRange (K + K)).filter fun p => grp (Fin.castAdd A' p) = g
noncomputable def allRoles (M : Sys F (K + K + A') E) : List M.R := (List.finRange E).flatMap fun x =>
  (univ : Finset (M.kind x).Ro).toList.map (Sigma.mk x)
noncomputable def roleList (M : Sys F (K + K + A') E) : List M.R := (allRoles M).filter fun r => grp (M.rp r) = g
noncomputable def steps (ub : ℕ) : List (WStep F (Cell M U0 U1) (UW ub)) :=
  (baseList grp g).map (baseStep mu T cb q x ρ n o grp g ub) ++ (roleList grp g M).map (roleStep P n o grp g ub)
end
section facts
variable {mu : Letter S Unit Γ → Matrix Q Q F} {T : ℕ} {cb : Option Γ → Fin c → Bool}
  {M : Sys F (K + K + A') E} {P : G.Plan M U0 U1} {q : Fin (K + 1) → Q} {x : Fin K → List Γ}
  {ρ : Option S → Fin (K + K) → RowData (K + K)} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
  {o : M.N → Fin U1} {grp : Fin (K + K + A') → Gr} {g : Gr}
theorem mem_dom {c : Cell M U0 U1} : c ∈ dom n o grp g ↔
    grp c.1 = g ∧ c.2 ∈ G.Plan.seenAt n o E ∧ Holds (G.hold0 M.np) (G.hold1 M.np) c.1 c.2 := by
  simp [dom]
theorem mem_baseList {p : Fin (K + K)} : p ∈ baseList (A' := A') grp g ↔ grp (Fin.castAdd A' p) = g := by
  simp [baseList]
theorem mem_allRoles (r : M.R) : r ∈ allRoles M := by
  obtain ⟨x, p⟩ := r
  exact List.mem_flatMap.2 ⟨x, List.mem_finRange x, List.mem_map.2 ⟨p, Finset.mem_toList.2 (mem_univ p), rfl⟩⟩
theorem mem_roleList {r : M.R} : r ∈ roleList grp g M ↔ grp (M.rp r) = g := by
  simp [roleList, mem_allRoles]
theorem nodup_baseList : (baseList (A' := A') (K := K) grp g).Nodup := (List.nodup_finRange _).filter _
theorem pairwise_allRoles : (allRoles M).Pairwise fun r r' => r ≠ r' ∧ r.1 ≤ r'.1 := by
  unfold allRoles
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun {p p'} h => ⟨fun h' => h ?_, le_rfl⟩
    exact eq_of_heq (Sigma.mk.inj h').2
  · refine (List.pairwise_lt_finRange E).imp fun {x x'} hx r hr r' hr' => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 hr'
    exact ⟨fun h => hx.ne (Sigma.mk.inj h).1, hx.le⟩
theorem pairwise_roleList : (roleList grp g M).Pairwise fun r r' => r ≠ r' ∧ r.1 ≤ r'.1 :=
  pairwise_allRoles.filter _
theorem exists_role {a : Fin (K + K + A')} {ν : M.N} {k : Fin U1}
    (h : Holds (G.hold0 M.np) (G.hold1 M.np) a (G.Uid.new ν k : G.Uid (K + K) U0 M.N U1)) :
    ∃ d, a = M.rp (M.nr ν d) := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩
theorem role_eq_of_rp {x : Fin E} {p p' : (M.kind x).Ro} (h : M.rp ⟨x, p⟩ = M.rp ⟨x, p'⟩) : p = p' :=
  M.inj x h
theorem exists_cnAt {r : M.R} {ν : M.N} {k : Fin U1} (hx : ν.1 = r.1)
    (h : Holds (G.hold0 M.np) (G.hold1 M.np) (M.rp r) (G.Uid.new ν k : G.Uid (K + K) U0 M.N U1)) :
    ∃ c : (M.kind r.1).CnAt r.2, (⟨r.1, c.1⟩ : M.N) = ν := by
  obtain ⟨x, p⟩ := r
  obtain ⟨x', ν⟩ := ν
  simp only at hx
  subst hx
  rcases h with h | h
  · have : p = (M.kind x').c ν := role_eq_of_rp h
    exact ⟨⟨ν, Or.inl this.symm⟩, rfl⟩
  · have : p = (M.kind x').d ν := role_eq_of_rp h
    exact ⟨⟨ν, Or.inr this.symm⟩, rfl⟩
theorem holds_cnAt {r : M.R} (ν : (M.kind r.1).CnAt r.2) (k : Fin U1) :
    Holds (G.hold0 M.np) (G.hold1 M.np) (M.rp r) (G.Uid.new ⟨r.1, ν.1⟩ k : G.Uid (K + K) U0 M.N U1) := by
  obtain ⟨x, p⟩ := r
  obtain ⟨ν, h | h⟩ := ν
  · exact Or.inl (congrArg (M.part x) h.symm)
  · exact Or.inr (congrArg (M.part x) h.symm)
theorem roleV_new (r : M.R) {B : ℕ} (f : Fin B → Bk (M.kind r.1) r.2) (ν : (M.kind r.1).CnAt r.2) (k : Fin U1) :
    roleV ub r f (G.Uid.new ⟨r.1, ν.1⟩ k : G.Uid (K + K) U0 M.N U1) = unitsOf ub (chS (M.kind r.1) r.2 f ν) k := by
  have h : ∃ c : (M.kind r.1).CnAt r.2, (⟨r.1, c.1⟩ : M.N) = ⟨r.1, ν.1⟩ := ⟨ν, rfl⟩
  rw [roleV, dif_pos h]
  have : h.choose = ν := Subtype.ext (eq_of_heq (Sigma.mk.inj h.choose_spec).2)
  rw [this]
theorem wrs_steps : WStep.wrs (steps mu T cb P q x ρ n o grp g ub) = dom n o grp g := by
  ext ⟨a, id⟩
  rw [WStep.mem_wrs]
  constructor
  · rintro ⟨s, hs, hc⟩
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hs
      exact (mem_filter.1 hc).1
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hs
      exact (mem_filter.1 hc).1
  · intro hc
    obtain ⟨h1, h2, h3⟩ := mem_dom.1 hc
    cases id using Nc.G.Uid.splitId with
    | init a' b' k =>
      obtain ⟨p, rfl⟩ : ∃ p : Fin (K + K), a = Fin.castAdd A' p := by
        rcases h3 with h3 | h3
        · exact ⟨a', h3⟩
        · exact ⟨b', h3⟩
      exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨p, mem_baseList.2 h1, rfl⟩),
        mem_filter.2 ⟨hc, rfl, rfl⟩⟩
    | new ν k =>
      obtain ⟨d, rfl⟩ := exists_role h3
      refine ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨M.nr ν d, mem_roleList.2 h1, rfl⟩), ?_⟩
      exact mem_filter.2 ⟨hc, rfl, by simp [isNewOf, Sys.nr]⟩
theorem seq_steps (hP : P.Ok cap) : WStep.Seq (steps mu T cb P q x ρ n o grp g ub) := by
  have hnew : ∀ (r : M.R) (e : (M.kind r.1).SlAt r.2) (id) , id ∈ P.ids n o ⟨r.1, e.1⟩ →
      ∀ x', r.1 ≤ x' → isNewOf x' id = false := by
    intro r e id hid x' hx'
    have h1 := hP.sub n o _ (G.Plan.mem_ids.1 hid)
    have h2 := (G.Plan.mem_cur.1 h1).1
    cases id using Nc.G.Uid.splitId with
    | init _ _ _ => rfl
    | new ν k =>
      have h3 := (G.Plan.new_mem_seenAt.1 h2).1
      simp only [isNewOf, decide_eq_false_iff_not]
      rintro rfl
      exact absurd h3 (not_lt.2 hx')
  refine WStep.seq_of ?_ ?_
  · unfold steps
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine nodup_baseList.imp fun {p p'} hpp' => ⟨?_, disjoint_empty_left _⟩
      rw [disjoint_left]
      intro c hc hc'
      have h1 := (mem_filter.1 hc).2.1
      have h2 := (mem_filter.1 hc').2.1
      exact hpp' (Fin.castAdd_injective _ _ (h1.symm.trans h2))
    · rw [List.pairwise_map]
      refine pairwise_roleList.imp fun {r r'} hrr' => ⟨?_, ?_⟩
      · rw [disjoint_left]
        rintro ⟨a, id⟩ hc hc'
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hc
        obtain ⟨-, h4, h5⟩ := mem_filter.1 hc'
        cases id using Nc.G.Uid.splitId with
        | init _ _ _ => simp [isNewOf] at h3
        | new ν k =>
          simp only [isNewOf, decide_eq_true_eq] at h3 h5
          obtain ⟨x, p⟩ := r
          obtain ⟨x', p'⟩ := r'
          simp only at h2 h3 h4 h5
          obtain rfl := h3.symm.trans h5
          exact hrr'.1 (by rw [role_eq_of_rp (h2.symm.trans h4)])
      · rw [disjoint_left]
        rintro ⟨a, id⟩ hc hc'
        obtain ⟨-, -, e, he⟩ := mem_filter.1 hc
        have h5 := (mem_filter.1 hc').2.2
        rw [hnew r e id he _ hrr'.2] at h5
        exact absurd h5 (by simp)
    · intro s hs s' hs'
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hs
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hs'
      refine ⟨?_, disjoint_empty_left _⟩
      rw [disjoint_left]
      rintro ⟨a, id⟩ hc hc'
      have h1 := (mem_filter.1 hc).2.2
      have h2 := (mem_filter.1 hc').2.2
      cases id using Nc.G.Uid.splitId with
      | init _ _ _ => simp [isNewOf] at h2
      | new _ _ => simp [isInit] at h1
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hs
      exact ⟨disjoint_empty_left _, fun ω _ y y' _ => ⟨rfl, fun c _ => rfl⟩⟩
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hs
      refine ⟨?_, fun f _ y y' hy => ⟨?_, fun c _ => rfl⟩⟩
      · rw [disjoint_left]
        rintro ⟨a, id⟩ hc hc'
        obtain ⟨-, -, e, he⟩ := mem_filter.1 hc
        have h5 := (mem_filter.1 hc').2.2
        rw [hnew r e id he _ le_rfl] at h5
        exact absurd h5 (by simp)
      · have hy' : ∀ (e : (M.kind r.1).SlAt r.2), ∀ id ∈ P.ids n o ⟨r.1, e.1⟩, y (M.rp r, id) = y' (M.rp r, id) :=
          fun e id hid => hy _ (mem_filter.2 ⟨mem_univ _, rfl, e, hid⟩)
        have e1 : (∀ e : (M.kind r.1).SlAt r.2, ∀ id ∈ P.ids n o ⟨r.1, e.1⟩, y (M.rp r, id) ≠ none) ↔
            ∀ e : (M.kind r.1).SlAt r.2, ∀ id ∈ P.ids n o ⟨r.1, e.1⟩, y' (M.rp r, id) ≠ none := by
          refine forall_congr' fun e => forall₂_congr fun id hid => ?_
          rw [hy' e id hid]
        have e2 : ∀ e : (M.kind r.1).SlAt r.2, slotBits (P.num n o r.1) (P.ids n o ⟨r.1, e.1⟩)
            (fun id => y (M.rp r, id)) = slotBits (P.num n o r.1) (P.ids n o ⟨r.1, e.1⟩)
            (fun id => y' (M.rp r, id)) := by
          intro e
          unfold slotBits
          congr 1
          refine List.flatMap_congr fun id hid => ?_
          simp only [hy' e id hid]
        simp only [roleStep, e1, e2]
end facts
end Nc.Grp
end

-- Nc.Grp.Script
section
namespace Nc.Grp
open NS1 NS1.Tree Finset Nc.G Nc.Cut
structure Body where
  flags : List (List ℕ)
  kR : List (List (List Bool))
  kC : List (List (List Bool))
inductive Ins where
  | block (q q' : ℕ) (B : Body)
  | input (part : List (List Bool)) (B : Body)
  | both (k k' : List Bool)
  | one (k w : List Bool)
  | role (j t : ℕ) (slots keys : List (List (List Bool)))
def keysT (l : List (List (List Bool))) : Tree := listT (l.map fun ks => listT (ks.map ofBits))
namespace Body
def tree (B : Body) : Tree :=
  .cons (listT (B.flags.map fun l => listT (l.map num))) (.cons (keysT B.kR) (keysT B.kC))
end Body
namespace Ins
def tree : Ins → Tree
  | block q q' B => .cons (num 0) (.cons (.cons (num q) (num q')) B.tree)
  | input part B => .cons (num 1) (.cons (listT (part.map ofBits)) B.tree)
  | both k k' => .cons (num 2) (.cons (ofBits k) (ofBits k'))
  | one k w => .cons (num 3) (.cons (ofBits k) (ofBits w))
  | role j t slots keys => .cons (num (4 + j)) (.cons (num t)
      (.cons (keysT slots) (keysT keys)))
end Ins
def scriptT (bT bub : List Bool) (l : List Ins) : Tree :=
  .cons (.cons (ofBits bT) (ofBits bub)) (listT (l.map Ins.tree))
def bval (w : List Bool) : ℕ := w.foldl (fun a b => 2 * a + b.toNat) 0
def rowFlag {A : ℕ} (d : RowData A) (b : Fin A) : ℕ :=
  if d.1 then 0 else if b = d.2.1 ∨ b = d.2.2 then 1 else if d.2.1 ≤ b ∧ b ≤ d.2.2 then 2 else 0
section group
variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {A' K E U0 U1 ub c : ℕ} {Gr : Type} [DecidableEq Gr]
variable (qn : Q → ℕ) (cb : Option Γ → Fin c → Bool) {M : Sys F (K + K + A') E} (P : G.Plan M U0 U1)
  (q : Fin (K + 1) → Q) (x : Fin K → List Γ) (ρ : Option S → Fin (K + K) → RowData (K + K))
  (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (o : M.N → Fin U1) (grp : Fin (K + K + A') → Gr) (g : Gr)
  (key : Cell M U0 U1 → List Bool) (dkey : Fin (K + K) × Fin U0 → List Bool) (tg : M.R → ℕ)
noncomputable def bodyOf (p : Fin (K + K)) : Body where
  flags := (univ : Finset (Option S)).toList.map fun s => (List.ofFn fun b => rowFlag (ρ s p) b).reverse
  kR := List.ofFn fun b => ((List.finRange U0).filter fun k => k.1 < (n p b).1).map fun k =>
    key (Fin.castAdd A' p, .init p b k)
  kC := List.ofFn fun b => ((List.finRange U0).filter fun k => k.1 < (n b p).1).map fun k =>
    if b = p then dkey (p, k) else key (Fin.castAdd A' p, .init b p k)
noncomputable def baseIns (p : Fin (K + K)) : List Ins :=
  Fin.addCases (motive := fun _ => Ins)
    (fun κ => .block (qn (q κ.castSucc)) (qn (q κ.succ)) (bodyOf ρ n key dkey (Fin.castAdd K κ)))
    (fun κ => .input ((x κ).map fun a => List.ofFn (cb (some a))).reverse (bodyOf ρ n key dkey (Fin.natAdd K κ))) p ::
  ((List.finRange U0).filter fun k => k.1 < (n p p).1).map fun k =>
    .both (key (Fin.castAdd A' p, .init p p k)) (dkey (p, k))
noncomputable def roleIns (r : M.R) : Ins :=
  .role (tg r) (P.num n o r.1)
    ((univ : Finset ((M.kind r.1).SlAt r.2)).toList.map fun e =>
      ((P.ids n o ⟨r.1, e.1⟩).map fun id => key (M.rp r, id)).reverse)
    ((univ : Finset ((M.kind r.1).CnAt r.2)).toList.map fun ν =>
      ((List.finRange U1).filter fun k => k ≤ o ⟨r.1, ν.1⟩).map fun k => key (M.rp r, .new ⟨r.1, ν.1⟩ k))
noncomputable def endIns (b : G.Uid (K + K) U0 M.N U1 → UW ub) : List Ins :=
  ((G.allIds (K + K) U0 M.N U1).filter fun id => id ∈ P.cur n o E).filterMap fun id =>
    if grp (G.hold0 M.np id) = g then
      if grp (G.hold1 M.np id) = g then some (.both (key (G.hold0 M.np id, id)) (key (G.hold1 M.np id, id)))
      else some (.one (key (G.hold0 M.np id, id)) (uwBits (b id)))
    else if grp (G.hold1 M.np id) = g then some (.one (key (G.hold1 M.np id, id)) (uwBits (b id)))
    else none
noncomputable def script (b : G.Uid (K + K) U0 M.N U1 → UW ub) : List Ins :=
  (baseList (A' := A') grp g).flatMap (baseIns qn cb q x ρ n key dkey) ++
  (roleList grp g M).map (roleIns P n o key tg) ++ endIns P n o grp g key b
end group
end Nc.Grp
end

-- Nc.Grp.Lang
section
namespace Nc.Grp
open NS1 NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {α β γ : Type}
def bindL (l : List (A × α)) (f : α → List (A × β)) : List (A × β) :=
  l.flatMap fun p => (f p.2).map fun r => (p.1 * r.1, r.2)
def sumL (l : List (A × α)) (G : α → A) : A := (l.map fun p => p.1 * G p.2).sum
@[simp] theorem sumL_nil (G : α → A) : sumL ([] : List (A × α)) G = 0 := rfl
@[simp] theorem sumL_cons (p : A × α) (l : List (A × α)) (G : α → A) :
    sumL (p :: l) G = p.1 * G p.2 + sumL l G := by simp [sumL]
theorem sumL_append (l l' : List (A × α)) (G : α → A) : sumL (l ++ l') G = sumL l G + sumL l' G := by
  simp [sumL]
@[simp] theorem sumL_single (a : α) (G : α → A) : sumL [((1 : A), a)] G = G a := by simp [sumL]
theorem sumL_map_mul (c : A) (l : List (A × α)) (G : α → A) :
    sumL (l.map fun r => (c * r.1, r.2)) G = c * sumL l G := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, sumL_cons, ih]; ring
theorem sumL_bindL (l : List (A × α)) (f : α → List (A × β)) (G : β → A) :
    sumL (bindL l f) G = sumL l fun a => sumL (f a) G := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [sumL_cons, ← ih, bindL, List.flatMap_cons, sumL_append, sumL_map_mul]
    rfl
theorem sumL_congr {l : List (A × α)} {G G' : α → A} (h : ∀ p ∈ l, G p.2 = G' p.2) : sumL l G = sumL l G' := by
  unfold sumL
  congr 1
  exact List.map_congr_left fun p hp => by rw [h p hp]
theorem sumL_map (l : List (A × α)) (e : α → β) (G : β → A) :
    sumL (l.map (Prod.map id e)) G = sumL l fun a => G (e a) := by
  unfold sumL
  rw [List.map_map]
  rfl
theorem wsum_eq_sumL (Q : List (A × Tree)) (φ : Tree → A) : wsum Q φ = sumL Q φ := rfl
theorem mem_bindL {l : List (A × α)} {f : α → List (A × β)} {p : A × β} (h : p ∈ bindL l f) :
    ∃ a ∈ l, ∃ r ∈ f a.2, p.2 = r.2 := by
  unfold bindL at h
  rw [List.mem_flatMap] at h
  obtain ⟨a, ha, h⟩ := h
  rw [List.mem_map] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨a, ha, r, hr, rfl⟩
theorem mem_bindL_of {l : List (A × α)} {f : α → List (A × β)} {a : A × α} {r : A × β} (ha : a ∈ l)
    (hr : r ∈ f a.2) : (a.1 * r.1, r.2) ∈ bindL l f :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨r, hr, rfl⟩⟩
theorem bindL_single (a : α) (f : α → List (A × β)) : bindL [((1 : A), a)] f = f a := by
  simp [bindL]
theorem bindL_assoc (l : List (A × α)) (f : α → List (A × β)) (g : β → List (A × γ)) :
    bindL (bindL l f) g = bindL l fun a => bindL (f a) g := by
  simp only [bindL, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def, mul_assoc]
theorem bindL_pure (l : List α) (g : α → β) (f : β → List (A × γ)) :
    bindL (l.map fun t => ((1 : A), g t)) f = l.flatMap fun t => f (g t) := by
  simp only [bindL, List.flatMap_map, one_mul, List.map_id']
theorem _root_.NS1.Does.wsum_unique {F : Fm} {x : Tree} {Q Q' : List (A × Tree)} {c d : ℕ} (h : Does θ F x Q c)
    (h' : Does θ F x Q' d) (φ : Tree → A) : wsum Q φ = wsum Q' φ := by
  rw [← h.evl.2 φ, ← h'.evl.2 φ]
theorem _root_.NS1.Does.replace {F : Fm} {x : Tree} {Q Q' : List (A × Tree)} {c : ℕ} (h : Does θ F x Q c) (hQ : Q = Q') :
    Does θ F x Q' c := hQ ▸ h
theorem _root_.NS1.Does.appT {F : Fm} {x p : Tree} {l : List (A × β)} {enc : β → Tree} {f : β → List (A × Tree)} {c d : ℕ}
    (hF : Does θ F x (l.map (Prod.map id enc)) c) (hG : ∀ b ∈ l, Does θ (Fm.ofTree p) (enc b.2) (f b.2) d) :
    Does θ (app p F) x (bindL l f) (c + d + 2) := by
  classical
  let R : Tree → List (A × Tree) := fun t => if h : ∃ b ∈ l, enc b.2 = t then f h.choose.2 else []
  have hR : ∀ b ∈ l, ∃ b' ∈ l, R (enc b.2) = f b'.2 ∧ enc b'.2 = enc b.2 := by
    intro b hb
    have h : ∃ b' ∈ l, enc b'.2 = enc b.2 := ⟨b, hb, rfl⟩
    exact ⟨h.choose, h.choose_spec.1, dif_pos h, h.choose_spec.2⟩
  have h1 := Does.app (p := p) (R := R) (d := d) hF (by
    intro q hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    obtain ⟨b', hb', e1, e2⟩ := hR b hb
    show Does θ (Fm.ofTree p) (enc b.2) (R (enc b.2)) d
    rw [e1, ← e2]
    exact hG b' hb')
  refine h1.congr ?_ fun φ => ?_
  · intro z hz
    obtain ⟨q, hq, r, hr, h3, h4⟩ := mem_bindW hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    obtain ⟨b', hb', e1, e2⟩ := hR b hb
    have hr' : r ∈ f b'.2 := by rw [← e1]; exact hr
    exact ⟨_, mem_bindL_of hb' hr', h3.symm⟩
  · rw [wsum_bindW, wsum_eq_sumL, wsum_eq_sumL, sumL_bindL, sumL_map]
    refine sumL_congr fun b hb => ?_
    obtain ⟨b', hb', e1, e2⟩ := hR b hb
    rw [e1]
    have h5 := hG b' hb'
    rw [e2] at h5
    exact Does.wsum_unique h5 (hG b hb) φ
theorem _root_.NS1.Does.lettT {F G : Fm} {x : Tree} {l : List (A × β)} {enc : β → Tree} {f : β → List (A × Tree)} {c d : ℕ}
    (hF : Does θ F x (l.map (Prod.map id enc)) c) (hG : ∀ b ∈ l, Does θ G (enc b.2) (f b.2) d) :
    Does θ (lett F G) x (bindL l f) (c + d + 2) :=
  Does.appT (p := G.code) hF (by rw [Fm.ofTree_code]; exact hG)
theorem bindL_map (l : List (A × α)) (f : α → List (A × β)) (e : β → γ) :
    bindL l (fun a => (f a).map (Prod.map id e)) = (bindL l f).map (Prod.map id e) := by
  simp only [bindL, List.map_flatMap, List.map_map]
  rfl
theorem _root_.NS1.Does.lettE {F G : Fm} {x : Tree} {l : List (A × β)} {enc : β → Tree} {enc' : γ → Tree}
    {f : β → List (A × γ)} {c d : ℕ} (hF : Does θ F x (l.map (Prod.map id enc)) c)
    (hG : ∀ b ∈ l, Does θ G (enc b.2) ((f b.2).map (Prod.map id enc')) d) :
    Does θ (lett F G) x ((bindL l f).map (Prod.map id enc')) (c + d + 2) := by
  rw [← bindL_map]
  exact Does.lettT hF hG
theorem _root_.NS1.Does.ite_nil {F G H : Fm} {x : Tree} {a : A} {Q : List (A × Tree)} {c d : ℕ} (hF : Does θ F x [(a, .nil)] c)
    (hH : Does θ H x Q d) : Does θ (.ite F G H) x (Q.map fun r => (a * r.1, r.2)) (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hH
  have hout : ∀ r ∈ l, r.out = .nil := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.ite (L := fun _ => l') e1 (fun r hr h => absurd (hout r hr) h) (fun r _ _ => f1), ?_, fun φ => ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, q, hq, b3⟩ := f2 s hs
    refine ⟨by simp [Run.seq, Run.tick, a1, b1], ?_, (a * q.1, q.2), List.mem_map.2 ⟨q, hq, rfl⟩, b3⟩
    simp only [Run.seq, Run.tick]
    omega
  · rw [sum_flatMap_map]
    have h1 : ∀ r ∈ l, ((l'.map fun s => (r.seq s).tick s.out).map fun u => u.th * φ u.out).sum = r.th * wsum Q φ := by
      intro r _
      rw [List.map_map, ← f3 φ, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, mul_assoc]
    rw [List.map_congr_left h1]
    have := e3 fun _ => wsum Q φ
    rw [this]
    simp only [wsum_cons, wsum_nil, add_zero]
    exact (sumL_map_mul a Q φ).symm
theorem _root_.NS1.Does.runT {F G : Fm} {x p : Tree} {l : List (A × β)} {enc : β → Tree} {f : β → List (A × Tree)} {c d e : ℕ}
    (hF : Gives θ F x p c) (hG : Does θ G x (l.map (Prod.map id enc)) d)
    (h : ∀ b ∈ l, Does θ (Fm.ofTree p) (enc b.2) (f b.2) e) : Does θ (.run F G) x (bindL l f) (c + d + e + 1) := by
  classical
  let R : Tree → List (A × Tree) := fun t => if h : ∃ b ∈ l, enc b.2 = t then f h.choose.2 else []
  have hR : ∀ b ∈ l, ∃ b' ∈ l, R (enc b.2) = f b'.2 ∧ enc b'.2 = enc b.2 := by
    intro b hb
    have h : ∃ b' ∈ l, enc b'.2 = enc b.2 := ⟨b, hb, rfl⟩
    exact ⟨h.choose, h.choose_spec.1, dif_pos h, h.choose_spec.2⟩
  have h1 := Does.runW (p := p) (R := R) (e := e) hF hG (by
    intro q hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    obtain ⟨b', hb', e1, e2⟩ := hR b hb
    show Does θ (Fm.ofTree p) (enc b.2) (R (enc b.2)) e
    rw [e1, ← e2]
    exact h b' hb')
  refine h1.congr ?_ fun φ => ?_
  · intro z hz
    obtain ⟨q, hq, r, hr, h3, h4⟩ := mem_bindW hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    obtain ⟨b', hb', e1, e2⟩ := hR b hb
    have hr' : r ∈ f b'.2 := by rw [← e1]; exact hr
    exact ⟨_, mem_bindL_of hb' hr', h3.symm⟩
  · rw [wsum_bindW, wsum_eq_sumL, wsum_eq_sumL, sumL_bindL, sumL_map]
    refine sumL_congr fun b hb => ?_
    obtain ⟨b', hb', e1, e2⟩ := hR b hb
    rw [e1]
    have h5 := h b' hb'
    rw [e2] at h5
    exact Does.wsum_unique h5 (h b hb) φ
theorem _root_.NS1.Does.letkT {F G : Fm} {x : Tree} {l : List (A × β)} {enc : β → Tree} {f : β → List (A × Tree)}
    {c d : ℕ} (hF : Does θ F x (l.map (Prod.map id enc)) c) (hG : ∀ b ∈ l, Does θ G (.cons x (enc b.2)) (f b.2) d) :
    Does θ (lett (.cons .id F) G) x (bindL l f) (c + d + 4) := by
  have h1 : Does θ (.cons .id F) x (l.map (Prod.map id fun b => .cons x (enc b))) (1 + c + 1) := by
    refine (Does.cons (Gives.id (θ := θ) x) hF).replace ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, one_mul]
    rfl
  exact (Does.lettT h1 hG).mono (by omega)
section Fold
variable {ε : Type}
def foldL (f : ε → β → List (A × β)) : List ε → β → List (A × β)
  | [], s => [(1, s)]
  | x :: xs, s => bindL (f x s) (foldL f xs)
theorem foldB_doesT {step : Fm} {encE : ε → Tree} {enc : β → Tree} {f : ε → β → List (A × β)}
    {Inv : List ε → β → Prop} {d : ε → ℕ} {xs : List ε} (h : ∀ x ys s, x ∈ xs → Inv (x :: ys) s →
      Does θ step (.cons (encE x) (enc s)) ((f x s).map (Prod.map id enc)) (d x) ∧ ∀ q ∈ f x s, Inv ys q.2)
    {s : β} (hs : Inv xs s) :
    Does θ (foldB step) (.cons (foldB step).code (.cons (enc s) (listT (xs.map encE))))
      ((foldL f xs s).map (Prod.map id enc)) ((xs.map fun x => d x + 30).sum + 10) := by
  induction xs generalizing s with
  | nil => exact (Does.ite_false (Gives.id _).tl.tl (Gives.id _).tl.hd).mono (by simp)
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := h x xs s List.mem_cons_self hs
    rw [List.map_cons]
    have e1 : Does θ (lett (.cons (.hd (.tl (.tl .id))) (.hd (.tl .id))) step)
        (.cons (foldB step).code (.cons (enc s) (listT (encE x :: xs.map encE)))) ((f x s).map (Prod.map id enc))
        (8 + d x + 2) :=
      Does.of_gives (Gives.cons (Gives.id _).tl.tl.hd (Gives.id _).tl.hd) h1
    have e2 := Does.cons (Gives.id (θ := θ) (.cons (foldB step).code (.cons (enc s) (listT (encE x :: xs.map encE))))).hd
      (Does.cons e1 (Gives.id (.cons (foldB step).code (.cons (enc s) (listT (encE x :: xs.map encE))))).tl.tl.tl)
    have e3 : Does θ (.cons (.hd .id) (.cons (lett (.cons (.hd (.tl (.tl .id))) (.hd (.tl .id))) step)
        (.tl (.tl (.tl .id))))) (.cons (foldB step).code (.cons (enc s) (listT (encE x :: xs.map encE))))
        ((f x s).map (Prod.map id fun s' => .cons (foldB step).code (.cons (enc s') (listT (xs.map encE)))))
        (8 + d x + 2 + 8) := by
      refine (e2.replace ?_).mono (by omega)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, one_mul, mul_one,
        List.map_map, flatMap_single]
      rfl
    have hR : ∀ b ∈ f x s, Does θ (Fm.ofTree (foldB step).code)
        (.cons (foldB step).code (.cons (enc b.2) (listT (xs.map encE))))
        ((foldL f xs b.2).map (Prod.map id enc)) ((xs.map fun x => d x + 30).sum + 10) := by
      intro b hb
      rw [Fm.ofTree_code]
      exact ih (fun y ys s hy => h y ys s (List.mem_cons_of_mem _ hy)) (h2 b hb)
    have e4 := Does.runT (f := fun s' => (foldL f xs s').map (Prod.map id enc))
      (Gives.id (θ := θ) (.cons (foldB step).code (.cons (enc s) (listT (encE x :: xs.map encE))))).hd e3 hR
    rw [bindL_map] at e4
    refine (Does.ite_true (Gives.id _).tl.tl (by simp [listT]) e4).mono ?_
    simp only [List.map_cons, List.sum_cons]
    omega
theorem foldT {step s l : Fm} {x : Tree} {encE : ε → Tree} {enc : β → Tree} {f : ε → β → List (A × β)}
    {Inv : List ε → β → Prop} {d : ε → ℕ} {xs : List ε} {cs cl : ℕ} {s₀ : β} (hs : Gives θ s x (enc s₀) cs)
    (hl : Gives θ l x (listT (xs.map encE)) cl) (h : ∀ x ys s, x ∈ xs → Inv (x :: ys) s →
      Does θ step (.cons (encE x) (enc s)) ((f x s).map (Prod.map id enc)) (d x) ∧ ∀ q ∈ f x s, Inv ys q.2)
    (h0 : Inv xs s₀) : Does θ (foldF step s l) x ((foldL f xs s₀).map (Prod.map id enc))
      (cs + cl + (xs.map fun x => d x + 30).sum + 20) := by
  have h1 := Gives.cons (Gives.quote (θ := θ) (foldB step).code x) (Gives.cons hs hl)
  have h2 := Does.appT (p := (foldB step).code) (l := [((1 : A), ())])
    (enc := fun _ => .cons (foldB step).code (.cons (enc s₀) (listT (xs.map encE))))
    (f := fun _ => (foldL f xs s₀).map (Prod.map id enc)) h1 (fun b _ => by
      rw [Fm.ofTree_code]
      exact foldB_doesT h h0)
  rw [bindL_single] at h2
  exact h2.mono (by omega)
theorem foldL_det (g : ε → β → β) (xs : List ε) (s : β) :
    foldL (A := A) (fun x s => [(1, g x s)]) xs s = [(1, xs.foldl (fun s x => g x s) s)] := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [foldL, bindL_single, ih]; rfl
theorem foldTG {step s l : Fm} {x : Tree} {encE : ε → Tree} {enc : β → Tree} {g : ε → β → β}
    {Inv : List ε → β → Prop} {d : ε → ℕ} {xs : List ε} {cs cl : ℕ} {s₀ : β} (hs : Gives θ s x (enc s₀) cs)
    (hl : Gives θ l x (listT (xs.map encE)) cl) (h : ∀ x ys s, x ∈ xs → Inv (x :: ys) s →
      Gives θ step (.cons (encE x) (enc s)) (enc (g x s)) (d x) ∧ Inv ys (g x s)) (h0 : Inv xs s₀) :
    Gives θ (foldF step s l) x (enc (xs.foldl (fun s x => g x s) s₀))
      (cs + cl + (xs.map fun x => d x + 30).sum + 20) := by
  have := foldT (θ := θ) (f := fun x s => [((1 : A), g x s)]) (enc := enc) hs hl (fun x ys s hx hs => by
    obtain ⟨h1, h2⟩ := h x ys s hx hs
    refine ⟨h1, fun q hq => ?_⟩
    rw [List.mem_singleton] at hq
    subst hq
    exact h2) h0
  rw [foldL_det] at this
  exact this
end Fold
end Nc.Grp
end

-- Nc.Grp.Trans
section
namespace Nc.Grp
open NS1 NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
theorem exists_uniform {ι : Type*} [Finite ι] {P : ι → ℕ → Prop} (hm : ∀ i k k', k ≤ k' → P i k → P i k')
    (h : ∀ i, ∃ k, P i k) : ∃ k, ∀ i, P i k := by
  classical
  cases nonempty_fintype ι
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun i => hm i _ _ (Finset.le_sup (Finset.mem_univ i)) (hk i)⟩
theorem listT_hd (l : List Tree) : (listT l).hd = l.getD 0 .nil := by cases l <;> rfl
theorem listT_tl (l : List Tree) : (listT l).tl = listT l.tail := by cases l <;> rfl
theorem ofBits_hd (w : List Bool) : (ofBits w).hd = bit (w.headD false) := by cases w <;> rfl
theorem ofBits_tl (w : List Bool) : (ofBits w).tl = ofBits w.tail := by cases w <;> rfl
theorem num_eq_listT (k : ℕ) : num k = listT (List.replicate k .nil) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [num, ih, List.replicate_succ, listT]
theorem num_eq_ofBits (k : ℕ) : num k = ofBits (List.replicate k false) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [num, ih, List.replicate_succ, ofBits]; rfl
def nthF : ℕ → Fm → Fm
  | 0, b => .hd b
  | k + 1, b => nthF k (.tl b)
theorem nthF_gives {b : Fm} {x : Tree} {l : List Tree} {c : ℕ} (k : ℕ) (h : Gives θ b x (listT l) c) :
    Gives θ (nthF k b) x (l.getD k .nil) (c + k + 1) := by
  induction k generalizing b l c with
  | zero => rw [← listT_hd]; exact h.hd
  | succ k ih =>
    have h1 := h.tl
    rw [listT_tl] at h1
    have h2 := ih h1
    have e : l.tail.getD k (.nil : Tree) = l.getD (k + 1) .nil := by cases l <;> simp
    rw [e] at h2
    exact h2.mono (by omega)
def mkList : List Fm → Fm
  | [] => .quote .nil
  | f :: fs => .cons f (mkList fs)
theorem mkList_gives {m : ℕ} {f : Fin m → Fm} {x : Tree} {o : Fin m → Tree} {c : ℕ}
    (h : ∀ i, Gives θ (f i) x (o i) c) : Gives θ (mkList (List.ofFn f)) x (listT (List.ofFn o)) (m * (c + 1) + 1) := by
  induction m with
  | zero => simpa [mkList, listT] using Gives.quote (θ := θ) (.nil : Tree) x
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, mkList, listT]
    refine (Gives.cons (h 0) (ih fun i => h i.succ)).mono ?_
    rw [Nat.add_mul]
    omega
def pushF : List Tree → Fm → Fm
  | [], b => b
  | t :: ts, b => .cons (.quote t) (pushF ts b)
theorem pushF_gives {b : Fm} {x : Tree} {l : List Tree} {c : ℕ} (ts : List Tree) (h : Gives θ b x (listT l) c) :
    Gives θ (pushF ts b) x (listT (ts ++ l)) (c + 2 * ts.length) := by
  induction ts with
  | nil => exact h
  | cons t ts ih =>
    refine (Gives.cons (Gives.quote t x) ih).mono ?_
    rw [List.length_cons]
    omega
def dispF : (m : ℕ) → (Fin m → Fm) → ((Fin m → Bool) → Fm) → Fm
  | 0, _, k => k Fin.elim0
  | m + 1, g, k => .ite (g 0) (dispF m (fun i => g i.succ) fun v => k (Fin.cons true v))
      (dispF m (fun i => g i.succ) fun v => k (Fin.cons false v))
theorem dispF_does {m : ℕ} {g : Fin m → Fm} {k : (Fin m → Bool) → Fm} {x : Tree} {v : Fin m → Bool}
    {Q : List (A × Tree)} {c d : ℕ} (hg : ∀ i, Gives θ (g i) x (bit (v i)) c) (hk : Does θ (k v) x Q d) :
    Does θ (dispF m g k) x Q (m * (c + 1) + d) := by
  induction m with
  | zero =>
    have : v = Fin.elim0 := funext fun i => i.elim0
    rw [this] at hk
    exact hk.mono (by omega)
  | succ m ih =>
    have hv : Fin.cons (v 0) (fun i => v i.succ) = v := Fin.cons_self_tail v
    have h1 := ih (k := fun w => k (Fin.cons (v 0) w)) (v := fun i => v i.succ) (fun i => hg i.succ) (by rw [hv]; exact hk)
    have h0 := hg 0
    rw [dispF]
    cases hb : v 0 with
    | true =>
      rw [hb] at h0 h1
      refine (Does.ite_true h0 (by simp [bit, one]) h1).mono ?_
      rw [Nat.add_mul]
      omega
    | false =>
      rw [hb] at h0 h1
      refine (Does.ite_false h0 h1).mono ?_
      rw [Nat.add_mul]
      omega
def switchF (t : Fm) : List Fm → Fm
  | [] => .fail
  | f :: fs => .ite t (switchF (.tl t) fs) f
theorem switchF_does {t : Fm} {fs : List Fm} {x : Tree} {j c d : ℕ} {Q : List (A × Tree)}
    (ht : Gives θ t x (num j) c) {f : Fm} (hf : fs[j]? = some f) (h : Does θ f x Q d) :
    Does θ (switchF t fs) x Q ((j + 1) * (c + j + 1) + d) := by
  induction fs generalizing t j c with
  | nil => simp at hf
  | cons f' fs ih =>
    rw [switchF]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      subst hf
      exact (Does.ite_false ht h).mono (by omega)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hf
      have h1 := ih (t := .tl t) (j := j) (c := c + 1) ht.tl hf
      refine (Does.ite_true ht (by simp [num]) h1).mono ?_
      have : (j + 1 + 1) * (c + (j + 1) + 1) = (j + 1) * (c + 1 + j + 1) + (c + (j + 1) + 1) := by ring
      omega
section transducer
variable {Λ : Type}
structure Opt (nC nO : ℕ) (Λ : Type) where
  wt : WE
  nxt : Fin nC
  push : Fin nO → List Λ
variable {nC nI nO : ℕ}
abbrev TSt (nC nI nO : ℕ) (Λ : Type) := Fin nC × (Fin nI → List Bool) × (Fin nO → List Λ)
variable (eL : Λ → Tree)
def encS (s : TSt nC nI nO Λ) : Tree :=
  .cons (num s.1) (.cons (listT (List.ofFn fun i => ofBits (s.2.1 i)))
    (listT (List.ofFn fun j => listT ((s.2.2 j).map eL))))
def Opt.app (o : Opt nC nO Λ) (s : TSt nC nI nO Λ) : TSt nC nI nO Λ :=
  (o.nxt, fun i => (s.2.1 i).tail, fun j => o.push j ++ s.2.2 j)
variable (θ) in
def stepL (tab : Fin nC → (Fin nI → Bool) → List (Opt nC nO Λ)) (s : TSt nC nI nO Λ) : List (A × TSt nC nI nO Λ) :=
  (tab s.1 fun i => (s.2.1 i).headD false).map fun o => (o.wt.val θ, o.app s)
variable {eL}
theorem ins_gives {s : TSt nC nI nO Λ} (i : Fin nI) :
    Gives θ (nthF i (.hd (.tl .id))) (encS eL s) (ofBits (s.2.1 i)) (nI + 4) := by
  have h1 : Gives θ (.hd (.tl .id)) (encS eL s) (listT (List.ofFn fun i => ofBits (s.2.1 i))) 3 := (Gives.id _).tl.hd
  have h2 := nthF_gives i h1
  rw [List.getD_eq_getElem _ _ (by simp)] at h2
  simp only [List.getElem_ofFn, Fin.eta] at h2
  exact h2.mono (by have := i.2; omega)
theorem outs_gives {s : TSt nC nI nO Λ} (j : Fin nO) :
    Gives θ (nthF j (.tl (.tl .id))) (encS eL s) (listT ((s.2.2 j).map eL)) (nO + 4) := by
  have h1 : Gives θ (.tl (.tl .id)) (encS eL s) (listT (List.ofFn fun j => listT ((s.2.2 j).map eL))) 3 :=
    (Gives.id _).tl.tl
  have h2 := nthF_gives j h1
  rw [List.getD_eq_getElem _ _ (by simp)] at h2
  simp only [List.getElem_ofFn, Fin.eta] at h2
  exact h2.mono (by have := j.2; omega)
variable (eL)
theorem ex_opt (o : Opt nC nO Λ) : ∃ F κ, ∀ s : TSt nC nI nO Λ,
    Does θ F (encS eL s) [(o.wt.val θ, encS eL (o.app s))] κ := by
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ j : Fin nO, 2 * (o.push j).length ≤ κ := exists_uniform
    (fun i k k' h h' => h'.trans h) fun j => ⟨_, le_rfl⟩
  refine ⟨.ite o.wt.fm .fail (.cons (.quote (num o.nxt)) (.cons
    (mkList (List.ofFn fun i : Fin nI => .tl (nthF i (.hd (.tl .id)))))
    (mkList (List.ofFn fun j : Fin nO => pushF ((o.push j).map eL) (nthF j (.tl (.tl .id))))))),
    o.wt.cost + (1 + (nI * (nI + 5 + 1) + 1 + (nO * (nO + 4 + κ + 1) + 1) + 1) + 1) + 1, fun s => ?_⟩
  have h1 : Gives θ (mkList (List.ofFn fun i : Fin nI => .tl (nthF i (.hd (.tl .id))))) (encS eL s)
      (listT (List.ofFn fun i => ofBits (s.2.1 i).tail)) _ := mkList_gives (c := nI + 5) fun i => by
    rw [← ofBits_tl]
    exact (ins_gives i).tl
  have h2 : Gives θ (mkList (List.ofFn fun j : Fin nO => pushF ((o.push j).map eL) (nthF j (.tl (.tl .id)))))
      (encS eL s) (listT (List.ofFn fun j => listT ((o.push j ++ s.2.2 j).map eL))) _ :=
    mkList_gives (c := nO + 4 + κ) fun j => by
      rw [List.map_append]
      exact (pushF_gives ((o.push j).map eL) (outs_gives j)).mono (by
        have := hκ j
        rw [List.length_map]
        omega)
  have h3 := Does.ite_nil (G := .fail) (o.wt.does (θ := θ) (encS eL s))
    (Gives.cons (Gives.quote (num o.nxt) (encS eL s)) (Gives.cons h1 h2))
  refine h3.replace ?_
  simp only [List.map_cons, List.map_nil, mul_one]
  rfl
theorem ex_opts (os : List (Opt nC nO Λ)) : ∃ F κ, ∀ s : TSt nC nI nO Λ,
    Does θ F (encS eL s) (os.map fun o => (o.wt.val θ, encS eL (o.app s))) κ := by
  induction os with
  | nil => exact ⟨.fail, 0, fun s => Does.fail _⟩
  | cons o os ih =>
    obtain ⟨F, κ, h⟩ := ih
    obtain ⟨G, κ', h'⟩ := ex_opt (θ := θ) (nI := nI) eL o
    exact ⟨.ite .guess G F, max κ' κ + 2, fun s => Does.either (h' s) (h s)⟩
theorem ex_step (tab : Fin nC → (Fin nI → Bool) → List (Opt nC nO Λ)) : ∃ F κ, ∀ s : TSt nC nI nO Λ,
    Does θ F (encS eL s) ((stepL θ tab s).map (Prod.map id (encS eL))) κ := by
  choose F κ h using fun z : Fin nC × (Fin nI → Bool) => ex_opts (θ := θ) (nI := nI) eL (tab z.1 z.2)
  obtain ⟨κ', hκ'⟩ : ∃ κ', ∀ z, κ z ≤ κ' := exists_uniform (fun i k k' h h' => h'.trans h) fun z => ⟨_, le_rfl⟩
  refine ⟨switchF (.hd .id) (List.ofFn fun c : Fin nC => dispF nI (fun i => .hd (nthF i (.hd (.tl .id)))) fun v => F (c, v)),
    (nC + 1) * (nC + 4) + (nI * (nI + 5 + 1) + κ'), fun s => ?_⟩
  have h1 := (h (s.1, fun i => (s.2.1 i).headD false) s).mono (hκ' _)
  have h2 := dispF_does (θ := θ) (x := encS eL s) (g := fun i => .hd (nthF i (.hd (.tl .id)))) (k := fun v => F (s.1, v))
    (v := fun i => (s.2.1 i).headD false) (c := nI + 5) (fun i => by
      rw [← ofBits_hd]
      exact (ins_gives i).hd) h1
  have h3 : Gives θ (.hd .id) (encS eL s) (num s.1) 2 := (Gives.id _).hd
  have h4 := switchF_does h3 (fs := List.ofFn fun c : Fin nC => dispF nI (fun i => .hd (nthF i (.hd (.tl .id))))
    fun v => F (c, v)) (f := dispF nI (fun i => .hd (nthF i (.hd (.tl .id)))) fun v => F (s.1, v)) (by
      rw [List.getElem?_eq_getElem (by simp)]
      simp) h2
  refine (h4.replace ?_).mono ?_
  · rw [stepL, List.map_map]
    rfl
  · have hs := s.1.2
    have : ((s.1 : ℕ) + 1) * (2 + s.1 + 1) ≤ (nC + 1) * (nC + 4) := Nat.mul_le_mul (by omega) (by omega)
    omega
variable (θ) in
def runL (tab : Fin nC → (Fin nI → Bool) → List (Opt nC nO Λ)) (k : ℕ) (s : TSt nC nI nO Λ) :
    List (A × TSt nC nI nO Λ) :=
  foldL (fun (_ : Unit) s => stepL θ tab s) (List.replicate k ()) s
theorem ex_run (tab : Fin nC → (Fin nI → Bool) → List (Opt nC nO Λ)) : ∃ F κ, ∀ (k : ℕ) (s : TSt nC nI nO Λ),
    Does θ F (.cons (num k) (encS eL s)) ((runL θ tab k s).map (Prod.map id (encS eL))) (κ * (k + 1)) := by
  obtain ⟨F, κ, h⟩ := ex_step (θ := θ) eL tab
  refine ⟨foldF (lett (.tl .id) F) (.tl .id) (.hd .id), κ + 60, fun k s => ?_⟩
  have h1 : Gives θ (.hd .id) (.cons (num k) (encS eL s)) (listT ((List.replicate k ()).map fun _ => .nil)) 2 := by
    rw [List.map_replicate, ← num_eq_listT]
    exact (Gives.id _).hd
  have h2 := foldT (θ := θ) (f := fun (_ : Unit) s => stepL θ tab s) (Inv := fun _ _ => True) (d := fun _ => κ + 4)
    (encE := fun _ => .nil) (step := lett (.tl .id) F) (s := .tl .id) (l := .hd .id) (x := .cons (num k) (encS eL s))
    (enc := encS eL) (s₀ := s)
    (Gives.id _).tl h1 (fun x ys s _ _ => ⟨(Does.of_gives (Gives.id _).tl (h s)).mono (by omega), fun _ _ => trivial⟩)
    trivial
  refine h2.mono ?_
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  ring_nf
  omega
theorem mem_foldL_induct {β ε : Type} {f : ε → β → List (A × β)} {Inv : ℕ → β → Prop} {xs : List ε} {s : β} {m : ℕ}
    (h : ∀ x ∈ xs, ∀ s m, Inv m s → ∀ q ∈ f x s, Inv (m + 1) q.2) (hs : Inv m s) :
    ∀ q ∈ foldL f xs s, Inv (m + xs.length) q.2 := by
  induction xs generalizing s m with
  | nil =>
    intro q hq
    rw [foldL, List.mem_singleton] at hq
    subst hq
    exact hs
  | cons x xs ih =>
    intro q hq
    obtain ⟨a, ha, r, hr, hqr⟩ := mem_bindL hq
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x List.mem_cons_self s m hs a ha) r hr
    rw [hqr, List.length_cons]
    convert this using 1
    omega
theorem exists_runL_length (tab : Fin nC → (Fin nI → Bool) → List (Opt nC nO Λ)) : ∃ κ, ∀ (k : ℕ)
    (s : TSt nC nI nO Λ), (∀ j, s.2.2 j = []) → ∀ q ∈ runL θ tab k s, ∀ j, (q.2.2.2 j).length ≤ κ * k := by
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ z : Fin nC × (Fin nI → Bool), ∀ o ∈ tab z.1 z.2, ∀ j, (o.push j).length ≤ κ := by
    refine exists_uniform (fun z k k' h h' o ho j => (h' o ho j).trans h) fun z => ?_
    induction tab z.1 z.2 with
    | nil => exact ⟨0, by simp⟩
    | cons o os ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k', hk'⟩ : ∃ k', ∀ j, (o.push j).length ≤ k' :=
        exists_uniform (fun j k k' h h' => h'.trans h) fun j => ⟨_, le_rfl⟩
      refine ⟨max k k', fun o' ho' j => ?_⟩
      rcases List.mem_cons.1 ho' with rfl | ho'
      · exact (hk' j).trans (le_max_right _ _)
      · exact (hk o' ho' j).trans (le_max_left _ _)
  refine ⟨κ, fun k s hs q hq j => ?_⟩
  have := mem_foldL_induct (f := fun (_ : Unit) s => stepL θ tab s) (xs := List.replicate k ())
    (Inv := fun m s => ∀ j, (s.2.2 j).length ≤ κ * m) (m := 0) (s := s) (fun x _ s m hm q hq j => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
      have h1 := hκ (s.1, fun i => (s.2.1 i).headD false) o ho j
      have h2 := hm j
      show (o.push j ++ s.2.2 j).length ≤ _
      rw [List.length_append, Nat.mul_succ]
      omega) (fun j => by rw [hs j]; simp) q hq j
  simpa using this
end transducer
end Nc.Grp
end

-- Nc.Grp.Seg
section
namespace Nc.Grp
open NS1 NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
def okFlag (f : ℕ) (tk : Bool) : Bool :=
  match f with
  | 0 => !tk
  | 1 => tk
  | _ => true
def segL (sep : List Bool) (f : ℕ) (tk : Bool) (cur : List Bool) (fs : List ℕ) (as : List (List Bool))
    (rest : List (List Bool)) (out : List (List Bool)) : List (List (List Bool)) :=
  (if okFlag f tk then
    match fs with
    | [] => if rest = [] then [cur :: out] else []
    | f' :: fs' => segL sep f' false (sep ++ as.headD []) fs' as.tail rest (cur :: out)
  else []) ++
  match rest with
  | [] => []
  | a :: r => segL sep f true (a ++ cur) fs as r out
termination_by fs.length + rest.length
def segS (f : ℕ) (tk : Bool) (cur : List Bool) (fs : List ℕ) (as rest out : List (List Bool)) : Tree :=
  .cons (num f) (.cons (bit tk) (.cons (ofBits cur) (.cons (listT (fs.map num)) (.cons (listT (as.map ofBits))
    (.cons (listT (rest.map ofBits)) (listT (out.map ofBits)))))))
def sgF : Fm := .hd (.tl .id)
def sgTk : Fm := .hd (.tl (.tl .id))
def sgCur : Fm := .hd (.tl (.tl (.tl .id)))
def sgFs : Fm := .hd (.tl (.tl (.tl (.tl .id))))
def sgAs : Fm := .hd (.tl (.tl (.tl (.tl (.tl .id)))))
def sgRest : Fm := .hd (.tl (.tl (.tl (.tl (.tl (.tl .id))))))
def sgOut : Fm := .tl (.tl (.tl (.tl (.tl (.tl (.tl .id))))))
theorem appB_gives {a b : Fm} {x : Tree} {ca cb : ℕ} {v w : List Bool} (ha : Gives θ a x (ofBits v) ca)
    (hb : Gives θ b x (ofBits w) cb) : Gives θ (appF a b) x (ofBits (v ++ w)) (ca + cb + v.length * 62 + 41) := by
  rw [← listT_ofBits] at ha hb ⊢
  have := appF_gives ha hb
  rw [← List.map_append, List.length_map] at this
  exact this
def segNext (sep : List Bool) : Fm := .cons (.hd .id) (.cons (.hd sgFs) (.cons (.quote .nil)
  (.cons (appF (.quote (ofBits sep)) (.hd sgAs)) (.cons (.tl sgFs) (.cons (.tl sgAs) (.cons sgRest
  (.cons sgCur sgOut)))))))
def segTake : Fm := .cons (.hd .id) (.cons sgF (.cons (.quote one) (.cons (appF (.hd sgRest) sgCur)
  (.cons sgFs (.cons sgAs (.cons (.tl sgRest) sgOut))))))
def segClose (sep : List Bool) : Fm := .ite sgFs (.run (.hd .id) (segNext sep)) (.ite sgRest .fail (.cons sgCur sgOut))
def segB (sep : List Bool) : Fm := .ite .guess
  (.ite sgF (.ite (.tl sgF) (segClose sep) (.ite sgTk (segClose sep) .fail)) (.ite sgTk .fail (segClose sep)))
  (.ite sgRest (.run (.hd .id) segTake) .fail)
section parts
variable {p : Tree} {f : ℕ} {tk : Bool} {cur : List Bool} {fs : List ℕ} {as rest out : List (List Bool)}
theorem sgF_gives : Gives θ sgF (.cons p (segS f tk cur fs as rest out)) (num f) 3 := (Gives.id _).tl.hd
theorem sgTk_gives : Gives θ sgTk (.cons p (segS f tk cur fs as rest out)) (bit tk) 4 := (Gives.id _).tl.tl.hd
theorem sgCur_gives : Gives θ sgCur (.cons p (segS f tk cur fs as rest out)) (ofBits cur) 5 :=
  (Gives.id _).tl.tl.tl.hd
theorem sgFs_gives : Gives θ sgFs (.cons p (segS f tk cur fs as rest out)) (listT (fs.map num)) 6 :=
  (Gives.id _).tl.tl.tl.tl.hd
theorem sgAs_gives : Gives θ sgAs (.cons p (segS f tk cur fs as rest out)) (listT (as.map ofBits)) 7 :=
  (Gives.id _).tl.tl.tl.tl.tl.hd
theorem sgRest_gives : Gives θ sgRest (.cons p (segS f tk cur fs as rest out)) (listT (rest.map ofBits)) 8 :=
  (Gives.id _).tl.tl.tl.tl.tl.tl.hd
theorem sgOut_gives : Gives θ sgOut (.cons p (segS f tk cur fs as rest out)) (listT (out.map ofBits)) 8 :=
  (Gives.id _).tl.tl.tl.tl.tl.tl.tl
end parts
theorem listB_hd (l : List (List Bool)) : (listT (l.map ofBits)).hd = ofBits (l.headD []) := by cases l <;> rfl
theorem listB_tl (l : List (List Bool)) : (listT (l.map ofBits)).tl = listT (l.tail.map ofBits) := by cases l <;> rfl
abbrev encL (l : List (List (List Bool))) : List (A × Tree) := l.map fun l => ((1 : A), listT (l.map ofBits))
def closeL (sep cur : List Bool) (fs : List ℕ) (as rest out : List (List Bool)) : List (List (List Bool)) :=
  match fs with
  | [] => if rest = [] then [cur :: out] else []
  | f' :: fs' => segL sep f' false (sep ++ as.headD []) fs' as.tail rest (cur :: out)
def takeL (sep : List Bool) (f : ℕ) (cur : List Bool) (fs : List ℕ) (as rest out : List (List Bool)) :
    List (List (List Bool)) :=
  match rest with
  | [] => []
  | a :: r => segL sep f true (a ++ cur) fs as r out
theorem segL_eq (sep : List Bool) (f : ℕ) (tk : Bool) (cur : List Bool) (fs : List ℕ) (as rest out : List (List Bool)) :
    segL sep f tk cur fs as rest out =
      (if okFlag f tk then closeL sep cur fs as rest out else []) ++ takeL sep f cur fs as rest out := by
  rw [segL.eq_def]
  cases fs <;> cases rest <;> rfl
section step
variable {sep : List Bool} {c d f : ℕ} {tk : Bool} {cur : List Bool} {fs : List ℕ} {as rest out : List (List Bool)}
theorem segClose_does (hsep : sep.length ≤ c) (h1 : ∀ f' fs', fs = f' :: fs' → Does θ (segB sep)
      (.cons (segB sep).code (segS f' false (sep ++ as.headD []) fs' as.tail rest (cur :: out)))
      (encL (segL sep f' false (sep ++ as.headD []) fs' as.tail rest (cur :: out))) d) :
    Does θ (segClose sep) (.cons (segB sep).code (segS f tk cur fs as rest out))
      (encL (closeL sep cur fs as rest out)) (d + 62 * c + 200) := by
  cases fs with
  | nil =>
    cases rest with
    | nil =>
      have e : Gives θ (.cons sgCur sgOut) (.cons (segB sep).code (segS f tk cur [] as [] out))
          (listT ((cur :: out).map ofBits)) 20 := (Gives.cons sgCur_gives sgOut_gives).mono (by omega)
      exact (Does.ite_false sgFs_gives (Does.ite_false sgRest_gives e)).mono (by omega)
    | cons a r =>
      have hne : listT ((a :: r).map ofBits) ≠ .nil := by simp [listT]
      exact (Does.ite_false sgFs_gives (Does.ite_true sgRest_gives hne
        (Does.fail (.cons (segB sep).code (segS f tk cur [] as (a :: r) out))))).mono (by omega)
  | cons f' fs' =>
    have e1 : Gives θ (appF (.quote (ofBits sep)) (.hd sgAs)) (.cons (segB sep).code (segS f tk cur (f' :: fs') as rest out))
        (ofBits (sep ++ as.headD [])) (1 + 8 + sep.length * 62 + 41) := by
      refine appB_gives (Gives.quote _ _) ?_
      rw [← listB_hd]
      exact sgAs_gives.hd
    have e2 : Gives θ (segNext sep) (.cons (segB sep).code (segS f tk cur (f' :: fs') as rest out))
        (.cons (segB sep).code (segS f' false (sep ++ as.headD []) fs' as.tail rest (cur :: out)))
        (62 * c + 150) := by
      have eA : Gives θ (.tl sgAs) (.cons (segB sep).code (segS f tk cur (f' :: fs') as rest out))
          (listT (as.tail.map ofBits)) 8 := by
        rw [← listB_tl]
        exact sgAs_gives.tl
      exact (Gives.cons (Gives.id _).hd (Gives.cons sgFs_gives.hd (Gives.cons (Gives.quote _ _) (Gives.cons e1
        (Gives.cons sgFs_gives.tl (Gives.cons eA (Gives.cons sgRest_gives
          (Gives.cons sgCur_gives sgOut_gives)))))))).mono (by omega)
    have e3 := Does.run (Gives.id (θ := θ) (.cons (segB sep).code (segS f tk cur (f' :: fs') as rest out))).hd e2
      (show Does θ (Fm.ofTree (segB sep).code) _ _ _ by rw [Fm.ofTree_code]; exact h1 f' fs' rfl)
    have hne : listT ((f' :: fs').map num) ≠ .nil := by simp [listT]
    exact (Does.ite_true sgFs_gives hne e3).mono (by omega)
theorem segTake_does (hc : ∀ a ∈ rest, a.length ≤ c) (h2 : ∀ a r, rest = a :: r → Does θ (segB sep)
      (.cons (segB sep).code (segS f true (a ++ cur) fs as r out)) (encL (segL sep f true (a ++ cur) fs as r out)) d) :
    Does θ (.ite sgRest (.run (.hd .id) segTake) .fail) (.cons (segB sep).code (segS f tk cur fs as rest out))
      (encL (takeL sep f cur fs as rest out)) (d + 62 * c + 200) := by
  cases rest with
  | nil =>
    exact (Does.ite_false sgRest_gives (Does.fail (.cons (segB sep).code (segS f tk cur fs as [] out)))).mono (by omega)
  | cons a r =>
    have ha := hc a List.mem_cons_self
    have e1 : Gives θ (appF (.hd sgRest) sgCur) (.cons (segB sep).code (segS f tk cur fs as (a :: r) out))
        (ofBits (a ++ cur)) (9 + 5 + a.length * 62 + 41) := appB_gives sgRest_gives.hd sgCur_gives
    have e2 : Gives θ segTake (.cons (segB sep).code (segS f tk cur fs as (a :: r) out))
        (.cons (segB sep).code (segS f true (a ++ cur) fs as r out)) (62 * c + 150) := by
      refine (Gives.cons (Gives.id _).hd (Gives.cons sgF_gives (Gives.cons (Gives.quote _ _) (Gives.cons e1
        (Gives.cons sgFs_gives (Gives.cons sgAs_gives (Gives.cons sgRest_gives.tl sgOut_gives))))))).mono ?_
      omega
    have e3 := Does.run (Gives.id (θ := θ) (.cons (segB sep).code (segS f tk cur fs as (a :: r) out))).hd e2
      (show Does θ (Fm.ofTree (segB sep).code) _ _ _ by rw [Fm.ofTree_code]; exact h2 a r rfl)
    have hne : listT ((a :: r).map ofBits) ≠ .nil := by simp [listT]
    exact (Does.ite_true sgRest_gives hne e3).mono (by omega)
theorem seg_step (hsep : sep.length ≤ c) (hc : ∀ a ∈ rest, a.length ≤ c)
    (h1 : ∀ f' fs', fs = f' :: fs' → Does θ (segB sep)
      (.cons (segB sep).code (segS f' false (sep ++ as.headD []) fs' as.tail rest (cur :: out)))
      (encL (segL sep f' false (sep ++ as.headD []) fs' as.tail rest (cur :: out))) d)
    (h2 : ∀ a r, rest = a :: r → Does θ (segB sep)
      (.cons (segB sep).code (segS f true (a ++ cur) fs as r out)) (encL (segL sep f true (a ++ cur) fs as r out)) d) :
    Does θ (segB sep) (.cons (segB sep).code (segS f tk cur fs as rest out))
      (encL (segL sep f tk cur fs as rest out)) (d + (62 * c + 300)) := by
  have hcl := segClose_does (f := f) (tk := tk) hsep h1
  have htk := segTake_does (tk := tk) hc h2
  have hok : Does θ (.ite sgF (.ite (.tl sgF) (segClose sep) (.ite sgTk (segClose sep) .fail))
      (.ite sgTk .fail (segClose sep))) (.cons (segB sep).code (segS f tk cur fs as rest out))
      (encL (if okFlag f tk then closeL sep cur fs as rest out else [])) (d + 62 * c + 200 + 30) := by
    have hfail : Does θ .fail (.cons (segB sep).code (segS f tk cur fs as rest out)) (encL (A := A) []) 0 := Does.fail _
    match f, tk with
    | 0, false => exact (Does.ite_false sgF_gives (Does.ite_false sgTk_gives hcl)).mono (by omega)
    | 0, true => exact (Does.ite_false sgF_gives (Does.ite_true sgTk_gives (by simp [bit, one]) hfail)).mono (by omega)
    | 1, false => exact (Does.ite_true sgF_gives (by simp [num]) (Does.ite_false sgF_gives.tl
        (Does.ite_false sgTk_gives hfail))).mono (by omega)
    | 1, true => exact (Does.ite_true sgF_gives (by simp [num]) (Does.ite_false sgF_gives.tl
        (Does.ite_true sgTk_gives (by simp [bit, one]) hcl))).mono (by omega)
    | f + 2, tk =>
      have h2 : num (f + 2) ≠ .nil := by simp [num]
      have h3 : (num (f + 2)).tl ≠ .nil := by simp [num]
      rw [if_pos (show okFlag (f + 2) tk = true from rfl)]
      exact (Does.ite_true (H := .ite sgTk .fail (segClose sep)) sgF_gives h2 (Does.ite_true
        (H := .ite sgTk (segClose sep) .fail) sgF_gives.tl h3 hcl)).mono (by omega)
  refine ((Does.either hok htk).replace ?_).mono (by omega)
  rw [segL_eq]
  simp
end step
theorem segB_does (sep : List Bool) (c : ℕ) (hsep : sep.length ≤ c) (m : ℕ) (f : ℕ) (tk : Bool) (cur : List Bool)
    (fs : List ℕ) (as rest out : List (List Bool)) (hm : fs.length + rest.length ≤ m) (hc : ∀ a ∈ rest, a.length ≤ c) :
    Does θ (segB sep) (.cons (segB sep).code (segS f tk cur fs as rest out))
      (encL (segL sep f tk cur fs as rest out)) ((62 * c + 300) * (m + 1)) := by
  induction m generalizing f tk cur fs as rest out with
  | zero =>
    refine (seg_step (d := 0) hsep hc (fun f' fs' h => ?_) fun a r h => ?_).mono (by omega)
    · subst h
      simp at hm
    · subst h
      simp at hm
  | succ m ih =>
    refine (seg_step (d := (62 * c + 300) * (m + 1)) hsep hc (fun f' fs' h => ?_) fun a r h => ?_).mono
      (le_of_eq (by ring))
    · subst h
      exact ih f' false _ fs' as.tail rest (cur :: out) (by simp only [List.length_cons] at hm; omega) hc
    · subst h
      exact ih f true _ fs as r out (by simp only [List.length_cons] at hm; omega) fun b hb =>
        hc b (List.mem_cons_of_mem _ hb)
def segRow (sep : List Bool) (fl : List ℕ) (accs l : List (List Bool)) : List (List (List Bool)) :=
  match fl with
  | [] => []
  | f :: fs => segL sep f false (sep ++ accs.headD []) fs accs.tail l []
end Nc.Grp
end

-- Nc.Grp.SegSum
section
namespace Nc.Grp
open Finset
theorem segL_eq' (sep : List Bool) (f : ℕ) (tk : Bool) (cur : List Bool) (fs : List ℕ) (as rest out : List (List Bool)) :
    segL sep f tk cur fs as rest out =
      (if okFlag f tk then closeL sep cur fs as rest out else []) ++
      match rest with
      | [] => []
      | a :: r => segL sep f true (a ++ cur) fs as r out := by
  rw [segL.eq_def]
  cases fs <;> cases rest <;> rfl
variable {A : Type} [CommRing A]
theorem sum_segL (sep : List Bool) (f : ℕ) (tk : Bool) (cur : List Bool) (fs : List ℕ) (as rest out : List (List Bool))
    (G : List (List Bool) → A) : ((segL sep f tk cur fs as rest out).map G).sum =
      ∑ j ∈ range (rest.length + 1), if okFlag f (tk || decide (0 < j)) then
        ((closeL sep ((rest.take j).reverse.flatten ++ cur) fs as (rest.drop j) out).map G).sum else 0 := by
  induction rest generalizing tk cur with
  | nil =>
    rw [segL_eq']
    simp only [List.append_nil, List.length_nil, zero_add, range_one, sum_singleton, lt_self_iff_false,
      decide_false, Bool.or_false, List.take_nil, List.reverse_nil, List.flatten_nil, List.nil_append, List.drop_nil]
    split_ifs <;> simp
  | cons a r ih =>
    rw [segL_eq', List.map_append, List.sum_append, sum_range_succ']
    simp only [ih, List.length_cons, lt_self_iff_false, decide_false, Bool.or_false, List.take_zero,
      List.reverse_nil, List.flatten_nil, List.nil_append, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
      List.reverse_cons, List.flatten_append, List.flatten_cons, List.append_nil, List.append_assoc, Bool.true_or,
      Nat.zero_lt_succ, decide_true, Bool.or_true]
    rw [add_comm]
    congr 1
    split_ifs <;> simp
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
theorem cat_snoc {m : ℕ} (X : Fin m → List Γ) (y : List Γ) :
    cat (Fin.snoc X y : Fin (m + 1) → List Γ) = cat X ++ y := by
  simp only [cat, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]
theorem sum_cut {m : ℕ} (T : ℕ) (l : List Γ) (hT : l.length ≤ T) (p : Fin (m + 1) → List Γ → Prop)
    [∀ b, DecidablePred (p b)] (H : (Fin (m + 1) → List Γ) → A) :
    ∑ X ∈ (Fintype.piFinset fun _ : Fin (m + 1) => wordsLe Γ T).filter (fun X => cat X = l ∧ ∀ b, p b (X b)), H X =
      ∑ j ∈ range (l.length + 1), if p (Fin.last m) (l.drop (l.length - j)) then
        ∑ X ∈ (Fintype.piFinset fun _ : Fin m => wordsLe Γ T).filter
          (fun X => cat X = l.take (l.length - j) ∧ ∀ b, p b.castSucc (X b)),
          H (Fin.snoc X (l.drop (l.length - j))) else 0 := by
  have hinit : ∀ X : Fin (m + 1) → List Γ, cat X = cat (Fin.init X) ++ X (Fin.last m) := by
    intro X
    conv_lhs => rw [← Fin.snoc_init_self X]
    rw [cat_snoc]
  have hdrop : ∀ X : Fin (m + 1) → List Γ, cat X = l →
      cat (Fin.init X) = l.take (l.length - (X (Fin.last m)).length) ∧
      X (Fin.last m) = l.drop (l.length - (X (Fin.last m)).length) := by
    intro X hX
    rw [hinit] at hX
    have h1 : l.length = (cat (Fin.init X)).length + (X (Fin.last m)).length := by rw [← hX, List.length_append]
    have h2 : l.length - (X (Fin.last m)).length = (cat (Fin.init X)).length := by omega
    rw [h2, ← hX]
    simp
  rw [← sum_fiberwise_of_maps_to (s := (Fintype.piFinset fun _ : Fin (m + 1) => wordsLe Γ T).filter
    (fun X => cat X = l ∧ ∀ b, p b (X b))) (t := range (l.length + 1)) (g := fun X => (X (Fin.last m)).length)]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    split_ifs with hp
    · refine sum_nbij' (i := fun X => Fin.init X) (j := fun X => Fin.snoc X (l.drop (l.length - j))) ?_ ?_ ?_ ?_ ?_
      · intro X hX
        simp only [mem_filter, Fintype.mem_piFinset] at hX ⊢
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hX
        refine ⟨fun b => h1 _, ?_, fun b => h3 _⟩
        rw [← h4]
        exact (hdrop X h2).1
      · intro X hX
        simp only [mem_filter, Fintype.mem_piFinset] at hX ⊢
        obtain ⟨h1, h2, h3⟩ := hX
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro b
          refine Fin.lastCases ?_ (fun b => ?_) b
          · rw [Fin.snoc_last, mem_wordsLe, List.length_drop]
            omega
          · rw [Fin.snoc_castSucc]
            exact h1 b
        · rw [cat_snoc, h2, List.take_append_drop]
        · intro b
          refine Fin.lastCases ?_ (fun b => ?_) b
          · rw [Fin.snoc_last]
            exact hp
          · rw [Fin.snoc_castSucc]
            exact h3 b
        · rw [Fin.snoc_last, List.length_drop]
          omega
      · intro X hX
        simp only [mem_filter] at hX
        obtain ⟨⟨-, h2, -⟩, h4⟩ := hX
        have := (hdrop X h2).2
        rw [h4] at this
        rw [← this, Fin.snoc_init_self]
      · intro X _
        exact Fin.init_snoc _ _
      · intro X hX
        simp only [mem_filter] at hX
        obtain ⟨⟨-, h2, -⟩, h4⟩ := hX
        have := (hdrop X h2).2
        rw [h4] at this
        rw [← this, Fin.snoc_init_self]
    · refine sum_eq_zero fun X hX => ?_
      simp only [mem_filter] at hX
      obtain ⟨⟨-, h2, h3⟩, h4⟩ := hX
      exfalso
      apply hp
      have := (hdrop X h2).2
      rw [h4] at this
      rw [← this]
      exact h3 _
  · intro X hX
    simp only [mem_filter] at hX
    rw [mem_range, ← hX.2.1, hinit, List.length_append]
    omega
theorem drop_rev (bits : Γ → List Bool) (l : List Γ) (j : ℕ) :
    (l.map bits).reverse.drop j = ((l.take (l.length - j)).map bits).reverse := by
  rw [List.drop_reverse, List.length_map, List.map_take]
theorem take_rev (bits : Γ → List Bool) (l : List Γ) (j : ℕ) :
    ((l.map bits).reverse.take j).reverse.flatten = (l.drop (l.length - j)).flatMap bits := by
  rw [List.take_reverse, List.length_map, List.reverse_reverse, ← List.map_drop, List.flatMap_def]
theorem ofFn_rev {α : Type} {m : ℕ} (f : Fin (m + 1) → α) :
    (List.ofFn f).reverse = f (Fin.last m) :: (List.ofFn fun b => f b.castSucc).reverse := by
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  rfl
theorem sum_segL_start (sep : List Bool) (bits : Γ → List Bool) (T : ℕ) {m : ℕ} (fl : Fin (m + 1) → ℕ)
    (acc : Fin (m + 1) → List Bool) (l : List Γ) (hT : l.length ≤ T) (out : List (List Bool))
    (G : List (List Bool) → A) :
    ((segL sep (fl (Fin.last m)) false (sep ++ acc (Fin.last m)) (List.ofFn fun b => fl b.castSucc).reverse
      (List.ofFn fun b => acc b.castSucc).reverse (l.map bits).reverse out).map G).sum =
    ∑ X ∈ (Fintype.piFinset fun _ : Fin (m + 1) => wordsLe Γ T).filter
      (fun X => cat X = l ∧ ∀ b, okFlag (fl b) (decide (X b ≠ [])) = true),
      G ((List.ofFn fun b => (X b).flatMap bits ++ (sep ++ acc b)) ++ out) := by
  induction m generalizing l out with
  | zero =>
    rw [sum_segL, sum_cut T l hT (fun b x => okFlag (fl b) (decide (x ≠ [])) = true), List.length_reverse,
      List.length_map]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have e1 : decide (l.drop (l.length - j) ≠ []) = decide (0 < j) := by
      apply decide_eq_decide.2
      rw [← List.length_pos_iff, List.length_drop]
      omega
    simp only [Bool.false_or, e1]
    refine if_congr Iff.rfl ?_ rfl
    rw [take_rev, drop_rev]
    simp only [List.ofFn_zero, List.reverse_nil, closeL]
    have e2 : ∀ X : Fin 0 → List Γ, cat X = [] := fun X => by simp [cat]
    by_cases h : l.take (l.length - j) = []
    · rw [if_pos (by rw [h]; rfl), Finset.sum_eq_single (fun b : Fin 0 => b.elim0)]
      · have e3 : ∀ (X : Fin 0 → List Γ) (y : List Γ), (Fin.snoc X y : Fin 1 → List Γ) 0 = y :=
          fun X y => Fin.snoc_last (α := fun _ => List Γ) y X
        simp [List.ofFn_succ, e3]
      · intro X _ hX
        exact absurd (Subsingleton.elim _ _) hX
      · intro hX
        exfalso
        apply hX
        rw [mem_filter, Fintype.mem_piFinset]
        exact ⟨fun b => b.elim0, by rw [e2, h], fun b => b.elim0⟩
    · rw [if_neg (by simpa using h), Finset.sum_eq_zero]
      · rfl
      · intro X hX
        simp only [mem_filter, e2] at hX
        exact absurd hX.2.1.symm h
  | succ m ih =>
    rw [sum_segL, sum_cut T l hT (fun b x => okFlag (fl b) (decide (x ≠ [])) = true), List.length_reverse,
      List.length_map]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have e1 : decide (l.drop (l.length - j) ≠ []) = decide (0 < j) := by
      apply decide_eq_decide.2
      rw [← List.length_pos_iff, List.length_drop]
      omega
    simp only [Bool.false_or, e1]
    refine if_congr Iff.rfl ?_ rfl
    rw [take_rev, drop_rev, ofFn_rev, ofFn_rev, closeL]
    have h := ih (fun b => fl b.castSucc) (fun b => acc b.castSucc) (l.take (l.length - j))
      ((List.length_take_le _ _).trans ((Nat.sub_le _ _).trans hT))
      (((l.drop (l.length - j)).flatMap bits ++ (sep ++ acc (Fin.last (m + 1)))) :: out)
    simp only [List.headD_cons, List.tail_cons]
    rw [h]
    refine sum_congr rfl fun X _ => ?_
    rw [List.ofFn_succ' (n := m + 1)]
    simp
theorem sum_segRow' (sep : List Bool) {m : ℕ} (hm : 0 < m) (fl : Fin m → ℕ) (acc : Fin m → List Bool)
    (bits : Γ → List Bool) (T : ℕ) (l : List Γ) (hT : l.length ≤ T) (G : List (List Bool) → A) :
    ((segRow sep (List.ofFn fl).reverse (List.ofFn acc).reverse (l.map bits).reverse).map G).sum =
    ∑ X ∈ (Fintype.piFinset fun _ : Fin m => wordsLe Γ T).filter
      (fun X => cat X = l ∧ ∀ b, okFlag (fl b) (decide (X b ≠ [])) = true),
      G (List.ofFn fun b => (X b).flatMap bits ++ (sep ++ acc b)) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := sum_segL_start sep bits T fl acc l hT [] G
  rw [ofFn_rev, ofFn_rev, segRow]
  simpa only [List.headD_cons, List.tail_cons, List.append_nil] using h
end Nc.Grp
end

-- Nc.Grp.PutDef
section
namespace Nc.Grp
open NS1 NS1.Tree
def padTake (ub : ℕ) (r : List Bool) : List Bool := r.take ub ++ List.replicate (ub - r.length) false
def putL (ub : ℕ) : List (List Bool) → List Bool → Tree → List Tree
  | [], r, t => if r = [] then [t] else []
  | k :: ks, r, t => if r = [] then [] else putL ub ks (r.drop ub) (tset k (ofBits (padTake ub r)) t)
def putAll : List (List Bool) → (ℕ → List Bool) → Tree → Tree
  | [], _, t => t
  | k :: ks, u, t => putAll ks (fun i => u (i + 1)) (tset k (ofBits (u 0)) t)
def putsL (ub : ℕ) : List (List (List Bool)) → List (List Bool) → Tree → List Tree
  | [], _, t => [t]
  | ks :: kss, strs, t => (putL ub ks (strs.headD []) t).flatMap (putsL ub kss strs.tail)
end Nc.Grp
end

-- Nc.Grp.Put
section
namespace Nc.Grp
open NS1 NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
abbrev encT (l : List Tree) : List (A × Tree) := l.map fun t => ((1 : A), t)
theorem reverse_gives {l : Fm} {x : Tree} {c : ℕ} {w : List Bool} (h : Gives θ l x (ofBits w) c) (v : List Bool) :
    Gives θ (foldF .id (.quote (ofBits v)) l) x (ofBits (w.reverse ++ v)) (c + w.length * 31 + 21) := by
  rw [← listT_ofBits w] at h
  have := rev_gives (Gives.quote (θ := θ) (listT (v.map bit)) x) h
  rw [← List.map_reverse, ← List.map_append, List.length_map, listT_ofBits, listT_ofBits] at this
  exact this.mono (by omega)
def unitStep : Fm := .cons (.tl (.hd (.tl .id))) (.cons (.hd (.hd (.tl .id))) (.tl (.tl .id)))
theorem replicate_append_cons (n : ℕ) (acc : List Bool) :
    List.replicate n false ++ false :: acc = false :: (List.replicate n false ++ acc) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]
theorem foldl_unit (ub : ℕ) (r acc : List Bool) :
    (List.replicate ub ()).foldl (fun (s : List Bool × List Bool) _ => (s.1.tail, s.1.headD false :: s.2)) (r, acc) =
      (r.drop ub, (padTake ub r).reverse ++ acc) := by
  induction ub generalizing r acc with
  | zero => simp [padTake]
  | succ ub ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    cases r with
    | nil => simp [padTake, List.replicate_succ, replicate_append_cons]
    | cons b r => simp [padTake]
theorem unit_gives {s y : Fm} {x : Tree} {cs cy ub : ℕ} {r : List Bool} (hs : Gives θ s x (ofBits r) cs)
    (hy : Gives θ y x (num ub) cy) :
    Gives θ (foldF unitStep (.cons s (.quote .nil)) y) x (.cons (ofBits (r.drop ub)) (ofBits (padTake ub r).reverse))
      (cs + cy + ub * 50 + 40) := by
  have h0 : Gives θ (.cons s (.quote .nil)) x (.cons (ofBits r) (ofBits [])) (cs + 1 + 1) :=
    Gives.cons hs (Gives.quote _ _)
  have hy' : Gives θ y x (listT ((List.replicate ub ()).map fun _ => .nil)) cy := by
    rw [List.map_replicate, ← num_eq_listT]
    exact hy
  have := foldTG (θ := θ) (encE := fun _ : Unit => (.nil : Tree))
    (enc := fun s : List Bool × List Bool => .cons (ofBits s.1) (ofBits s.2)) (s₀ := (r, []))
    (g := fun _ s => (s.1.tail, s.1.headD false :: s.2)) (Inv := fun _ _ => True) (d := fun _ => 20)
    (step := unitStep) h0 hy' (fun _ _ s _ _ => ⟨by
      have h1 : Gives θ (.tl (.hd (.tl .id))) (.cons .nil (.cons (ofBits s.1) (ofBits s.2))) (ofBits s.1.tail) 4 := by
        rw [← ofBits_tl]
        exact (Gives.id _).tl.hd.tl
      have h2 : Gives θ (.hd (.hd (.tl .id))) (.cons .nil (.cons (ofBits s.1) (ofBits s.2))) (bit (s.1.headD false)) 4 := by
        rw [← ofBits_hd]
        exact (Gives.id _).tl.hd.hd
      exact (Gives.cons h1 (Gives.cons h2 (Gives.id _).tl.tl)).mono (by omega), trivial⟩) trivial
  rw [foldl_unit, List.append_nil] at this
  refine this.mono ?_
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  omega
def putStep : Fm := .ite (.hd (.tl (.tl .id)))
  (lett (.cons .id (foldF unitStep (.cons (.hd (.tl (.tl .id))) (.quote .nil)) (.hd (.tl .id))))
    (.cons (.hd (.tl (.hd .id))) (.cons (.hd (.tl .id))
      (setF (.hd (.hd .id)) (foldF .id (.quote (ofBits [])) (.tl (.tl .id))) (.tl (.tl (.tl (.hd .id))))))))
  .fail
variable (A) in
def putOne (ub : ℕ) (k : List Bool) (s : List Bool × Tree) : List (A × (List Bool × Tree)) :=
  if s.1 = [] then [] else [(1, (s.1.drop ub, tset k (ofBits (padTake ub s.1)) s.2))]
theorem length_padTake (ub : ℕ) (r : List Bool) : (padTake ub r).length = ub := by
  simp only [padTake, List.length_append, List.length_take, List.length_replicate]
  omega
theorem len_ofBits (w : List Bool) : (ofBits w).len = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ofBits, len, ih]
theorem putStep_does (ub : ℕ) (k : List Bool) (s : List Bool × Tree) :
    Does θ putStep (.cons (ofBits k) (.cons (num ub) (.cons (ofBits s.1) s.2)))
      ((putOne A ub k s).map (Prod.map id fun s => .cons (num ub) (.cons (ofBits s.1) s.2)))
      (ub * 90 + k.length * 60 + 300) := by
  obtain ⟨r, t⟩ := s
  cases r with
  | nil =>
    refine (Does.ite_false (Gives.id _).tl.tl.hd ?_).mono (c := 4 + 0 + 1) (by omega)
    simpa [putOne] using Does.fail (θ := θ) (.cons (ofBits k) (.cons (num ub) (.cons (ofBits []) t)))
  | cons b r =>
    have h1 := unit_gives (θ := θ) (x := .cons (ofBits k) (.cons (num ub) (.cons (ofBits (b :: r)) t))) (r := b :: r)
      (s := .hd (.tl (.tl .id))) (y := .hd (.tl .id)) (Gives.id _).tl.tl.hd (Gives.id _).tl.hd
    have h2 := reverse_gives (θ := θ) (x := .cons (.cons (ofBits k) (.cons (num ub) (.cons (ofBits (b :: r)) t)))
      (.cons (ofBits ((b :: r).drop ub)) (ofBits (padTake ub (b :: r)).reverse))) (l := .tl (.tl .id))
      (w := (padTake ub (b :: r)).reverse) (Gives.id _).tl.tl []
    rw [List.reverse_reverse, List.append_nil] at h2
    have h3 := setF_gives (θ := θ) (x := .cons (.cons (ofBits k) (.cons (num ub) (.cons (ofBits (b :: r)) t)))
      (.cons (ofBits ((b :: r).drop ub)) (ofBits (padTake ub (b :: r)).reverse))) (pf := .hd (.hd .id))
      (tf := .tl (.tl (.tl (.hd .id)))) (p := ofBits k) (t := t) (Gives.id _).hd.hd h2 (Gives.id _).hd.tl.tl.tl
    rw [path_ofBits] at h3
    have h4 := Gives.letk h1 (Gives.cons (Gives.id _).hd.tl.hd (Gives.cons (Gives.id _).tl.hd h3))
    refine (Does.ite_true (Gives.id _).tl.tl.hd (by simp [ofBits]) h4).mono ?_
    rw [List.length_reverse, length_padTake, len_ofBits]
    omega
def putF : Fm := lett (foldF putStep (.cons (.hd .id) (.tl (.tl .id))) (.hd (.tl .id)))
  (.ite (.hd (.tl .id)) .fail (.tl (.tl .id)))
theorem bind_putOne (ub : ℕ) (keys : List (List Bool)) (r : List Bool) (t : Tree) :
    bindL (foldL (putOne A ub) keys (r, t)) (fun s => if s.1 = [] then [((1 : A), s.2)] else []) =
      encT (putL ub keys r t) := by
  induction keys generalizing r t with
  | nil =>
    rw [foldL, bindL_single, putL]
    by_cases h : r = [] <;> simp [h]
  | cons k ks ih =>
    rw [foldL, putOne, putL]
    by_cases h : r = []
    · simp [h, bindL]
    · simp only [h, if_false]
      rw [bindL_single]
      exact ih _ _
theorem putF_does (ub : ℕ) (keys : List (List Bool)) (r : List Bool) (t : Tree) :
    Does θ putF (.cons (num ub) (.cons (listT (keys.map ofBits)) (.cons (ofBits r) t)))
      (encT (putL ub keys r t)) ((keys.map fun k => ub * 90 + k.length * 60 + 330).sum + 100) := by
  have h1 := foldT (θ := θ) (A := A) (encE := ofBits) (xs := keys)
    (enc := fun s : List Bool × Tree => .cons (num ub) (.cons (ofBits s.1) s.2)) (s₀ := (r, t)) (f := putOne A ub)
    (Inv := fun _ _ => True) (d := fun k => ub * 90 + k.length * 60 + 300) (step := putStep)
    (s := .cons (.hd .id) (.tl (.tl .id))) (l := .hd (.tl .id))
    (x := .cons (num ub) (.cons (listT (keys.map ofBits)) (.cons (ofBits r) t)))
    (Gives.cons (Gives.id _).hd (Gives.id _).tl.tl) (Gives.id _).tl.hd
    (fun k _ s _ _ => ⟨putStep_does ub k s, fun _ _ => trivial⟩) trivial
  have h2 := Does.lettT (G := .ite (.hd (.tl .id)) .fail (.tl (.tl .id)))
    (f := fun s => if s.1 = [] then [((1 : A), s.2)] else []) (d := 20) h1 (by
      rintro ⟨a, r, t⟩ -
      cases r with
      | nil => exact (Does.ite_false (Gives.id _).tl.hd (Gives.id _).tl.tl).mono (by omega)
      | cons b r => exact (Does.ite_true (Gives.id _).tl.hd (by simp [ofBits]) (Does.fail _)).mono (by omega))
  rw [bind_putOne] at h2
  refine h2.mono ?_
  have e : (keys.map fun k => ub * 90 + k.length * 60 + 300 + 30) = keys.map fun k => ub * 90 + k.length * 60 + 330 :=
    List.map_congr_left fun k _ => by omega
  rw [e]
  omega
def putsStep : Fm := .cons (.hd (.tl .id)) (.cons (.tl (.hd (.tl (.tl .id))))
  (lett (.cons (.hd (.tl .id)) (.cons (.hd .id) (.cons (.hd (.hd (.tl (.tl .id)))) (.tl (.tl (.tl .id)))))) putF))
def putsF : Fm := lett (foldF putsStep (.cons (.hd .id) (.tl (.tl .id))) (.hd (.tl .id))) (.tl (.tl .id))
theorem bind_puts (ub : ℕ) (kss : List (List (List Bool))) (strs : List (List Bool)) (t : Tree) :
    bindL (foldL (fun ks (s : List (List Bool) × Tree) => (putL ub ks (s.1.headD []) s.2).map fun t =>
      ((1 : A), (s.1.tail, t))) kss (strs, t)) (fun s => [((1 : A), s.2)]) = encT (putsL ub kss strs t) := by
  induction kss generalizing strs t with
  | nil => rw [foldL, bindL_single, putsL]; rfl
  | cons ks kss ih =>
    rw [foldL, putsL, bindL_assoc, bindL_pure]
    show _ = List.map _ (List.flatMap _ _)
    rw [List.map_flatMap]
    exact List.flatMap_congr fun t _ => ih _ _
theorem putsF_does (ub : ℕ) (kss : List (List (List Bool))) (strs : List (List Bool)) (t : Tree) :
    Does θ putsF (.cons (num ub) (.cons (listT (kss.map fun ks => listT (ks.map ofBits)))
        (.cons (listT (strs.map ofBits)) t))) (encT (putsL ub kss strs t))
      ((kss.map fun ks => (ks.map fun k => ub * 90 + k.length * 60 + 330).sum + 200).sum + 100) := by
  have h1 := foldT (θ := θ) (A := A) (encE := fun ks : List (List Bool) => listT (ks.map ofBits)) (xs := kss)
    (enc := fun s : List (List Bool) × Tree => .cons (num ub) (.cons (listT (s.1.map ofBits)) s.2)) (s₀ := (strs, t))
    (f := fun ks (s : List (List Bool) × Tree) => (putL ub ks (s.1.headD []) s.2).map fun t =>
      ((1 : A), (s.1.tail, t))) (Inv := fun _ _ => True)
    (d := fun ks => (ks.map fun k => ub * 90 + k.length * 60 + 330).sum + 160) (step := putsStep)
    (s := .cons (.hd .id) (.tl (.tl .id))) (l := .hd (.tl .id))
    (x := .cons (num ub) (.cons (listT (kss.map fun ks => listT (ks.map ofBits))) (.cons (listT (strs.map ofBits)) t)))
    (Gives.cons (Gives.id _).hd (Gives.id _).tl.tl) (Gives.id _).tl.hd
    (fun ks _ s _ _ => ⟨by
      have e1 : Gives θ (.cons (.hd (.tl .id)) (.cons (.hd .id) (.cons (.hd (.hd (.tl (.tl .id)))) (.tl (.tl (.tl .id))))))
          (.cons (listT (ks.map ofBits)) (.cons (num ub) (.cons (listT (s.1.map ofBits)) s.2)))
          (.cons (num ub) (.cons (listT (ks.map ofBits)) (.cons (ofBits (s.1.headD [])) s.2))) 30 := by
        refine (Gives.cons (Gives.id _).tl.hd (Gives.cons (Gives.id _).hd (Gives.cons (o := ofBits (s.1.headD []))
          (c := 6) ?_ (Gives.id _).tl.tl.tl))).mono (by omega)
        rw [← listB_hd]
        exact ((Gives.id _).tl.tl.hd.hd).mono (by omega)
      have e2 : Gives θ (.tl (.hd (.tl (.tl .id))))
          (.cons (listT (ks.map ofBits)) (.cons (num ub) (.cons (listT (s.1.map ofBits)) s.2)))
          (listT (s.1.tail.map ofBits)) 6 := by
        rw [← listB_tl]
        exact ((Gives.id _).tl.tl.hd.tl).mono (by omega)
      have e3 := Does.of_gives e1 (putF_does (θ := θ) ub ks (s.1.headD []) s.2)
      have e4 := Does.cons (Gives.id (θ := θ) (.cons (listT (ks.map ofBits))
        (.cons (num ub) (.cons (listT (s.1.map ofBits)) s.2)))).tl.hd (Does.cons e2 e3)
      refine (e4.replace ?_).mono (by omega)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, one_mul]
      rfl, fun _ _ => trivial⟩) trivial
  have h2 := Does.lettT (G := .tl (.tl .id)) (f := fun s : List (List Bool) × Tree => [((1 : A), s.2)]) (d := 3) h1
    (fun b _ => by exact (Gives.id _).tl.tl)
  rw [bind_puts] at h2
  refine h2.mono ?_
  have : ∀ l : List (List (List Bool)), (l.map fun ks => (ks.map fun k => ub * 90 + k.length * 60 + 330).sum + 160 + 30).sum ≤
      (l.map fun ks => (ks.map fun k => ub * 90 + k.length * 60 + 330).sum + 200).sum := by
    intro l
    exact List.sum_le_sum fun ks _ => by omega
  have := this kss
  omega
end Nc.Grp
end

-- Nc.Grp.Role
section
namespace Nc.Grp
open NS1 NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
def streamStep : Fm := .ite (getF (.hd .id) (.hd (.tl .id)))
  (.cons (.hd (.tl .id)) (appF (getF (.hd .id) (.hd (.tl .id))) (.tl (.tl .id)))) .fail
def streamF : Fm := lett (foldF streamStep (.cons (.hd .id) (.quote .nil)) (.tl .id)) (.tl .id)
def streamsStep : Fm := .cons (.hd (.tl .id))
  (.cons (lett (.cons (.hd (.tl .id)) (.hd .id)) streamF) (.tl (.tl .id)))
def streamsF : Fm := lett (foldF streamsStep (.cons (.hd .id) (.quote .nil)) (.tl .id))
  (foldF .id (.quote .nil) (.tl .id))
section stream
variable {ub : ℕ} {ct : List Bool → List Bool} {t : Tree}
theorem streamStep_does (hct : ∀ k, tget k t = ofBits (ct k)) (hlen : ∀ k, (ct k).length ≤ ub)
    (k : List Bool) (acc : List Bool) :
    Does θ streamStep (.cons (ofBits k) (.cons t (ofBits acc)))
      ((if ct k ≠ [] then [((1 : A), ct k ++ acc)] else []).map (Prod.map id fun acc => .cons t (ofBits acc)))
      (ub * 62 + k.length * 60 + 300) := by
  have h1 : Gives θ (getF (.hd .id) (.hd (.tl .id))) (.cons (ofBits k) (.cons t (ofBits acc))) (ofBits (ct k))
      (k.length * 30 + 40) := by
    have := getF_gives (θ := θ) (x := .cons (ofBits k) (.cons t (ofBits acc)))
      (pf := .hd .id) (tf := .hd (.tl .id)) (p := ofBits k) (t := t) (Gives.id _).hd (Gives.id _).tl.hd
    rw [path_ofBits, hct, len_ofBits] at this
    exact this.mono (by omega)
  by_cases hk : ct k = []
  · have h0 : Gives θ (getF (.hd .id) (.hd (.tl .id))) (.cons (ofBits k) (.cons t (ofBits acc))) .nil
        (k.length * 30 + 40) := by
      rw [hk] at h1
      exact h1
    refine ((Does.ite_false h0 (Does.fail _)).replace ?_).mono (by omega)
    simp [hk]
  · have h2 := appB_gives h1 (Gives.id (θ := θ) (.cons (ofBits k) (.cons t (ofBits acc)))).tl.tl
    have h3 : ofBits (ct k) ≠ .nil := by
      cases h : ct k with
      | nil => exact absurd h hk
      | cons b w => simp [ofBits]
    have h5 := hlen k
    refine ((Does.ite_true h1 h3 (Gives.cons (Gives.id _).tl.hd h2)).replace ?_).mono (by omega)
    simp [hk]
theorem foldL_stream (es : List (List Bool)) (acc : List Bool) :
    foldL (A := A) (fun k acc => if ct k ≠ [] then [((1 : A), ct k ++ acc)] else []) es acc =
      if ∀ k ∈ es, ct k ≠ [] then [((1 : A), es.reverse.flatMap ct ++ acc)] else [] := by
  induction es generalizing acc with
  | nil => simp [foldL]
  | cons e es ih =>
    rw [foldL]
    by_cases he : ct e ≠ []
    · rw [if_pos he, bindL_single, ih]
      by_cases hes : ∀ k ∈ es, ct k ≠ []
      · rw [if_pos hes, if_pos (by
          intro k hk
          rcases List.mem_cons.1 hk with rfl | hk
          · exact he
          · exact hes k hk)]
        simp
      · rw [if_neg hes, if_neg fun h => hes fun k hk => h k (List.mem_cons_of_mem _ hk)]
    · rw [if_neg he, if_neg fun h => he (h e List.mem_cons_self)]
      rfl
theorem streamF_does (hct : ∀ k, tget k t = ofBits (ct k)) (hlen : ∀ k, (ct k).length ≤ ub)
    (es : List (List Bool)) :
    Does θ streamF (.cons t (listT (es.map ofBits)))
      ((if ∀ k ∈ es, ct k ≠ [] then [((1 : A), es.reverse.flatMap ct)] else []).map (Prod.map id ofBits))
      ((es.map fun k => ub * 62 + k.length * 60 + 330).sum + 60) := by
  have h0 : Gives θ (.cons (.hd .id) (.quote .nil)) (.cons t (listT (es.map ofBits))) (.cons t (ofBits [])) 8 :=
    (Gives.cons (Gives.id _).hd (Gives.quote _ _)).mono (by omega)
  have h1 := foldT (θ := θ) (A := A) (encE := ofBits) (xs := es)
    (enc := fun acc : List Bool => .cons t (ofBits acc)) (s₀ := [])
    (f := fun k acc => if ct k ≠ [] then [((1 : A), ct k ++ acc)] else []) (Inv := fun _ _ => True)
    (d := fun k => ub * 62 + k.length * 60 + 300) (step := streamStep) (l := .tl .id) h0 (Gives.id _).tl
    (fun k _ acc _ _ => ⟨streamStep_does hct hlen k acc, fun _ _ => trivial⟩) trivial
  have h2 := Does.lettE (G := .tl .id) (f := fun acc => [((1 : A), acc)]) (enc' := ofBits) (d := 2) h1
    (fun b _ => by exact (Gives.id _).tl)
  rw [foldL_stream] at h2
  have e : (es.map fun k => ub * 62 + k.length * 60 + 300 + 30) = es.map fun k => ub * 62 + k.length * 60 + 330 :=
    List.map_congr_left fun k _ => by omega
  rw [e] at h2
  refine (h2.replace ?_).mono (by omega)
  split_ifs <;> simp [bindL]
theorem streamsStep_does (hct : ∀ k, tget k t = ofBits (ct k)) (hlen : ∀ k, (ct k).length ≤ ub)
    (es : List (List Bool)) (acc : List (List Bool)) :
    Does θ streamsStep (.cons (listT (es.map ofBits)) (.cons t (listT (acc.map ofBits))))
      ((if ∀ k ∈ es, ct k ≠ [] then [((1 : A), es.reverse.flatMap ct :: acc)] else []).map
        (Prod.map id fun acc => .cons t (listT (acc.map ofBits))))
      ((es.map fun k => ub * 62 + k.length * 60 + 330).sum + 150) := by
  have e1 : Gives θ (.cons (.hd (.tl .id)) (.hd .id)) (.cons (listT (es.map ofBits)) (.cons t (listT (acc.map ofBits))))
      (.cons t (listT (es.map ofBits))) 20 := (Gives.cons (Gives.id _).tl.hd (Gives.id _).hd).mono (by omega)
  have e2 := Does.of_gives e1 (streamF_does (θ := θ) hct hlen es)
  have e3 := Does.cons (Gives.id (θ := θ) (.cons (listT (es.map ofBits)) (.cons t (listT (acc.map ofBits))))).tl.hd
    (Does.cons e2 (Gives.id _).tl.tl)
  refine (e3.replace ?_).mono (by omega)
  split_ifs <;> simp [listT]
theorem foldL_streams (slots : List (List (List Bool))) (acc : List (List Bool)) :
    foldL (A := A) (fun es acc => if ∀ k ∈ es, ct k ≠ [] then [((1 : A), es.reverse.flatMap ct :: acc)]
      else []) slots acc = if ∀ es ∈ slots, ∀ k ∈ es, ct k ≠ [] then
        [((1 : A), (slots.map fun es => es.reverse.flatMap ct).reverse ++ acc)] else [] := by
  induction slots generalizing acc with
  | nil => simp [foldL]
  | cons es slots ih =>
    rw [foldL]
    by_cases he : ∀ k ∈ es, ct k ≠ []
    · rw [if_pos he, bindL_single, ih]
      by_cases hes : ∀ es ∈ slots, ∀ k ∈ es, ct k ≠ []
      · rw [if_pos hes, if_pos (by
          intro es' h'
          rcases List.mem_cons.1 h' with rfl | h'
          · exact he
          · exact hes es' h')]
        simp
      · rw [if_neg hes, if_neg fun h => hes fun es' h' => h es' (List.mem_cons_of_mem _ h')]
    · rw [if_neg he, if_neg fun h => he (h es List.mem_cons_self)]
      rfl
theorem streamsF_does (hct : ∀ k, tget k t = ofBits (ct k)) (hlen : ∀ k, (ct k).length ≤ ub)
    (slots : List (List (List Bool))) :
    Does θ streamsF (.cons t (keysT slots))
      ((if ∀ es ∈ slots, ∀ k ∈ es, ct k ≠ [] then [((1 : A), slots.map fun es => es.reverse.flatMap ct)]
        else []).map (Prod.map id fun l : List (List Bool) => listT (l.map ofBits)))
      ((slots.map fun es => (es.map fun k => ub * 62 + k.length * 60 + 330).sum + 240).sum + 100) := by
  have h0 : Gives θ (.cons (.hd .id) (.quote .nil)) (.cons t (keysT slots))
      (.cons t (listT (([] : List (List Bool)).map ofBits))) 8 :=
    (Gives.cons (Gives.id _).hd (Gives.quote _ _)).mono (by omega)
  have h1 := foldT (θ := θ) (A := A) (encE := fun es : List (List Bool) => listT (es.map ofBits)) (xs := slots)
    (enc := fun acc : List (List Bool) => .cons t (listT (acc.map ofBits))) (s₀ := [])
    (f := fun es acc => if ∀ k ∈ es, ct k ≠ [] then [((1 : A), es.reverse.flatMap ct :: acc)] else [])
    (Inv := fun ys acc => ys.length + acc.length = slots.length)
    (d := fun es => (es.map fun k => ub * 62 + k.length * 60 + 330).sum + 150) (step := streamsStep)
    (l := .tl .id) h0 (Gives.id _).tl
    (fun es ys acc _ hinv => ⟨streamsStep_does hct hlen es acc, fun q hq => by
      split_ifs at hq
      · rw [List.mem_singleton] at hq
        subst hq
        simp only [List.length_cons] at hinv ⊢
        omega
      · simp at hq⟩) (by simp)
  rw [foldL_streams, List.append_nil] at h1
  have h2 := Does.lettE (G := foldF .id (.quote .nil) (.tl .id)) (f := fun acc => [((1 : A), acc.reverse)])
    (enc' := fun l : List (List Bool) => listT (l.map ofBits)) (d := slots.length * 31 + 30) h1 (fun b hb => by
      have hl : b.2.length = slots.length := by
        split_ifs at hb
        · rw [List.mem_singleton] at hb
          subst hb
          simp
        · simp at hb
      have := rev_gives (θ := θ) (x := .cons t (listT (b.2.map ofBits))) (ys := [])
        (xs := b.2.map ofBits) (s := .quote .nil) (l := .tl .id) (Gives.quote _ _) (Gives.id _).tl
      rw [List.append_nil, ← List.map_reverse, List.length_map, hl] at this
      exact this.mono (by omega))
  refine (h2.replace ?_).mono ?_
  · split_ifs <;> simp [bindL]
  · have : (slots.map fun es => (es.map fun k => ub * 62 + k.length * 60 + 330).sum + 150 + 30).sum + slots.length * 60 =
        (slots.map fun es => (es.map fun k => ub * 62 + k.length * 60 + 330).sum + 240).sum := by
      clear h1 h2 h0
      induction slots with
      | nil => rfl
      | cons es slots ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    omega
end stream
end Nc.Grp
end

-- Nc.Grp.RoleProg
section
namespace Nc.Grp
open NS1 NS1.Tree Finset
variable {A : Type} [CommRing A] {θ : List Bool → A}
variable (θ) in
open Classical in
noncomputable def we (a : A) : WE := if h : ∃ e : WE, e.val θ = a then h.choose else .zero
theorem we_val {a : A} (h : ∃ e : WE, e.val θ = a) : (we θ a).val θ = a := by
  rw [we, dif_pos h]
  exact h.choose_spec
noncomputable def slList (L : G.Law A) (p : L.Ro) : List (L.SlAt p) := (univ : Finset (L.SlAt p)).toList
noncomputable def cnList (L : G.Law A) (p : L.Ro) : List (L.CnAt p) := (univ : Finset (L.CnAt p)).toList
noncomputable def slIdx (L : G.Law A) (p : L.Ro) (e : L.SlAt p) : Fin (slList L p).length :=
  ⟨(slList L p).idxOf e, List.idxOf_lt_length_of_mem (Finset.mem_toList.2 (mem_univ e))⟩
variable (θ) in
noncomputable def roleTab (L : G.Law A) (p : L.Ro) (_ : Fin 1) (v : Fin (slList L p).length → Bool) :
    List (Opt 1 (cnList L p).length Bool) :=
  (univ : Finset (Bk L p)).toList.map fun z => ⟨we θ (L.tab p z.1 (fun e => v (slIdx L p e)) z.2), 0,
    fun j => (List.ofFn (L.lab z.1) ++ List.ofFn (z.2 ((cnList L p).get j))).reverse⟩
def yardF : Fm := .tl (foldF (.cons (.hd (.tl .id)) (appF (.hd (.tl .id)) (.tl (.tl .id)))) (.cons (.hd .id) (.quote .nil))
  (.hd (.tl (.tl .id))))
theorem foldl_yard (tt ub m : ℕ) : (List.replicate tt ()).foldl (fun (k : ℕ) _ => ub + k) m = tt * ub + m := by
  induction tt generalizing m with
  | zero => simp
  | succ tt ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    ring
theorem yardF_gives (ub tt : ℕ) (t y : Tree) :
    Gives θ yardF (.cons (num ub) (.cons t (.cons (num tt) y))) (num (tt * ub)) (tt * (ub * 62 + 100) + 60) := by
  have h0 : Gives θ (.cons (.hd .id) (.quote .nil)) (.cons (num ub) (.cons t (.cons (num tt) y)))
      (.cons (num ub) (num 0)) 4 := (Gives.cons (Gives.id _).hd (Gives.quote _ _)).mono (by omega)
  have hl : Gives θ (.hd (.tl (.tl .id))) (.cons (num ub) (.cons t (.cons (num tt) y)))
      (listT ((List.replicate tt ()).map fun _ => .nil)) 4 := by
    rw [List.map_replicate, ← num_eq_listT]
    exact (Gives.id _).tl.tl.hd
  have h1 := foldTG (θ := θ) (encE := fun _ : Unit => (.nil : Tree)) (enc := fun k : ℕ => .cons (num ub) (num k)) (s₀ := 0)
    (g := fun _ k => ub + k) (Inv := fun _ _ => True) (d := fun _ => ub * 62 + 60)
    (step := .cons (.hd (.tl .id)) (appF (.hd (.tl .id)) (.tl (.tl .id)))) h0 hl (fun _ _ k _ _ => ⟨by
      have e1 : Gives θ (.hd (.tl .id)) (.cons .nil (.cons (num ub) (num k))) (ofBits (List.replicate ub false)) 3 := by
        rw [← num_eq_ofBits]
        exact (Gives.id _).tl.hd
      have e2 : Gives θ (.tl (.tl .id)) (.cons .nil (.cons (num ub) (num k))) (ofBits (List.replicate k false)) 3 := by
        rw [← num_eq_ofBits]
        exact (Gives.id _).tl.tl
      have e3 := appB_gives e1 e2
      rw [← List.replicate_add, ← num_eq_ofBits, List.length_replicate] at e3
      exact (Gives.cons (Gives.id _).tl.hd e3).mono (by omega), trivial⟩) trivial
  have h2 : (List.replicate tt ()).foldl (fun (k : ℕ) _ => ub + k) 0 = tt * ub := by
    rw [foldl_yard, add_zero]
  rw [h2] at h1
  refine h1.tl.mono ?_
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  ring_nf
  omega
variable (θ) in
noncomputable def roleSem (L : G.Law A) (p : L.Ro) (ub : ℕ) (ct : List Bool → List Bool) (tt : ℕ)
    (slots keys : List (List (List Bool))) (t : Tree) : List (A × Tree) :=
  if ∀ es ∈ slots, ∀ k ∈ es, ct k ≠ [] then
    bindL (runL θ (roleTab θ L p) (tt * ub)
      (0, fun i => ((slots.map fun es => es.reverse.flatMap ct).getD i []), fun _ => [])) fun s =>
      encT (putsL ub keys (List.ofFn fun j => (s.2.2 j).reverse ++ [true]) t)
  else []
def roleEnd : Fm := lett (.cons (.hd (.hd .id)) (.cons (.tl (.tl (.tl (.tl (.hd .id)))))
  (.cons (mapF (foldF .id (.quote (ofBits [true])) (.tl .id)) (.quote .nil) (.tl (.tl (.tl .id))))
    (.hd (.tl (.hd .id)))))) putsF
theorem roleEnd_does (ub : ℕ) (t y sl ins : Tree) (c0 : Tree) (keys : List (List (List Bool))) (m : ℕ) (outs : List (List Bool))
    (hm : ∀ w ∈ outs, w.length ≤ m) :
    Does θ roleEnd (.cons (.cons (num ub) (.cons t (.cons y (.cons sl (keysT keys)))))
        (.cons c0 (.cons ins (listT (outs.map ofBits)))))
      (encT (putsL ub keys (outs.map fun w => w.reverse ++ [true]) t))
      (outs.length * (m * 31 + 100) + ((keys.map fun ks => (ks.map fun k => ub * 90 + k.length * 60 + 330).sum + 200).sum + 200)) := by
  set x : Tree := .cons (.cons (num ub) (.cons t (.cons y (.cons sl (keysT keys)))))
    (.cons c0 (.cons ins (listT (outs.map ofBits)))) with hx
  have h1 := mapF_gives (θ := θ) (x := x) (step := foldF .id (.quote (ofBits [true])) (.tl .id)) (ef := .quote .nil)
    (l := .tl (.tl (.tl .id))) (e := .nil) (xs := outs.map ofBits) (g := fun y => ofBits (y.path.reverse ++ [true]))
    (d := fun _ => m * 31 + 30) (Gives.quote _ _) (Gives.id _).tl.tl.tl (by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      rw [path_ofBits]
      have := reverse_gives (θ := θ) (x := .cons (.nil : Tree) (ofBits w)) (l := .tl .id) (w := w) (Gives.id _).tl [true]
      have h2 := hm w hw
      exact this.mono (by omega))
  have h2 : ((outs.map ofBits).map fun y => ofBits (y.path.reverse ++ [true])) =
      (outs.map fun w => w.reverse ++ [true]).map ofBits := by
    simp [Function.comp_def]
  rw [h2] at h1
  have h3 := Gives.cons (Gives.id (θ := θ) x).hd.hd (Gives.cons (Gives.id _).hd.tl.tl.tl.tl (Gives.cons h1
    (Gives.id _).hd.tl.hd))
  have h4 := putsF_does (θ := θ) ub keys (outs.map fun w => w.reverse ++ [true]) t
  refine (Does.of_gives h3 h4).mono ?_
  simp only [List.map_const', List.sum_replicate, List.length_map, smul_eq_mul]
  ring_nf
  omega
theorem ex_role (L : G.Law A) (p : L.Ro) : ∃ F κ, ∀ (ub : ℕ) (ct : List Bool → List Bool) (tt : ℕ)
    (slots keys : List (List (List Bool))) (t : Tree),
    (∀ k, tget k t = ofBits (ct k)) → (∀ k, (ct k).length ≤ ub) → slots.length = (slList L p).length →
    Does θ F (.cons (num ub) (.cons t (.cons (num tt) (.cons (keysT slots)
        (keysT keys))))) (roleSem θ L p ub ct tt slots keys t)
      (κ * (tt * (ub + 1) + (slots.map fun es => (es.map fun k => ub * 62 + k.length * 60 + 330).sum + 240).sum +
        (keys.map fun ks => (ks.map fun k => ub * 90 + k.length * 60 + 330).sum + 200).sum + 1)) := by
  obtain ⟨F, κ, hF⟩ := ex_run (θ := θ) bit (roleTab θ L p)
  obtain ⟨κ', hκ'⟩ := exists_runL_length (θ := θ) (roleTab θ L p)
  set nO := (cnList L p).length with hnO
  refine ⟨lett (.cons .id (lett (.cons yardF (.cons (.quote (num 0)) (.cons
    (lett (.cons (.hd (.tl .id)) (.hd (.tl (.tl (.tl .id))))) streamsF)
    (.quote (listT (List.replicate nO .nil)))))) F)) roleEnd, κ + nO * (κ' * 31 + 100) + 1000,
    fun ub ct tt slots keys t hct hlen hslots => ?_⟩
  set x : Tree := .cons (num ub) (.cons t (.cons (num tt) (.cons (keysT slots)
        (keysT keys)))) with hx
  have h1 := yardF_gives (θ := θ) ub tt t (.cons (keysT slots) (keysT keys))
  have h2 : Gives θ (.cons (.hd (.tl .id)) (.hd (.tl (.tl (.tl .id))))) x (.cons t (keysT slots)) 15 :=
    (Gives.cons (Gives.id _).tl.hd (Gives.id _).tl.tl.tl.hd).mono (by omega)
  have h3 := Does.of_gives h2 (streamsF_does (θ := θ) hct hlen slots)
  set bs := slots.map fun es => es.reverse.flatMap ct with hbs
  let s₀ : TSt 1 (slList L p).length nO Bool := (0, fun i => bs.getD i [], fun _ => [])
  have hs₀ : encS bit s₀ = .cons (num 0) (.cons (listT (bs.map ofBits)) (listT (List.replicate nO .nil))) := by
    have e1 : (List.ofFn fun i : Fin (slList L p).length => ofBits (bs.getD i [])) = bs.map ofBits := by
      apply List.ext_getElem
      · simp [hbs, hslots]
      · intro k h1 h2
        simp only [List.length_map] at h2
        rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem _ _ h2]
    have e2 : (List.ofFn fun _ : Fin nO => listT (([] : List Bool).map bit)) = List.replicate nO .nil := by
      rw [List.ofFn_const]
      rfl
    simp only [encS, s₀, e1, e2]
    rfl
  have h4 := Does.cons h1 (Does.cons (Gives.quote (θ := θ) (num 0) x) (Does.cons h3
    (Gives.quote (listT (List.replicate nO .nil)) x)))
  have h5 : Does θ (.cons yardF (.cons (.quote (num 0)) (.cons
      (lett (.cons (.hd (.tl .id)) (.hd (.tl (.tl (.tl .id))))) streamsF)
      (.quote (listT (List.replicate nO .nil)))))) x
      ((if ∀ es ∈ slots, ∀ k ∈ es, ct k ≠ [] then [((1 : A), ())] else []).map
        (Prod.map id fun _ => .cons (num (tt * ub)) (encS bit s₀)))
      (tt * (ub * 62 + 100) + ((slots.map fun es => (es.map fun k => ub * 62 + k.length * 60 + 330).sum + 240).sum) + 200) := by
    refine (h4.replace ?_).mono (by omega)
    rw [hs₀]
    split_ifs <;> simp
  have h6 := Does.lettE (G := F) (f := fun _ => runL θ (roleTab θ L p) (tt * ub) s₀) (enc' := encS bit)
    (d := κ * (tt * ub + 1)) h5 (fun _ _ => hF (tt * ub) s₀)
  have h7 := Does.letkT (G := roleEnd) (f := fun s => encT (putsL ub keys (List.ofFn fun j => (s.2.2 j).reverse ++ [true]) t))
    (d := nO * (κ' * (tt * ub) * 31 + 100) + ((keys.map fun ks => (ks.map fun k => ub * 90 + k.length * 60 + 330).sum + 200).sum
      + 200)) h6 (by
      intro b hb
      obtain ⟨a, ha, r, hr, hbr⟩ := mem_bindL hb
      have h8 := hκ' (tt * ub) s₀ (fun j => rfl) r hr
      rw [hbr]
      have e1 : (List.ofFn fun j => listT ((r.2.2.2 j).map bit)) = (List.ofFn r.2.2.2).map ofBits := by
        rw [List.map_ofFn]
        congr 1
        funext j
        exact listT_ofBits _
      have e2 : (List.ofFn fun j => (r.2.2.2 j).reverse ++ [true]) =
          (List.ofFn r.2.2.2).map fun w => w.reverse ++ [true] := by
        rw [List.map_ofFn]
        rfl
      rw [e2]
      unfold encS
      rw [e1]
      have h9 := roleEnd_does (θ := θ) ub t (num tt) (keysT slots)
        (listT (List.ofFn fun i => ofBits (r.2.2.1 i))) (num r.2.1) keys (κ' * (tt * ub)) (List.ofFn r.2.2.2) (by
          intro w hw
          obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hw
          exact h8 j)
      rw [List.length_ofFn] at h9
      exact h9)
  refine (h7.replace ?_).mono ?_
  · unfold roleSem
    split_ifs
    · rw [bindL_single]
    · rfl
  · set Z := (slots.map fun es => (es.map fun k => ub * 62 + k.length * 60 + 330).sum + 240).sum
    set Y := (keys.map fun ks => (ks.map fun k => ub * 90 + k.length * 60 + 330).sum + 200).sum
    have a1 : nO * (κ' * (tt * ub) * 31 + 100) ≤ nO * (κ' * 31 + 100) * (tt * (ub + 1) + 1) := by
      have : tt * ub ≤ tt * (ub + 1) + 1 := by nlinarith
      calc nO * (κ' * (tt * ub) * 31 + 100) ≤ nO * (κ' * (tt * (ub + 1) + 1) * 31 + 100 * (tt * (ub + 1) + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    have a2 : κ * (tt * ub + 1) ≤ κ * (tt * (ub + 1) + 1) := by gcongr; omega
    have a3 : tt * (ub * 62 + 100) ≤ 100 * (tt * (ub + 1)) := by nlinarith
    nlinarith [Nat.zero_le (κ * Z), Nat.zero_le (κ * Y), Nat.zero_le (nO * (κ' * 31 + 100) * Z),
      Nat.zero_le (nO * (κ' * 31 + 100) * Y)]
end Nc.Grp
end

-- Nc.Grp.Base
section
namespace Nc.Grp
open NS1 NS1.Tree Finset
variable {A : Type} [CommRing A] {θ : List Bool → A}
section seg
abbrev Item := List ℕ × List (List Bool)
def encI (it : Item) : Tree := .cons (listT (it.1.map num)) (listT (it.2.map ofBits))
def encA (l : List (List Bool)) : Tree := listT (l.map ofBits)
variable (A) in
def segOne (sep : List Bool) (it : Item) (accs : List (List Bool)) : List (A × List (List Bool)) :=
  (segRow sep it.1 accs it.2).map fun out => ((1 : A), out.reverse)
theorem length_segL (sep : List Bool) (m f : ℕ) (tk : Bool) (cur : List Bool) (fs : List ℕ) (as rest out : List (List Bool))
    (hm : fs.length + rest.length ≤ m) :
    ∀ l ∈ segL sep f tk cur fs as rest out, l.length = fs.length + 1 + out.length := by
  induction m generalizing f tk cur fs as rest out with
  | zero =>
    intro l hl
    have h1 : fs = [] := List.length_eq_zero_iff.1 (by omega)
    have h2 : rest = [] := List.length_eq_zero_iff.1 (by omega)
    subst h1 h2
    rw [segL_eq] at hl
    simp only [closeL, takeL, List.append_nil, if_true] at hl
    split_ifs at hl
    · rw [List.mem_singleton] at hl
      subst hl
      simp
      omega
    · simp at hl
  | succ m ih =>
    intro l hl
    rw [segL_eq, List.mem_append] at hl
    rcases hl with hl | hl
    · split_ifs at hl
      · unfold closeL at hl
        cases fs with
        | nil =>
          simp only at hl
          split_ifs at hl
          · rw [List.mem_singleton] at hl
            subst hl
            simp
            omega
          · simp at hl
        | cons f' fs' =>
          have := ih f' false _ fs' as.tail rest (cur :: out) (by simp only [List.length_cons] at hm; omega) l hl
          simp only [List.length_cons] at this ⊢
          omega
      · simp at hl
    · unfold takeL at hl
      cases rest with
      | nil => simp at hl
      | cons a r => exact ih f true _ fs as r out (by simp only [List.length_cons] at hm; omega) l hl
theorem length_segRow {sep : List Bool} {fl : List ℕ} {accs l : List (List Bool)} :
    ∀ out ∈ segRow sep fl accs l, out.length = fl.length := by
  intro out hout
  cases fl with
  | nil => simp [segRow] at hout
  | cons f fs =>
    have := length_segL sep _ f false _ fs accs.tail l [] le_rfl out hout
    simpa using this
def segStepF (sep : List Bool) : Fm := .ite (.hd (.hd .id))
  (lett (app (segB sep).code (.cons (.quote (segB sep).code) (.cons (.hd (.hd (.hd .id))) (.cons (.quote .nil)
    (.cons (appF (.quote (ofBits sep)) (.hd (.tl .id))) (.cons (.tl (.hd (.hd .id))) (.cons (.tl (.tl .id))
      (.cons (.tl (.hd .id)) (.quote .nil))))))))) (foldF .id (.quote .nil) .id)) .fail
theorem segStepF_does (sep : List Bool) (c : ℕ) (hsep : sep.length ≤ c) (it : Item) (accs : List (List Bool))
    (hc : ∀ a ∈ it.2, a.length ≤ c) : Does θ (segStepF sep) (.cons (encI it) (encA accs))
      ((segOne A sep it accs).map (Prod.map id encA)) ((62 * c + 700) * (it.1.length + it.2.length + 1)) := by
  obtain ⟨fl, l⟩ := it
  set x : Tree := .cons (encI (fl, l)) (encA accs) with hx
  cases fl with
  | nil =>
    refine ((Does.ite_false (Gives.id _).hd.hd (Does.fail _)).replace ?_).mono ?_
    · simp [segOne, segRow]
    · simp only [List.length_nil]
      nlinarith
  | cons f fs =>
    have e1 : Gives θ (appF (.quote (ofBits sep)) (.hd (.tl .id))) x (ofBits (sep ++ accs.headD []))
        (1 + 3 + sep.length * 62 + 41) := by
      refine appB_gives (Gives.quote _ _) ?_
      rw [← listB_hd]
      exact (Gives.id _).tl.hd
    have e2 : Gives θ (.tl (.tl .id)) x (listT (accs.tail.map ofBits)) 3 := by
      rw [← listB_tl]
      exact (Gives.id _).tl.tl
    have e3 : Gives θ (.cons (.quote (segB sep).code) (.cons (.hd (.hd (.hd .id))) (.cons (.quote .nil)
        (.cons (appF (.quote (ofBits sep)) (.hd (.tl .id))) (.cons (.tl (.hd (.hd .id))) (.cons (.tl (.tl .id))
        (.cons (.tl (.hd .id)) (.quote .nil)))))))) x
        (.cons (segB sep).code (segS f false (sep ++ accs.headD []) fs accs.tail l [])) (62 * c + 100) :=
      (Gives.cons (Gives.quote _ _) (Gives.cons (Gives.id _).hd.hd.hd (Gives.cons (Gives.quote _ _) (Gives.cons e1
        (Gives.cons (Gives.id _).hd.hd.tl (Gives.cons e2 (Gives.cons (Gives.id _).hd.tl (Gives.quote _ _)))))))).mono
        (by omega)
    have e4 := segB_does (θ := θ) sep c hsep (fs.length + l.length) f false (sep ++ accs.headD []) fs accs.tail l [] le_rfl hc
    have e5 := Does.appT (p := (segB sep).code) (l := [((1 : A), ())])
      (enc := fun _ => .cons (segB sep).code (segS f false (sep ++ accs.headD []) fs accs.tail l []))
      (f := fun _ => encL (segL sep f false (sep ++ accs.headD []) fs accs.tail l [])) e3 (fun b _ => by
        rw [Fm.ofTree_code]
        exact e4)
    rw [bindL_single] at e5
    have e6 : Does θ (app (segB sep).code (.cons (.quote (segB sep).code) (.cons (.hd (.hd (.hd .id))) (.cons (.quote .nil)
        (.cons (appF (.quote (ofBits sep)) (.hd (.tl .id))) (.cons (.tl (.hd (.hd .id))) (.cons (.tl (.tl .id))
        (.cons (.tl (.hd .id)) (.quote .nil))))))))) x
        (((segRow sep (f :: fs) accs l).map fun out => ((1 : A), out)).map (Prod.map id encA)) _ := e5.replace (by
      rw [List.map_map]
      rfl)
    have e7 := Does.lettE (G := foldF .id (.quote .nil) .id) (f := fun out => [((1 : A), out.reverse)]) (enc' := encA)
      (d := (fs.length + 1) * 31 + 30) e6 (fun b hb => by
        obtain ⟨out, hout, rfl⟩ := List.mem_map.1 hb
        have h1 := length_segRow out hout
        have := rev_gives (θ := θ) (x := encA out) (ys := []) (xs := out.map ofBits) (s := .quote .nil) (l := .id)
          (Gives.quote _ _) (Gives.id _)
        rw [List.append_nil, ← List.map_reverse, List.length_map, h1, List.length_cons] at this
        exact this.mono (by omega))
    have hne : x.hd.hd ≠ .nil := by simp [hx, encI, listT]
    refine ((Does.ite_true (Gives.id x).hd.hd hne e7).replace ?_).mono ?_
    · congr 1
      rw [bindL_pure _ (fun out => out)]
      simp [segOne, flatMap_single]
    · simp only [List.length_cons]
      nlinarith
variable (A) in
def segsL (sep : List Bool) (items : List Item) (accs : List (List Bool)) : List (A × List (List Bool)) :=
  foldL (segOne A sep) items accs
def segsF (sep : List Bool) : Fm := foldF (segStepF sep) (.tl .id) (.hd .id)
theorem segsF_does (sep : List Bool) (c : ℕ) (hsep : sep.length ≤ c) (items : List Item) (accs : List (List Bool))
    (hc : ∀ it ∈ items, ∀ a ∈ it.2, a.length ≤ c) : Does θ (segsF sep) (.cons (listT (items.map encI)) (encA accs))
      ((segsL A sep items accs).map (Prod.map id encA))
      ((items.map fun it => (62 * c + 700) * (it.1.length + it.2.length + 1) + 30).sum + 30) := by
  have := foldT (θ := θ) (A := A) (encE := encI) (xs := items) (enc := encA) (s₀ := accs) (f := segOne A sep)
    (Inv := fun _ _ => True) (d := fun it => (62 * c + 700) * (it.1.length + it.2.length + 1)) (step := segStepF sep)
    (s := .tl .id) (l := .hd .id) (x := .cons (listT (items.map encI)) (encA accs)) (Gives.id _).tl (Gives.id _).hd
    (fun it _ accs hit _ => ⟨segStepF_does sep c hsep it accs (hc it hit), fun _ _ => trivial⟩) trivial
  exact this.mono (by omega)
end seg
end Nc.Grp
end

-- Nc.Grp.BaseProg
section
namespace Nc.Grp
open NS1 NS1.Tree Finset
variable {A : Type} [CommRing A] {θ : List Bool → A}
section sim
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {c : ℕ}
  (mu : Letter S Unit Γ → Matrix Q Q A) (cb : Option Γ → Fin c → Bool)
noncomputable def tapes (S : Type) [Fintype S] [DecidableEq S] : List (Option S) := (univ : Finset (Option S)).toList
noncomputable abbrev nT (S : Type) [Fintype S] [DecidableEq S] : ℕ := (tapes S).length
def chOf : Ch S Unit → Option S × Bool
  | .inl (s,b) => (some s, b)
  | .inr _ => (none, true)
noncomputable def outOf (j : Fin (nT S + nT S)) : Option S × Bool :=
  Fin.addCases (motive := fun _ => Option S × Bool) (fun i => ((tapes S).get i, false)) (fun i => ((tapes S).get i, true)) j
def code (a : Γ) : List Bool := List.ofFn (cb (some a))
noncomputable def pushOf (z : Letter S Unit Γ) (j : Fin (nT S + nT S)) : List (List Bool) :=
  match z with
  | none => []
  | some (ch, a) => if chOf ch = outOf j then [code cb a] else []
noncomputable def qn (Q : Type) [Fintype Q] : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
variable (θ) in
noncomputable def simTab (q : Fin (Fintype.card Q)) (_ : Fin 0 → Bool) :
    List (Opt (Fintype.card Q) (nT S + nT S) (List Bool)) :=
  (univ : Finset (Letter S Unit Γ × Q)).toList.map fun z => ⟨we θ (mu z.1 ((qn Q).symm q) z.2), qn Q z.2, pushOf cb z.1⟩
abbrev Outs (S : Type) [Fintype S] [DecidableEq S] := Fin (nT S + nT S) → List (List Bool)
noncomputable def encO (o : Outs S) : Tree := listT (List.ofFn fun j => listT ((o j).map ofBits))
variable (θ) in
noncomputable def simSem (T : ℕ) (q q' : Fin (Fintype.card Q)) : List (A × Outs S) :=
  bindL (runL θ (simTab θ mu cb) T (q, Fin.elim0, fun _ => [])) fun s => if s.1 = q' then [((1 : A), s.2.2)] else []
theorem num_injective : Function.Injective num := by
  intro a b h
  rw [← len_num a, h, len_num]
theorem size_num (k : ℕ) : (num k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [num, size, ih]
    omega
theorem ex_sim : ∃ F κ, ∀ (T : ℕ) (q q' : Fin (Fintype.card Q)),
    Does θ F (.cons (num T) (.cons (num q) (num q'))) ((simSem θ mu cb T q q').map (Prod.map id encO)) (κ * (T + 1)) := by
  obtain ⟨F, κ, hF⟩ := ex_run (θ := θ) ofBits (simTab θ mu cb)
  refine ⟨lett (.cons .id (lett (.cons (.hd .id) (.cons (.hd (.tl .id)) (.cons (.quote .nil)
    (.quote (listT (List.replicate (nT S + nT S) .nil)))))) F))
    (.ite (eqF (.hd (.tl .id)) (.tl (.tl (.hd .id)))) (.tl (.tl (.tl .id))) .fail),
    κ + 120 * Fintype.card Q + 300, fun T q q' => ?_⟩
  set x : Tree := .cons (num T) (.cons (num q) (num q')) with hx
  let s₀ : TSt (Fintype.card Q) 0 (nT S + nT S) (List Bool) := (q, Fin.elim0, fun _ => [])
  have hs₀ : encS ofBits s₀ = .cons (num q) (.cons .nil (listT (List.replicate (nT S + nT S) .nil))) := by
    have e2 : (List.ofFn fun _ : Fin (nT S + nT S) => listT (([] : List (List Bool)).map ofBits)) =
        List.replicate (nT S + nT S) .nil := by
      rw [List.ofFn_const]
      rfl
    simp only [encS, s₀, e2]
    rfl
  have h1 : Gives θ (.cons (.hd .id) (.cons (.hd (.tl .id)) (.cons (.quote .nil)
      (.quote (listT (List.replicate (nT S + nT S) .nil)))))) x (.cons (num T) (encS ofBits s₀)) 20 := by
    rw [hs₀]
    exact (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd (Gives.cons (Gives.quote _ _)
      (Gives.quote _ _)))).mono (by omega)
  have h2 := Does.of_gives h1 (hF T s₀)
  have h3 := Does.letkT (G := .ite (eqF (.hd (.tl .id)) (.tl (.tl (.hd .id)))) (.tl (.tl (.tl .id))) .fail)
    (f := fun s => (if s.1 = q' then [((1 : A), s.2.2)] else []).map (Prod.map id encO))
    (d := 120 * Fintype.card Q + 200) h2 (by
      rintro ⟨a, s⟩ -
      simp only
      have e1 := eqF_gives (θ := θ) (x := .cons x (encS ofBits s)) (a := .hd (.tl .id)) (b := .tl (.tl (.hd .id)))
        (u := num s.1) (v := num q') (Gives.id _).tl.hd (Gives.id _).hd.tl.tl
      have hs := s.1.2
      rw [size_num] at e1
      by_cases h : s.1 = q'
      · have e2 : bit (decide (num s.1 = num q')) ≠ .nil := by simp [h, bit, one]
        refine ((Does.ite_true (H := .fail) e1 e2 (Gives.id _).tl.tl.tl).replace ?_).mono (by omega)
        rw [if_pos h]
        rfl
      · have e2 : bit (decide (num s.1 = num q')) = .nil := by
          have : num s.1 ≠ num q' := fun h' => h (Fin.ext (num_injective h'))
          simp [this, bit]
        rw [e2] at e1
        refine ((Does.ite_false e1 (Does.fail _)).replace ?_).mono (by omega)
        rw [if_neg h]
        rfl)
  rw [bindL_map] at h3
  refine h3.mono ?_
  nlinarith
theorem length_of_mem_pushOf {z : Letter S Unit Γ} {j : Fin (nT S + nT S)} {a : List Bool} (ha : a ∈ pushOf cb z j) :
    a.length ≤ c := by
  cases z with
  | none => simp [pushOf] at ha
  | some z =>
    obtain ⟨ch, x⟩ := z
    simp only [pushOf] at ha
    split_ifs at ha
    · rw [List.mem_singleton] at ha
      subst ha
      simp [code]
    · simp at ha
theorem exists_simSem_length : ∃ κ, ∀ (T : ℕ) (q q' : Fin (Fintype.card Q)), ∀ r ∈ simSem θ mu cb T q q',
    (∀ j, (r.2 j).length ≤ κ * T) ∧ ∀ j, ∀ a ∈ r.2 j, a.length ≤ c := by
  obtain ⟨κ, hκ⟩ := exists_runL_length (θ := θ) (simTab θ mu cb)
  refine ⟨κ, fun T q q' r hr => ?_⟩
  obtain ⟨s, hs, z, hz, hrz⟩ := mem_bindL hr
  have h1 := hκ T (q, Fin.elim0, fun _ => []) (fun _ => rfl) s hs
  have h2 := mem_foldL_induct (f := fun (_ : Unit) s => stepL θ (simTab θ mu cb) s) (xs := List.replicate T ())
    (Inv := fun _ s => ∀ j, ∀ a ∈ s.2.2 j, a.length ≤ c) (m := 0) (s := (q, Fin.elim0, fun _ => []))
    (fun x _ s m hm q hq j a ha => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 ho
      rcases List.mem_append.1 ha with ha | ha
      · exact length_of_mem_pushOf cb ha
      · exact hm j a ha) (fun j a ha => by simp at ha) s hs
  split_ifs at hz
  · rw [List.mem_singleton] at hz
    subst hz
    rw [hrz]
    exact ⟨h1, h2⟩
  · simp at hz
noncomputable def inOuts (part : List (List Bool)) : Outs S := fun j => if outOf j = (none, false) then part else []
theorem ex_inOuts : ∃ F : Fm → Fm, ∃ κ, ∀ (p : Fm) (x : Tree) (part : List (List Bool)) (cp : ℕ),
    Gives θ p x (listT (part.map ofBits)) cp → Gives θ (F p) x (encO (inOuts (S := S) part)) (κ * (cp + 1)) := by
  refine ⟨fun p => mkList (List.ofFn fun j : Fin (nT S + nT S) => if outOf j = (none, false) then p else .quote .nil),
    2 * (nT S + nT S) + 2, fun p x part cp hp => ?_⟩
  have h1 := mkList_gives (θ := θ) (x := x) (m := nT S + nT S) (c := cp + 1)
    (f := fun j => if outOf j = (none, false) then p else .quote .nil)
    (o := fun j => listT ((inOuts (S := S) part j).map ofBits)) (fun j => by
      by_cases h : outOf j = ((none : Option S), false)
      · simp only [inOuts, h, if_true]
        exact hp.mono (by omega)
      · simp only [inOuts, h, if_false]
        exact (Gives.quote _ _).mono (by omega))
  refine h1.mono ?_
  nlinarith
section pack
noncomputable def itemsR (flags : List (List ℕ)) (o : Outs S) : List Item :=
  List.ofFn fun i : Fin (nT S) => (flags.getD i.rev [], o (Fin.castAdd (nT S) i.rev))
noncomputable def itemsC (m : ℕ) (o : Outs S) : List Item :=
  List.ofFn fun i : Fin (nT S) => (List.replicate m 2, o (Fin.natAdd (nT S) i.rev))
theorem itemsR_gives : ∃ G : Fm → Fm → Fm, ∃ κ, ∀ (a b : Fm) (x : Tree) (flags : List (List ℕ)) (o : Outs S) (ca cb : ℕ),
    Gives θ a x (listT (flags.map fun l => listT (l.map num))) ca → Gives θ b x (encO o) cb →
    Gives θ (G a b) x (listT ((itemsR flags o).map encI)) (κ * (ca + cb + 1)) := by
  refine ⟨fun a b => mkList (List.ofFn fun i : Fin (nT S) => .cons (nthF i.rev a) (nthF i.rev b)),
    nT S * (2 * nT S + 10) + 1, fun a b x flags o ca cb ha hb => ?_⟩
  have h1 := mkList_gives (θ := θ) (x := x) (m := nT S) (c := ca + cb + 2 * nT S + 5)
    (f := fun i : Fin (nT S) => .cons (nthF i.rev a) (nthF i.rev b))
    (o := fun i => encI (flags.getD i.rev [], o (Fin.castAdd (nT S) i.rev))) (fun i => by
      have h2 := nthF_gives (i.rev : ℕ) ha
      have e2 : (flags.map fun l => listT (l.map num)).getD (i.rev : ℕ) .nil = listT ((flags.getD i.rev []).map num) := by
        rw [show (.nil : Tree) = (fun l : List ℕ => listT (l.map num)) [] from rfl, List.getD_map]
      rw [e2] at h2
      have h3 := nthF_gives (i.rev : ℕ) hb
      have e3 : (List.ofFn fun j => listT ((o j).map ofBits)).getD (i.rev : ℕ) .nil =
          listT ((o (Fin.castAdd (nT S) i.rev)).map ofBits) := by
        have hlt : (i.rev : ℕ) < (List.ofFn fun j => listT ((o j).map ofBits)).length := by
          rw [List.length_ofFn]
          have := i.rev.2
          omega
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]
        rfl
      rw [e3] at h3
      have := i.rev.2
      exact (Gives.cons h2 h3).mono (by omega))
  rw [itemsR, List.map_ofFn]
  refine h1.mono ?_
  nlinarith [Nat.zero_le (nT S * nT S * (ca + cb)), Nat.zero_le (nT S * (ca + cb))]
theorem itemsC_gives : ∃ G : Fm → Fm → Fm, ∃ κ, ∀ (a b : Fm) (x : Tree) (m : ℕ) (o : Outs S) (ca cb : ℕ),
    Gives θ a x (listT ((List.replicate m 2).map num)) ca → Gives θ b x (encO o) cb →
    Gives θ (G a b) x (listT ((itemsC m o).map encI)) (κ * (ca + cb + 1)) := by
  refine ⟨fun a b => mkList (List.ofFn fun i : Fin (nT S) => .cons a (nthF (nT S + i.rev) b)),
    nT S * (2 * nT S + 10) + 1, fun a b x m o ca cb ha hb => ?_⟩
  have h1 := mkList_gives (θ := θ) (x := x) (m := nT S) (c := ca + cb + 2 * nT S + 5)
    (f := fun i : Fin (nT S) => .cons a (nthF (nT S + i.rev) b))
    (o := fun i => encI (List.replicate m 2, o (Fin.natAdd (nT S) i.rev))) (fun i => by
      have h3 := nthF_gives (nT S + i.rev : ℕ) hb
      have e3 : (List.ofFn fun j => listT ((o j).map ofBits)).getD (nT S + i.rev : ℕ) .nil =
          listT ((o (Fin.natAdd (nT S) i.rev)).map ofBits) := by
        have hlt : (nT S + i.rev : ℕ) < (List.ofFn fun j => listT ((o j).map ofBits)).length := by
          rw [List.length_ofFn]
          have := i.rev.2
          omega
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]
        rfl
      rw [e3] at h3
      have := i.rev.2
      exact (Gives.cons ha h3).mono (by omega))
  rw [itemsC, List.map_ofFn]
  refine h1.mono ?_
  nlinarith [Nat.zero_le (nT S * nT S * (ca + cb)), Nat.zero_le (nT S * (ca + cb))]
end pack
end sim
end Nc.Grp
end

-- Nc.Grp.SumSim
section
namespace Nc.Grp
open NS1 NS1.Tree Finset
variable {A : Type} [CommRing A] {θ : List Bool → A}
theorem sumL_toList {X β : Type} [Fintype X] (f : X → A × β) (G : β → A) :
    sumL ((univ : Finset X).toList.map f) G = ∑ x, (f x).1 * G (f x).2 := by
  rw [sumL, List.map_map, Finset.sum_map_toList]
  rfl
theorem sumL_runL_succ {Λ : Type} {nC nI nO : ℕ} (tab : Fin nC → (Fin nI → Bool) → List (Opt nC nO Λ)) (k : ℕ)
    (s : TSt nC nI nO Λ) (G : TSt nC nI nO Λ → A) :
    sumL (runL θ tab (k + 1) s) G = sumL (stepL θ tab s) fun s' => sumL (runL θ tab k s') G := by
  rw [runL, List.replicate_succ, foldL, sumL_bindL]
  rfl
theorem foldL_append {β ε : Type} (f : ε → β → List (A × β)) (xs ys : List ε) (s : β) (G : β → A) :
    sumL (foldL f (xs ++ ys) s) G = sumL (foldL f xs s) fun s' => sumL (foldL f ys s') G := by
  induction xs generalizing s with
  | nil => rw [List.nil_append, foldL, sumL_single]
  | cons x xs ih =>
    rw [List.cons_append, foldL, foldL, sumL_bindL, sumL_bindL]
    exact sumL_congr fun p _ => ih _
section sim
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {c : ℕ}
  (mu : Letter S Unit Γ → Matrix Q Q A) (cb : Option Γ → Fin c → Bool)
theorem sumL_sim (hmu : ∀ z q q', ∃ e : WE, e.val θ = mu z q q') (k : ℕ) (q : Q) (f : Outs S)
    (G : TSt (Fintype.card Q) 0 (nT S + nT S) (List Bool) → A) :
    sumL (runL θ (simTab θ mu cb) k (qn Q q, Fin.elim0, f)) G = ∑ o : Fin k → Letter S Unit Γ, ∑ q' : Q,
      ((List.ofFn o).map mu).prod q q' * G (qn Q q', Fin.elim0, fun j =>
        (List.ofFn o).reverse.flatMap (fun z => pushOf cb z j) ++ f j) := by
  induction k generalizing q f with
  | zero =>
    rw [runL, List.replicate_zero, foldL, sumL_single, Fintype.sum_unique]
    simp only [List.ofFn_zero, List.map_nil, List.prod_nil, List.reverse_nil, List.flatMap_nil, List.nil_append]
    rw [Finset.sum_eq_single q]
    · rw [Matrix.one_apply_eq, one_mul]
    · intro q' _ hq'
      rw [Matrix.one_apply_ne hq'.symm, zero_mul]
    · simp
  | succ k ih =>
    rw [sumL_runL_succ]
    have h1 : sumL (stepL θ (simTab θ mu cb) (qn Q q, Fin.elim0, f)) (fun s' => sumL (runL θ (simTab θ mu cb) k s') G) =
        ∑ z : Letter S Unit Γ × Q, mu z.1 q z.2 * sumL (runL θ (simTab θ mu cb) k (qn Q z.2, Fin.elim0, fun j =>
          pushOf cb z.1 j ++ f j)) G := by
      rw [stepL, simTab, List.map_map, sumL_toList]
      refine Finset.sum_congr rfl fun z _ => ?_
      have e0 : (fun i : Fin 0 => ((Fin.elim0 : Fin 0 → List Bool) i).tail) = Fin.elim0 := funext fun i => i.elim0
      simp only [Function.comp_apply, Opt.app, e0, Equiv.symm_apply_apply, we_val (hmu _ _ _)]
    rw [h1, Fintype.sum_prod_type, ← (Fin.consEquiv fun _ : Fin (k + 1) => Letter S Unit Γ).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ih]
    have h2 : ∀ o : Fin k → Letter S Unit Γ, (List.ofFn ((Fin.consEquiv fun _ : Fin (k + 1) => Letter S Unit Γ) (z, o))) =
        z :: List.ofFn o := by
      intro o
      rw [List.ofFn_succ]
      rfl
    simp only [h2, List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, List.reverse_cons,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_comm]
noncomputable def outsOf (w : List (Letter S Unit Γ)) : Outs S := fun j => w.reverse.flatMap fun z => pushOf cb z j
theorem sumL_simSem (hmu : ∀ z q q', ∃ e : WE, e.val θ = mu z q q') (T : ℕ) (q q' : Q) (G : Outs S → A) :
    sumL (simSem θ mu cb T (qn Q q) (qn Q q')) G = ∑ o : Fin T → Letter S Unit Γ,
      ((List.ofFn o).map mu).prod q q' * G (outsOf cb (List.ofFn o)) := by
  rw [simSem, sumL_bindL, sumL_sim mu cb hmu]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_eq_single q']
  · simp only [if_true, sumL_single, List.append_nil]
    rfl
  · intro q'' _ h
    have : qn Q q'' ≠ qn Q q' := fun h' => h ((qn Q).injective h')
    simp [this]
  · simp
theorem length_pushOf (z : Letter S Unit Γ) (j : Fin (nT S + nT S)) : (pushOf cb z j).reverse = pushOf cb z j := by
  unfold pushOf
  split
  · rfl
  · split_ifs <;> rfl
theorem outsOf_eq (w : List (Letter S Unit Γ)) (j : Fin (nT S + nT S)) :
    outsOf cb w j = (w.flatMap fun z => pushOf cb z j).reverse := by
  unfold outsOf
  induction w with
  | nil => rfl
  | cons z w ih =>
    simp only [List.reverse_cons, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.reverse_append, length_pushOf]
theorem chOf_injective : Function.Injective (chOf (S := S)) := by
  rintro (⟨s, b⟩ | ⟨u⟩) (⟨s', b'⟩ | ⟨u'⟩) h
  · simp only [chOf, Prod.mk.injEq, Option.some.injEq] at h
    rw [h.1, h.2]
  · simp [chOf] at h
  · simp [chOf] at h
  · rfl
theorem flatMap_pushOf (w : List (Letter S Unit Γ)) {j : Fin (nT S + nT S)} {ch : Ch S Unit} (h : chOf ch = outOf j) :
    (w.flatMap fun z => pushOf cb z j) = (emit w ch).map (code cb) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [List.flatMap_cons, ih]
    cases z with
    | none => rfl
    | some a =>
      obtain ⟨ch', a⟩ := a
      have e1 : emit (some (ch', a) :: w) ch = if ch' = ch then a :: emit w ch else emit w ch := by
        simp only [emit, List.reduceOption_cons_of_some, proj_cons]
      rw [e1]
      by_cases hch : ch' = ch
      · subst hch
        simp [pushOf, h]
      · have : chOf ch' ≠ outOf j := fun h' => hch (chOf_injective (h'.trans h.symm))
        simp [pushOf, this, hch]
theorem flatMap_pushOf_none (w : List (Letter S Unit Γ)) {j : Fin (nT S + nT S)} (h : outOf j = ((none : Option S), false)) :
    (w.flatMap fun z => pushOf cb z j) = [] := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [List.flatMap_cons, ih, List.append_nil]
    cases z with
    | none => rfl
    | some a =>
      obtain ⟨ch', a⟩ := a
      have : chOf ch' ≠ outOf j := by
        rw [h]
        cases ch' <;> simp [chOf]
      simp [pushOf, this]
def wr (w : List (Letter S Unit Γ)) : Option S → List Γ
  | none => []
  | some s => emit w (.tp s false)
def rdr (w : List (Letter S Unit Γ)) : Option S → List Γ
  | none => emit w (.inp ())
  | some s => emit w (.tp s true)
theorem outsOf_left (w : List (Letter S Unit Γ)) (i : Fin (nT S)) :
    outsOf cb w (Fin.castAdd (nT S) i) = ((wr w ((tapes S).get i)).map (code cb)).reverse := by
  rw [outsOf_eq]
  congr 1
  have h : outOf (Fin.castAdd (nT S) i) = ((tapes S).get i, false) := by
    rw [outOf, Fin.addCases_left]
  generalize hs : (tapes S).get i = s at h
  cases s with
  | none => exact flatMap_pushOf_none cb w h
  | some s => exact flatMap_pushOf cb w (ch := .tp s false) h.symm
theorem outsOf_right (w : List (Letter S Unit Γ)) (i : Fin (nT S)) :
    outsOf cb w (Fin.natAdd (nT S) i) = ((rdr w ((tapes S).get i)).map (code cb)).reverse := by
  rw [outsOf_eq]
  congr 1
  have h : outOf (Fin.natAdd (nT S) i) = ((tapes S).get i, true) := by
    rw [outOf, Fin.addCases_right]
  generalize hs : (tapes S).get i = s at h
  cases s with
  | none => exact flatMap_pushOf cb w (ch := .inp ()) h.symm
  | some s => exact flatMap_pushOf cb w (ch := .tp s true) h.symm
theorem inOuts_left (u : List Γ) (i : Fin (nT S)) :
    inOuts (S := S) (u.map (code cb)).reverse (Fin.castAdd (nT S) i) =
      (((if (tapes S).get i = none then u else []) : List Γ).map (code cb)).reverse := by
  have h : outOf (Fin.castAdd (nT S) i) = ((tapes S).get i, false) := by
    rw [outOf, Fin.addCases_left]
  rw [inOuts, h]
  by_cases hs : (tapes S).get i = none
  · rw [if_pos (by rw [hs]), if_pos hs]
  · rw [if_neg (fun h' => hs (Prod.ext_iff.1 h').1), if_neg hs]
    rfl
theorem inOuts_right (u : List Γ) (i : Fin (nT S)) :
    inOuts (S := S) (u.map (code cb)).reverse (Fin.natAdd (nT S) i) = (([] : List Γ).map (code cb)).reverse := by
  have h : outOf (Fin.natAdd (nT S) i) = ((tapes S).get i, true) := by
    rw [outOf, Fin.addCases_right]
  rw [inOuts, h]
  simp
end sim
end Nc.Grp
end

-- Nc.Grp.SumSeg
section
namespace Nc.Grp
open Finset
variable {A : Type} [CommRing A]
theorem sum_pi_coe {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] (s : Finset β) (f : (ι → β) → A) :
    ∑ x ∈ Fintype.piFinset fun _ : ι => s, f x = ∑ x : ι → s, f fun i => (x i : β) := by
  symm
  refine Finset.sum_bij (fun (x : ι → s) _ => fun i => (x i : β)) ?_ ?_ ?_ ?_
  · intro x _
    exact Fintype.mem_piFinset.2 fun i => (x i).2
  · intro x _ y _ h
    funext i
    exact Subtype.ext (congrFun h i)
  · intro y hy
    exact ⟨fun i => ⟨y i, Fintype.mem_piFinset.1 hy i⟩, Finset.mem_univ _, rfl⟩
  · intro x _
    rfl
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
abbrev Wt (Γ : Type) [Fintype Γ] [DecidableEq Γ] (T : ℕ) := ↥(wordsLe Γ T)
def joined (bits : Γ → List Bool) (sep : List Bool) {N : ℕ} (X : Fin N → List Γ) : List Bool :=
  (List.ofFn fun i => (X i).flatMap bits ++ sep).flatten
theorem joined_snoc (bits : Γ → List Bool) (sep : List Bool) {N : ℕ} (X : Fin N → List Γ) (y : List Γ) :
    joined bits sep (Fin.snoc X y : Fin (N + 1) → List Γ) = joined bits sep X ++ (y.flatMap bits ++ sep) := by
  simp only [joined, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]
def CutOk {m : ℕ} (fl : Fin m → ℕ) (l : List Γ) (X : Fin m → List Γ) : Prop :=
  cat X = l ∧ ∀ b, okFlag (fl b) (decide (X b ≠ [])) = true
instance {m : ℕ} (fl : Fin m → ℕ) (l : List Γ) (X : Fin m → List Γ) : Decidable (CutOk fl l X) := by
  unfold CutOk
  infer_instance
theorem sumL_segOne (sep : List Bool) {m : ℕ} (hm : 0 < m) (fl : Fin m → ℕ) (acc : Fin m → List Bool)
    (bits : Γ → List Bool) (T : ℕ) (l : List Γ) (hT : l.length ≤ T) (G : List (List Bool) → A) :
    sumL (segOne A sep ((List.ofFn fl).reverse, (l.map bits).reverse) (List.ofFn acc).reverse) G =
      ∑ X : Fin m → Wt Γ T, if CutOk fl l (fun b => (X b : List Γ)) then
        G (List.ofFn fun b => (X b : List Γ).flatMap bits ++ (sep ++ acc b)).reverse else 0 := by
  have h := sum_segRow' sep hm fl acc bits T l hT fun out => G out.reverse
  rw [Finset.sum_filter, sum_pi_coe] at h
  rw [sumL, segOne, List.map_map]
  simp only [Function.comp_def, one_mul]
  rw [h]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hX : CutOk fl l (fun b => (X b : List Γ))
  · exact (if_pos hX).trans (if_pos hX).symm
  · exact (if_neg hX).trans (if_neg hX).symm
theorem sumL_segs (sep : List Bool) {m : ℕ} (hm : 0 < m) (bits : Γ → List Bool) (T : ℕ) {N : ℕ} (fl : Fin N → Fin m → ℕ)
    (l : Fin N → List Γ) (hT : ∀ i, (l i).length ≤ T) (acc : Fin m → List Bool) (G : List (List Bool) → A) :
    sumL (segsL A sep (List.ofFn fun i : Fin N => ((List.ofFn (fl i.rev)).reverse, ((l i.rev).map bits).reverse))
        (List.ofFn acc).reverse) G =
      ∑ X : Fin N → Fin m → Wt Γ T, if ∀ i, CutOk (fl i) (l i) (fun b => (X i b : List Γ)) then
        G (List.ofFn fun b => joined bits sep (fun i => (X i b : List Γ)) ++ acc b).reverse else 0 := by
  induction N generalizing acc with
  | zero =>
    rw [List.ofFn_zero, segsL, foldL, sumL_single, Fintype.sum_unique, if_pos fun i => i.elim0]
    rfl
  | succ N ih =>
    rw [List.ofFn_succ, segsL, foldL, sumL_bindL]
    have e0 : (0 : Fin (N + 1)).rev = Fin.last N := Fin.rev_zero N
    have e1 : (List.ofFn fun i : Fin N => ((List.ofFn (fl i.succ.rev)).reverse, ((l i.succ.rev).map bits).reverse)) =
        List.ofFn fun i : Fin N => ((List.ofFn (fl i.rev.castSucc)).reverse, ((l i.rev.castSucc).map bits).reverse) := by
      congr 1
      funext i
      rw [Fin.rev_succ]
    rw [e0, e1, sumL_segOne sep hm (fl (Fin.last N)) acc bits T (l (Fin.last N)) (hT _)]
    rw [← (Fin.snocEquiv fun _ : Fin (N + 1) => Fin m → Wt Γ T).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hY : CutOk (fl (Fin.last N)) (l (Fin.last N)) (fun b => (Y b : List Γ))
    · rw [if_pos hY]
      have h2 := ih (fun i => fl i.castSucc) (fun i => l i.castSucc) (fun i => hT _)
        (fun b => (Y b : List Γ).flatMap bits ++ (sep ++ acc b))
      rw [segsL] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun X _ => ?_
      have e2 : (Fin.snocEquiv fun _ : Fin (N + 1) => Fin m → Wt Γ T) (Y, X) = Fin.snoc X Y := rfl
      have e3 : (∀ i, CutOk (fl i) (l i) fun b =>
          (((Fin.snocEquiv fun _ : Fin (N + 1) => Fin m → Wt Γ T) (Y, X)) i b : List Γ)) ↔
          ∀ i : Fin N, CutOk (fl i.castSucc) (l i.castSucc) fun b => (X i b : List Γ) := by
        rw [e2]
        constructor
        · intro h i
          have := h i.castSucc
          simpa only [Fin.snoc_castSucc] using this
        · intro h i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa only [Fin.snoc_last] using hY
          · simpa only [Fin.snoc_castSucc] using h i
      have e4 : ∀ b, (fun i => (((Fin.snocEquiv fun _ : Fin (N + 1) => Fin m → Wt Γ T) (Y, X)) i b : List Γ)) =
          (Fin.snoc (fun i => (X i b : List Γ)) (Y b : List Γ) : Fin (N + 1) → List Γ) := by
        intro b
        rw [e2]
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, Fin.snoc_last]
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      refine if_congr e3.symm ?_ rfl
      congr 2
      congr 1
      funext b
      rw [e4, joined_snoc]
      simp only [List.append_assoc]
    · rw [if_neg hY]
      symm
      refine Finset.sum_eq_zero fun X _ => if_neg fun h => hY ?_
      have := h (Fin.last N)
      have e2 : (Fin.snocEquiv fun _ : Fin (N + 1) => Fin m → Wt Γ T) (Y, X) = Fin.snoc X Y := rfl
      rw [e2] at this
      simpa only [Fin.snoc_last] using this
end Nc.Grp
end

-- Nc.Grp.PutSum
section
namespace Nc.Grp
open NS1 NS1.Tree
theorem putAll_congr (keys : List (List Bool)) {u u' : ℕ → List Bool} (t : Tree)
    (h : ∀ i < keys.length, u i = u' i) : putAll keys u t = putAll keys u' t := by
  induction keys generalizing u u' t with
  | nil => rfl
  | cons k ks ih =>
    simp only [putAll]
    rw [h 0 (by simp)]
    exact ih _ fun i hi => h (i + 1) (by simpa using hi)
theorem padTake_eq (ub : ℕ) (r : List Bool) :
    padTake ub r = List.ofFn fun b : Fin ub => r.getD b false := by
  apply List.ext_getElem
  · simp only [padTake, List.length_append, List.length_take, List.length_replicate, List.length_ofFn]
    omega
  · intro i h1 h2
    rw [List.getElem_ofFn, List.getD_eq_getElem?_getD]
    simp only [padTake]
    by_cases hi : i < r.length
    · have h3 : i < ub := by simpa using h2
      rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem?_eq_getElem hi, Option.getD_some]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, List.getElem?_eq_none (by omega),
        Option.getD_none]
theorem putL_gen {ub : ℕ} (hub : 0 < ub) (keys : List (List Bool)) (r : List Bool) (t : Tree) :
    putL ub keys r t = if (r.length + ub - 1) / ub = keys.length then
      [putAll keys (fun k => List.ofFn fun b : Fin ub => r.getD (k * ub + b) false) t] else [] := by
  induction keys generalizing r t with
  | nil =>
    simp only [putL, putAll, List.length_nil]
    refine if_congr ?_ rfl rfl
    rw [Nat.div_eq_zero_iff, ← List.length_eq_zero_iff]
    omega
  | cons k ks ih =>
    rw [putL]
    by_cases hr : r = []
    · subst hr
      rw [if_pos rfl, if_neg]
      rw [List.length_nil, zero_add, Nat.div_eq_of_lt (by omega)]
      simp
    · rw [if_neg hr, ih]
      have hl : 0 < r.length := List.length_pos_iff.2 hr
      have hc : (r.length + ub - 1) / ub = ((r.drop ub).length + ub - 1) / ub + 1 := by
        rw [List.length_drop]
        rcases le_or_gt ub r.length with h | h
        · have e1 : r.length + ub - 1 = (r.length - ub + ub - 1) + ub := by omega
          rw [e1, Nat.add_div_right _ hub]
        · have e1 : r.length - ub + ub - 1 = ub - 1 := by omega
          have e2 : r.length + ub - 1 = r.length - 1 + ub := by omega
          rw [e1, e2, Nat.add_div_right _ hub, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      refine if_congr ?_ ?_ rfl
      · rw [hc, List.length_cons]
        omega
      · simp only [putAll, zero_mul, zero_add, padTake_eq]
        congr 1
        refine putAll_congr _ _ fun i _ => ?_
        congr 1
        funext b
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2
        ring
theorem putL_eq {ub : ℕ} (hub : 0 < ub) (keys : List (List Bool)) (L : List Bool) (t : Tree) :
    putL ub keys (L ++ [true]) t = if ucount ub L = keys.length then
      [putAll keys (fun k => uwBits (unitsOf ub L k)) t] else [] := by
  rw [putL_gen hub]
  have hc : ((L ++ [true]).length + ub - 1) / ub = ucount ub L := by
    have e : (L ++ [true]).length + ub - 1 = L.length + ub := by simp
    rw [e, Nat.add_div_right _ hub, ucount]
  rw [hc]
  split_ifs with h
  · congr 1
    refine putAll_congr _ _ fun i hi => ?_
    rw [unitsOf, if_pos (by omega)]
    rfl
  · rfl
theorem tget_putAll (keys : List (List Bool)) (hk : keys.Nodup) (u : ℕ → List Bool) (t : Tree) (p : List Bool) :
    tget p (putAll keys u t) = if p ∈ keys then ofBits (u (keys.idxOf p)) else tget p t := by
  induction keys generalizing u t with
  | nil => simp [putAll]
  | cons k ks ih =>
    rw [List.nodup_cons] at hk
    rw [putAll, ih hk.2, tget_tset]
    by_cases h1 : p ∈ ks
    · have hne : k ≠ p := fun h => hk.1 (h ▸ h1)
      rw [if_pos h1, if_pos (List.mem_cons_of_mem _ h1), List.idxOf_cons_ne _ hne]
    · rw [if_neg h1]
      by_cases h2 : p = k
      · subst h2
        rw [if_pos rfl, if_pos List.mem_cons_self, List.idxOf_cons_self]
      · rw [if_neg h2, if_neg (by simp [h1, h2])]
end Nc.Grp
end

-- Nc.Grp.Pack
section
namespace Nc.Grp
open NS1 NS1.Tree Finset
variable {A : Type} [CommRing A] {θ : List Bool → A}
variable {S : Type} [Fintype S] [DecidableEq S]
variable (A) in
noncomputable def packSem (sep : List Bool) (ub : ℕ) (B : Body) (o : Outs S) (t : Tree) : List (A × Tree) :=
  bindL (segsL A sep (itemsR B.flags o) (List.replicate B.kR.length [true])) fun sR =>
    bindL (encT (A := A) (putsL ub B.kR sR.reverse t)) fun t1 =>
      bindL (segsL A sep (itemsC B.kR.length o) (List.replicate B.kR.length [true])) fun sC =>
        encT (putsL ub B.kC sC.reverse t1)
def putCost (ub : ℕ) (kss : List (List (List Bool))) : ℕ :=
  (kss.map fun ks => (ks.map fun k => ub * 90 + k.length * 60 + 330).sum + 200).sum
def flen (l : List (List ℕ)) : ℕ := (l.map List.length).sum
theorem length_getD_le (l : List (List ℕ)) (i : ℕ) : (l.getD i []).length ≤ flen l := by
  rcases lt_or_ge i l.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
  · rw [List.getD_eq_default _ _ h]
    exact Nat.zero_le _
theorem length_segsL {sep : List Bool} {items : List Item} {accs : List (List Bool)} {N : ℕ}
    (h : ∀ it ∈ items, it.1.length ≤ N) (ha : accs.length ≤ N) : ∀ r ∈ segsL A sep items accs, r.2.length ≤ N := by
  refine mem_foldL_induct (f := segOne A sep) (xs := items) (Inv := fun _ s => s.length ≤ N) (m := 0)
    (fun it hit s m _ q hq => ?_) ha
  obtain ⟨out, hout, rfl⟩ := List.mem_map.1 hq
  have := length_segRow out hout
  have := h it hit
  simp only [List.length_reverse]
  omega
theorem row_gives (v : Tree) {k : Fm} {x : Tree} {ck : ℕ} {kss : List (List (List Bool))}
    (hk : Gives θ k x (keysT kss) ck) :
    Gives θ (mapF (.quote v) (.quote .nil) k) x (listT (List.replicate kss.length v)) (ck + kss.length * 41 + 21) := by
  have hk' : Gives θ k x (listT (kss.map fun ks => listT (ks.map ofBits))) ck := hk
  have := mapF_gives (θ := θ) (x := x) (step := .quote v) (ef := .quote .nil) (e := .nil) (l := k)
    (xs := kss.map fun ks => listT (ks.map ofBits)) (g := fun _ => v) (d := fun _ => 1) (Gives.quote _ _) hk'
    (fun _ _ => Gives.quote _ _)
  rw [List.map_map] at this
  simp only [Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul, List.length_map] at this
  exact this.mono (by omega)
theorem rev_encA {k : Fm} {x : Tree} {ck : ℕ} {l : List (List Bool)} (hk : Gives θ k x (encA l) ck) :
    Gives θ (foldF .id (.quote .nil) k) x (listT (l.reverse.map ofBits)) (ck + l.length * 31 + 21) := by
  have := rev_gives (θ := θ) (x := x) (ys := []) (xs := l.map ofBits) (s := .quote .nil) (l := k) (Gives.quote _ _) hk
  rw [List.append_nil, ← List.map_reverse, List.length_map] at this
  exact this.mono (by omega)
theorem sum_items_le {items : List Item} {n c N : ℕ} (hn : items.length = n)
    (h : ∀ it ∈ items, it.1.length + it.2.length + 1 ≤ N) :
    (items.map fun it => (62 * c + 700) * (it.1.length + it.2.length + 1) + 30).sum ≤ n * ((62 * c + 730) * N) := by
  rw [← hn]
  have h1 : ∀ y ∈ items.map (fun it => (62 * c + 700) * (it.1.length + it.2.length + 1) + 30), y ≤ (62 * c + 730) * N := by
    intro y hy
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hy
    have := h it hit
    have h2 : (62 * c + 700) * (it.1.length + it.2.length + 1) ≤ (62 * c + 700) * N := Nat.mul_le_mul_left _ this
    have h3 : 1 ≤ N := by omega
    nlinarith
  have := List.sum_le_card_nsmul _ _ h1
  simpa using this
theorem ex_pack (sep : List Bool) (c : ℕ) (hsep : sep.length ≤ c) : ∃ F κ, ∀ (ub : ℕ) (B : Body) (o : Outs S) (t : Tree)
    (O : ℕ), (∀ j, (o j).length ≤ O) → (∀ j, ∀ a ∈ o j, a.length ≤ c) →
    Does θ F (.cons (encO o) (.cons (num ub) (.cons t B.tree))) (packSem A sep ub B o t)
      (κ * (O + flen B.flags + B.kR.length + putCost ub B.kR + putCost ub B.kC + 1)) := by
  obtain ⟨GR, κR, hGR⟩ := itemsR_gives (θ := θ) (S := S)
  obtain ⟨GC, κC, hGC⟩ := itemsC_gives (θ := θ) (S := S)
  refine ⟨lett (.cons .id (lett (.cons .id (lett (.cons (GR (.hd (.tl (.tl (.tl .id)))) (.hd .id))
      (mapF (.quote (ofBits [true])) (.quote .nil) (.hd (.tl (.tl (.tl (.tl .id))))))) (segsF sep)))
      (lett (.cons (.hd (.tl (.hd .id))) (.cons (.hd (.tl (.tl (.tl (.tl (.hd .id))))))
        (.cons (foldF .id (.quote .nil) (.tl .id)) (.hd (.tl (.tl (.hd .id))))))) putsF)))
    (lett (.cons .id (lett (.hd .id) (lett (.cons (GC (mapF (.quote (num 2)) (.quote .nil) (.hd (.tl (.tl (.tl (.tl .id))))))
        (.hd .id)) (mapF (.quote (ofBits [true])) (.quote .nil) (.hd (.tl (.tl (.tl (.tl .id))))))) (segsF sep))))
      (lett (.cons (.hd (.tl (.hd (.hd .id)))) (.cons (.tl (.tl (.tl (.tl (.tl (.hd (.hd .id)))))))
        (.cons (foldF .id (.quote .nil) (.tl .id)) (.tl (.hd .id))))) putsF)),
    10 * κR + κC * 100 + 2 * (nT S * (62 * c + 730)) + 2000, fun ub B o t O hO hc => ?_⟩
  set x : Tree := .cons (encO o) (.cons (num ub) (.cons t B.tree)) with hx
  set m := B.kR.length with hm
  set N := O + flen B.flags + m + putCost ub B.kR + putCost ub B.kC + 1 with hN
  have gO : Gives θ (.hd .id) x (encO o) 2 := (Gives.id _).hd
  have gF : Gives θ (.hd (.tl (.tl (.tl .id)))) x (listT (B.flags.map fun l => listT (l.map num))) 5 :=
    (Gives.id _).tl.tl.tl.hd
  have gK : Gives θ (.hd (.tl (.tl (.tl (.tl .id))))) x (keysT B.kR) 6 := (Gives.id _).tl.tl.tl.tl.hd
  have a1 : Gives θ (mapF (.quote (ofBits [true])) (.quote .nil) (.hd (.tl (.tl (.tl (.tl .id)))))) x
      (encA (List.replicate m [true])) (6 + m * 41 + 21) := by
    have := row_gives (ofBits [true]) gK
    rw [encA, List.map_replicate]
    exact this
  have a2 := Gives.cons (hGR _ _ x B.flags o 5 2 gF gO) a1
  have hcR : ∀ it ∈ itemsR B.flags o, ∀ a ∈ it.2, a.length ≤ c := by
    intro it hit a ha
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hit
    exact hc _ a ha
  have hlR : ∀ it ∈ itemsR B.flags o, it.1.length + it.2.length + 1 ≤ N ∧ it.1.length ≤ flen B.flags := by
    intro it hit
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hit
    have h1 := length_getD_le B.flags i.rev
    have h2 := hO (Fin.castAdd (nT S) i.rev)
    exact ⟨by simp only; omega, h1⟩
  have a3 := Does.of_gives a2 (segsF_does (θ := θ) sep c hsep _ _ hcR)
  have a4 := Does.letkT (G := lett (.cons (.hd (.tl (.hd .id))) (.cons (.hd (.tl (.tl (.tl (.tl (.hd .id))))))
      (.cons (foldF .id (.quote .nil) (.tl .id)) (.hd (.tl (.tl (.hd .id))))))) putsF)
    (f := fun sR => (encT (A := A) (putsL ub B.kR sR.reverse t)).map (Prod.map id id))
    (d := (flen B.flags + m) * 31 + putCost ub B.kR + 300) a3 (by
      intro b hb
      have h1 := length_segsL (N := flen B.flags + m) (fun it hit => (hlR it hit).2.trans (Nat.le_add_right _ _))
        (by rw [List.length_replicate]; exact Nat.le_add_left _ _) b hb
      have e1 := rev_encA (θ := θ) (x := .cons x (encA b.2)) (k := .tl .id) (l := b.2) (Gives.id _).tl
      have e2 := Gives.cons (Gives.id (θ := θ) (.cons x (encA b.2))).hd.tl.hd (Gives.cons
        (Gives.id _).hd.tl.tl.tl.tl.hd (Gives.cons e1 (Gives.id _).hd.tl.tl.hd))
      have e3 := Does.of_gives e2 (putsF_does (θ := θ) ub B.kR b.2.reverse t)
      refine (e3.replace ?_).mono ?_
      · simp
      · simp only [putCost]
        omega)
  rw [bindL_map] at a4
  have gO' : ∀ t1, Gives θ (.hd .id) (.cons x t1) x 2 := fun t1 => (Gives.id _).hd
  have b1 : Gives θ (mapF (.quote (num 2)) (.quote .nil) (.hd (.tl (.tl (.tl (.tl .id)))))) x
      (listT ((List.replicate m 2).map num)) (6 + m * 41 + 21) := by
    have := row_gives (num 2) gK
    rw [List.map_replicate]
    exact this
  have b2 := Gives.cons (hGC _ _ x m o _ 2 b1 gO) a1
  have hcC : ∀ it ∈ itemsC m o, ∀ a ∈ it.2, a.length ≤ c := by
    intro it hit a ha
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hit
    exact hc _ a ha
  have hlC : ∀ it ∈ itemsC m o, it.1.length + it.2.length + 1 ≤ N ∧ it.1.length ≤ m := by
    intro it hit
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hit
    have h2 := hO (Fin.natAdd (nT S) i.rev)
    refine ⟨?_, ?_⟩
    · simp only [List.length_replicate]
      omega
    · simp
  have b3 := Does.of_gives b2 (segsF_does (θ := θ) sep c hsep _ _ hcC)
  have b4 := Does.letkT (G := _) (f := fun t1 => bindL (segsL A sep (itemsC m o) (List.replicate m [true])) fun sC =>
      encT (A := A) (putsL ub B.kC sC.reverse t1))
    (d := 2 + (κC * (6 + m * 41 + 21 + 2 + 1) + (6 + m * 41 + 21) + 1 +
        (((itemsC m o).map fun it => (62 * c + 700) * (it.1.length + it.2.length + 1) + 30).sum + 30) + 2) + 2 +
        (m * 31 + putCost ub B.kC + 300) + 4) a4 (by
      intro b hb
      have c1 := Does.of_gives (gO' b.2) b3
      have c2 := Does.letkT (G := lett (.cons (.hd (.tl (.hd (.hd .id)))) (.cons (.tl (.tl (.tl (.tl (.tl (.hd (.hd .id)))))))
          (.cons (foldF .id (.quote .nil) (.tl .id)) (.tl (.hd .id))))) putsF)
        (f := fun sC => encT (A := A) (putsL ub B.kC sC.reverse b.2)) (d := m * 31 + putCost ub B.kC + 300) c1 (by
          intro r hr
          have h1 := length_segsL (N := m) (fun it hit => (hlC it hit).2) (by rw [List.length_replicate]) r hr
          have e1 := rev_encA (θ := θ) (x := .cons (.cons x b.2) (encA r.2)) (k := .tl .id) (l := r.2) (Gives.id _).tl
          have e2 := Gives.cons (Gives.id (θ := θ) (.cons (.cons x b.2) (encA r.2))).hd.hd.tl.hd (Gives.cons
            (Gives.id _).hd.hd.tl.tl.tl.tl.tl (Gives.cons e1 (Gives.id _).hd.tl))
          have e3 := Does.of_gives e2 (putsF_does (θ := θ) ub B.kC r.2.reverse b.2)
          refine e3.mono ?_
          simp only [putCost]
          omega)
      exact c2)
  refine (b4.replace ?_).mono ?_
  · unfold packSem
    rw [bindL_assoc]
  · have h1 := sum_items_le (c := c) (N := N) (n := nT S) (by simp [itemsR]) (fun it hit => (hlR it hit).1)
    have h2 := sum_items_le (c := c) (N := N) (n := nT S) (by simp [itemsC]) (fun it hit => (hlC it hit).1)
    have h3 : m ≤ N := by omega
    have h4 : 1 ≤ N := by omega
    have h5 : κC * (6 + m * 41 + 21 + 2 + 1) ≤ κC * 71 * N := by
      calc κC * (6 + m * 41 + 21 + 2 + 1) ≤ κC * (71 * N) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have h6 : κR * (5 + 2 + 1) ≤ κR * 8 * N := by nlinarith
    have h7 : nT S * ((62 * c + 730) * N) = nT S * (62 * c + 730) * N := by ring
    have h8 : (10 * κR + κC * 100 + 2 * (nT S * (62 * c + 730)) + 2000) * N =
      10 * (κR * N) + 100 * (κC * N) + 2 * (nT S * (62 * c + 730) * N) + 2000 * N := by ring
    have h9 : κC * 71 * N = 71 * (κC * N) := by ring
    have h10 : κR * 8 * N = 8 * (κR * N) := by ring
    rw [h8]
    rw [h7] at h1 h2
    rw [h9] at h5
    rw [h10] at h6
    omega
end Nc.Grp
end

-- Nc.Grp.GroupProg
section
namespace Nc.Grp
open NS1 NS1.Tree Finset
variable {A : Type} [CommRing A] {θ : List Bool → A}
section unary
def unF (b : Fm) : Fm := foldF (.ite (.hd .id) (.cons (.quote .nil) (appF (.tl .id) (.tl .id))) (appF (.tl .id) (.tl .id)))
  (.quote .nil) b
theorem le_foldl_bval (w : List Bool) (a : ℕ) : a ≤ w.foldl (fun a b => 2 * a + b.toNat) a := by
  induction w generalizing a with
  | nil => exact le_rfl
  | cons b w ih => exact le_trans (by omega) (ih (2 * a + b.toNat))
theorem unStep_gives (b : Bool) (a v : ℕ) (ha : a ≤ v) :
    Gives θ (.ite (.hd .id) (.cons (.quote .nil) (appF (.tl .id) (.tl .id))) (appF (.tl .id) (.tl .id)))
      (.cons (bit b) (num a)) (num (2 * a + b.toNat)) (v * 62 + 90) := by
  have e1 : Gives θ (.tl .id) (.cons (bit b) (num a)) (ofBits (List.replicate a false)) 2 := by
    rw [← num_eq_ofBits]
    exact (Gives.id _).tl
  have e2 := appB_gives e1 e1
  rw [← List.replicate_add, ← num_eq_ofBits, List.length_replicate, ← two_mul] at e2
  cases b with
  | false => exact (Gives.ite_false (Gives.id _).hd e2).mono (by omega)
  | true =>
    have e3 : Gives θ (.cons (.quote .nil) (appF (.tl .id) (.tl .id))) (.cons (bit true) (num a)) (num (2 * a + 1))
        (v * 62 + 80) := (Gives.cons (Gives.quote .nil _) e2).mono (by omega)
    exact (Gives.ite_true (Gives.id _).hd (by simp [bit, one]) e3).mono (by omega)
theorem unF_gives {b : Fm} {x : Tree} {w : List Bool} {c : ℕ} (h : Gives θ b x (ofBits w) c) :
    Gives θ (unF b) x (num (bval w)) (c + w.length * (bval w * 62 + 130) + 30) := by
  have hl : Gives θ b x (listT (w.map bit)) c := by
    rw [listT_ofBits]
    exact h
  have h1 := foldTG (θ := θ) (encE := bit) (xs := w) (enc := num) (s₀ := 0) (g := fun b a => 2 * a + b.toNat)
    (Inv := fun ys a => ys.foldl (fun a b => 2 * a + b.toNat) a = bval w) (d := fun _ => bval w * 62 + 90)
    (step := .ite (.hd .id) (.cons (.quote .nil) (appF (.tl .id) (.tl .id))) (appF (.tl .id) (.tl .id)))
    (s := .quote .nil) (Gives.quote _ _) hl (fun b ys a _ hinv => ⟨unStep_gives b a _ (by
      rw [← hinv]
      exact le_trans (by omega) (le_foldl_bval ys (2 * a + b.toNat))), hinv⟩) rfl
  refine h1.mono ?_
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  ring_nf
  omega
end unary
section group
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {c : ℕ}
  (mu : Letter S Unit Γ → Matrix Q Q A) (cb : Option Γ → Fin c → Bool) (kinds : List (Σ L : G.Law A, L.Ro))
def sepOf : List Bool := List.ofFn (cb none)
variable (θ) in
noncomputable def insSem (T ub : ℕ) : Ins → Tree → List (A × Tree)
  | .block q q' B, t => if h : q < Fintype.card Q ∧ q' < Fintype.card Q then
      bindL (simSem θ mu cb T ⟨q, h.1⟩ ⟨q', h.2⟩) fun o => packSem A (sepOf cb) ub B o t else []
  | .input part B, t => packSem A (sepOf cb) ub B (inOuts (S := S) part) t
  | .both k k', t => if tget k t = tget k' t then [(1, t)] else []
  | .one k w, t => if tget k t = ofBits w then [(1, t)] else []
  | .role j tt slots keys, t => match kinds[j]? with
    | some z => roleSem θ z.1 z.2 ub (fun k => (tget k t).path) tt slots keys t
    | none => []
def InsOk (S Q : Type) [Fintype S] [DecidableEq S] [Fintype Q] (c : ℕ) (kinds : List (Σ L : G.Law A, L.Ro)) : Ins → Prop
  | .block q q' _ => q < Fintype.card Q ∧ q' < Fintype.card Q
  | .input part _ => ∀ a ∈ part, a.length ≤ c
  | .both _ _ => True
  | .one _ _ => True
  | .role j _ slots _ => ∃ z, kinds[j]? = some z ∧ slots.length = (slList z.1 z.2).length
def bodyCost (ub : ℕ) (B : Body) : ℕ := flen B.flags + B.kR.length + putCost ub B.kR + putCost ub B.kC + 1
def insCost (T ub : ℕ) : Ins → ℕ
  | .block _ _ B => T + bodyCost ub B
  | .input part B => part.length + bodyCost ub B
  | .both k k' => k.length + k'.length + ub + 1
  | .one k w => k.length + w.length + ub + 1
  | .role _ tt slots keys => tt * (ub + 1) + putCost ub slots + putCost ub keys + 1
def TOk (ub : ℕ) (t : Tree) : Prop := ∀ k, ∃ w : List Bool, tget k t = ofBits w ∧ w.length ≤ ub
theorem TOk.path {ub : ℕ} {t : Tree} (h : TOk ub t) (k : List Bool) : tget k t = ofBits (tget k t).path ∧
    (tget k t).path.length ≤ ub := by
  obtain ⟨w, h1, h2⟩ := h k
  rw [h1, path_ofBits]
  exact ⟨rfl, h2⟩
theorem tOk_nil (ub : ℕ) : TOk ub .nil := fun k => ⟨[], by rw [tget_nil]; rfl, Nat.zero_le _⟩
theorem TOk.tset {ub : ℕ} {t : Tree} (h : TOk ub t) (k w : List Bool) (hw : w.length ≤ ub) :
    TOk ub (tset k (ofBits w) t) := by
  intro k'
  rw [tget_tset]
  split_ifs
  · exact ⟨w, rfl, hw⟩
  · exact h k'
theorem TOk.putL {ub : ℕ} {keys : List (List Bool)} {r : List Bool} {t : Tree} (h : TOk ub t) :
    ∀ t' ∈ putL ub keys r t, TOk ub t' := by
  induction keys generalizing r t with
  | nil =>
    intro t' ht'
    rw [Grp.putL] at ht'
    split_ifs at ht'
    · rw [List.mem_singleton] at ht'
      exact ht' ▸ h
    · simp at ht'
  | cons k ks ih =>
    intro t' ht'
    rw [Grp.putL] at ht'
    split_ifs at ht'
    · simp at ht'
    · exact ih (h.tset k _ (length_padTake _ _).le) t' ht'
theorem TOk.putsL {ub : ℕ} {kss : List (List (List Bool))} {strs : List (List Bool)} {t : Tree} (h : TOk ub t) :
    ∀ t' ∈ putsL ub kss strs t, TOk ub t' := by
  induction kss generalizing strs t with
  | nil =>
    intro t' ht'
    rw [Grp.putsL, List.mem_singleton] at ht'
    exact ht' ▸ h
  | cons ks kss ih =>
    intro t' ht'
    rw [Grp.putsL, List.mem_flatMap] at ht'
    obtain ⟨t1, h1, h2⟩ := ht'
    exact ih (h.putL t1 h1) t' h2
theorem mem_encT {l : List Tree} {q : A × Tree} (h : q ∈ encT (A := A) l) : q.2 ∈ l := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  exact ht
theorem TOk.pack {sep : List Bool} {ub : ℕ} {B : Body} {o : Outs S} {t : Tree} (h : TOk ub t) :
    ∀ q ∈ packSem A sep ub B o t, TOk ub q.2 := by
  intro q hq
  obtain ⟨a, -, r, hr, e1⟩ := mem_bindL hq
  obtain ⟨b, hb, r', hr', e2⟩ := mem_bindL hr
  obtain ⟨d, -, r'', hr'', e3⟩ := mem_bindL hr'
  rw [e1, e2, e3]
  exact (h.putsL _ (mem_encT hb)).putsL _ (mem_encT hr'')
theorem TOk.insSem {T ub : ℕ} {i : Ins} {t : Tree} (h : TOk ub t) :
    ∀ q ∈ insSem θ mu cb kinds T ub i t, TOk ub q.2 := by
  intro q hq
  cases i with
  | block q₁ q₂ B =>
    rw [Grp.insSem] at hq
    split_ifs at hq
    · obtain ⟨a, -, r, hr, e1⟩ := mem_bindL hq
      rw [e1]
      exact h.pack r hr
    · simp at hq
  | input part B => exact h.pack q hq
  | both k k' =>
    rw [Grp.insSem] at hq
    split_ifs at hq
    · rw [List.mem_singleton] at hq
      exact hq ▸ h
    · simp at hq
  | one k w =>
    rw [Grp.insSem] at hq
    split_ifs at hq
    · rw [List.mem_singleton] at hq
      exact hq ▸ h
    · simp at hq
  | role j tt slots keys =>
    rw [Grp.insSem] at hq
    split at hq
    · unfold roleSem at hq
      split_ifs at hq
      · obtain ⟨a, -, r, hr, e1⟩ := mem_bindL hq
        rw [e1]
        exact h.putsL _ (mem_encT hr)
      · simp at hq
    · simp at hq
def encG (T ub : ℕ) (t : Tree) : Tree := .cons (num T) (.cons (num ub) t)
theorem ex_kinds : ∃ (Fs : List Fm) (κ : ℕ), ∀ (j : ℕ) (z : Σ L : G.Law A, L.Ro), kinds[j]? = some z →
    ∃ F, Fs[j]? = some F ∧ ∀ (ub tt : ℕ) (slots keys : List (List (List Bool))) (t : Tree), TOk ub t →
      slots.length = (slList z.1 z.2).length →
      Does θ F (.cons (num ub) (.cons t (.cons (num tt) (.cons (keysT slots) (keysT keys)))))
        (roleSem θ z.1 z.2 ub (fun k => (tget k t).path) tt slots keys t)
        (κ * (tt * (ub + 1) + putCost ub slots + putCost ub keys + 1)) := by
  induction kinds with
  | nil => exact ⟨[], 0, fun j z h => by simp at h⟩
  | cons z₀ kinds ih =>
    obtain ⟨Fs, κ, h⟩ := ih
    obtain ⟨F, κ', h'⟩ := ex_role (θ := θ) z₀.1 z₀.2
    refine ⟨F :: Fs, max κ (2 * κ'), fun j z hj => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      refine ⟨F, rfl, fun ub tt slots keys t ht hs => ?_⟩
      refine (h' ub (fun k => (tget k t).path) tt slots keys t (fun k => (ht.path k).1) (fun k => (ht.path k).2) hs).mono ?_
      have h1 : (slots.map fun es => (es.map fun k => ub * 62 + k.length * 60 + 330).sum + 240).sum ≤ 2 * putCost ub slots := by
        unfold putCost
        rw [← List.sum_map_mul_left]
        refine List.sum_le_sum fun es _ => ?_
        have : (es.map fun k => ub * 62 + k.length * 60 + 330).sum ≤ (es.map fun k => ub * 90 + k.length * 60 + 330).sum :=
          List.sum_le_sum fun k _ => by omega
        omega
      change κ' * (_ + _ + putCost ub keys + 1) ≤ _
      refine le_trans ?_ (Nat.mul_le_mul_right _ (le_max_right κ (2 * κ')))
      rw [mul_comm 2 κ', mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      obtain ⟨F', h1, h2⟩ := h j z hj
      exact ⟨F', by simpa using h1, fun ub tt slots keys t ht hs => (h2 ub tt slots keys t ht hs).mono
        (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
theorem ex_ins (hc : (sepOf cb).length ≤ c) : ∃ F κ, ∀ (T ub : ℕ) (i : Ins) (t : Tree), InsOk S Q c kinds i → TOk ub t →
    Does θ F (.cons i.tree (encG T ub t)) ((insSem (S := S) θ mu cb kinds T ub i t).map (Prod.map id (encG T ub)))
      (κ * insCost T ub i) := by
  obtain ⟨Fs, κs, hFs⟩ := ex_sim (θ := θ) mu cb
  obtain ⟨κl, hκl⟩ := exists_simSem_length (θ := θ) mu cb
  obtain ⟨Fp, κp, hFp⟩ := ex_pack (A := A) (θ := θ) (S := S) (sepOf cb) c hc
  obtain ⟨Fi, κi, hFi⟩ := ex_inOuts (θ := θ) (S := S)
  obtain ⟨Fk, κk, hFk⟩ := ex_kinds (θ := θ) kinds
  set fBlock : Fm := lett (.cons .id (lett (.cons (.hd (.tl .id)) (.hd (.tl (.hd .id)))) Fs))
    (lett (.cons (.tl .id) (.cons (.hd (.tl (.tl (.hd .id)))) (.cons (.tl (.tl (.tl (.hd .id))))
      (.tl (.tl (.hd (.hd .id))))))) Fp) with hBlock
  set fInput : Fm := lett (.cons (Fi (.hd (.tl (.hd .id)))) (.cons (.hd (.tl (.tl .id))) (.cons (.tl (.tl (.tl .id)))
      (.tl (.tl (.hd .id)))))) Fp with hInput
  set fBoth : Fm := .ite (eqF (getF (.hd (.tl (.hd .id))) (.tl (.tl (.tl .id)))) (getF (.tl (.tl (.hd .id)))
      (.tl (.tl (.tl .id))))) (.tl (.tl (.tl .id))) .fail with hBoth
  set fOne : Fm := .ite (eqF (getF (.hd (.tl (.hd .id))) (.tl (.tl (.tl .id)))) (.tl (.tl (.hd .id))))
      (.tl (.tl (.tl .id))) .fail with hOne
  set fs : List Fm := fBlock :: fInput :: fBoth :: fOne :: Fk.map fun G =>
    lett (.cons (.hd (.tl (.tl .id))) (.cons (.tl (.tl (.tl .id))) (.tl (.hd .id)))) G with hfs
  set sw : ℕ := (kinds.length + 5) * (kinds.length + 10) with hsw
  refine ⟨.cons (.hd (.tl .id)) (.cons (.hd (.tl (.tl .id))) (switchF (.hd (.hd .id)) fs)),
    κs + κp * (κl + 2) + κi * 10 + κk + sw + 2000, fun T ub i t hi ht => ?_⟩
  set x : Tree := .cons i.tree (encG T ub t) with hx
  have gT : Gives θ (.hd (.tl .id)) x (num T) 3 := (Gives.id _).tl.hd
  have gU : Gives θ (.hd (.tl (.tl .id))) x (num ub) 4 := (Gives.id _).tl.tl.hd
  have gt : Gives θ (.tl (.tl (.tl .id))) x t 4 := (Gives.id _).tl.tl.tl
  have gpos : 1 ≤ insCost T ub i := by
    cases i <;> simp only [insCost, bodyCost] <;> omega
  suffices h : Does θ (switchF (.hd (.hd .id)) fs) x (insSem (S := S) θ mu cb kinds T ub i t)
      ((κs + κp * (κl + 2) + κi * 10 + κk + sw + 1900) * insCost T ub i) by
    refine ((Does.cons gT (Does.cons gU h)).replace ?_).mono ?_
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, one_mul]
      rfl
    · have : (κs + κp * (κl + 2) + κi * 10 + κk + sw + 2000) * insCost T ub i =
        (κs + κp * (κl + 2) + κi * 10 + κk + sw + 1900) * insCost T ub i + 100 * insCost T ub i := by ring
      omega
  cases i with
  | block q q' B =>
    obtain ⟨hq, hq'⟩ := hi
    have g0 : Gives θ (.hd (.hd .id)) x (num 0) 3 := (Gives.id _).hd.hd
    have e1 : Gives θ (.cons (.hd (.tl .id)) (.hd (.tl (.hd .id)))) x (.cons (num T) (.cons (num q) (num q'))) 8 :=
      (Gives.cons gT (Gives.id _).hd.tl.hd).mono (by omega)
    have e2 := Does.of_gives e1 (hFs T ⟨q, hq⟩ ⟨q', hq'⟩)
    have e3 := Does.letkT (G := lett (.cons (.tl .id) (.cons (.hd (.tl (.tl (.hd .id)))) (.cons (.tl (.tl (.tl (.hd .id))))
        (.tl (.tl (.hd (.hd .id))))))) Fp) (f := fun o => packSem A (sepOf cb) ub B o t)
      (d := 30 + κp * (κl * T + flen B.flags + B.kR.length + putCost ub B.kR + putCost ub B.kC + 1) + 2) e2 (by
        intro b hb
        obtain ⟨h1, h2⟩ := hκl T ⟨q, hq⟩ ⟨q', hq'⟩ b hb
        have e4 : Gives θ (.cons (.tl .id) (.cons (.hd (.tl (.tl (.hd .id)))) (.cons (.tl (.tl (.tl (.hd .id))))
            (.tl (.tl (.hd (.hd .id))))))) (.cons x (encO b.2)) (.cons (encO b.2) (.cons (num ub) (.cons t B.tree))) 30 :=
          (Gives.cons (Gives.id _).tl (Gives.cons (Gives.id _).hd.tl.tl.hd (Gives.cons (Gives.id _).hd.tl.tl.tl
            (Gives.id _).hd.hd.tl.tl))).mono (by omega)
        exact Does.of_gives e4 (hFp ub B b.2 t (κl * T) h1 h2))
    have e5 := switchF_does (θ := θ) g0 (fs := fs) (f := fBlock) rfl e3
    refine (e5.replace ?_).mono ?_
    · rw [insSem, dif_pos ⟨hq, hq'⟩]
    · simp only [insCost, bodyCost]
      set N := flen B.flags + B.kR.length + putCost ub B.kR + putCost ub B.kC + 1 with hN
      have h1 : κp * (κl * T + flen B.flags + B.kR.length + putCost ub B.kR + putCost ub B.kC + 1) ≤
          κp * ((κl + 2) * (T + N)) := by
        refine Nat.mul_le_mul_left _ ?_
        have : (κl + 2) * (T + N) = κl * T + κl * N + 2 * T + 2 * N := by ring
        rw [this]
        omega
      have h2 : κs * (T + 1) ≤ κs * (T + N) := Nat.mul_le_mul_left _ (by omega)
      have h3 : (κs + κp * (κl + 2) + κi * 10 + κk + sw + 1900) * (T + N) = κs * (T + N) + κp * ((κl + 2) * (T + N)) +
        κi * 10 * (T + N) + κk * (T + N) + sw * (T + N) + 1900 * (T + N) := by ring
      have h4 : 1 ≤ T + N := by omega
      omega
  | input part B =>
    have g0 : Gives θ (.hd (.hd .id)) x (num 1) 3 := (Gives.id _).hd.hd
    have e1 := hFi (.hd (.tl (.hd .id))) x part 4 (Gives.id _).hd.tl.hd
    have e2 := Gives.cons e1 (Gives.cons gU (Gives.cons gt (Gives.id (θ := θ) x).hd.tl.tl))
    have e3 := hFp ub B (inOuts (S := S) part) t part.length (fun j => by
        unfold inOuts
        split_ifs
        · exact le_rfl
        · simp) (fun j a ha => by
        unfold inOuts at ha
        split_ifs at ha
        · exact hi a ha
        · simp at ha)
    have e4 := Does.of_gives e2 e3
    have e5 := switchF_does (θ := θ) g0 (fs := fs) (f := fInput) rfl e4
    refine e5.mono ?_
    simp only [insCost, bodyCost]
    set N := flen B.flags + B.kR.length + putCost ub B.kR + putCost ub B.kC + 1 with hN
    have h1 : κp * (part.length + flen B.flags + B.kR.length + putCost ub B.kR + putCost ub B.kC + 1) ≤
        κp * ((κl + 2) * (part.length + N)) := by
      refine Nat.mul_le_mul_left _ ?_
      have : (κl + 2) * (part.length + N) = κl * (part.length + N) + 2 * part.length + 2 * N := by ring
      rw [this]
      omega
    have h3 : (κs + κp * (κl + 2) + κi * 10 + κk + sw + 1900) * (part.length + N) = κs * (part.length + N) +
      κp * ((κl + 2) * (part.length + N)) + κi * 10 * (part.length + N) + κk * (part.length + N) +
      sw * (part.length + N) + 1900 * (part.length + N) := by ring
    have h4 : 1 ≤ part.length + N := by omega
    have h5 : κi * (4 + 1) ≤ κi * 10 * (part.length + N) := by nlinarith
    omega
  | both k k' =>
    have g0 : Gives θ (.hd (.hd .id)) x (num 2) 3 := (Gives.id _).hd.hd
    have e1 := getF_gives (θ := θ) (x := x) (pf := .hd (.tl (.hd .id))) (p := ofBits k) (Gives.id _).hd.tl.hd gt
    have e2 := getF_gives (θ := θ) (x := x) (pf := .tl (.tl (.hd .id))) (p := ofBits k') (Gives.id _).hd.tl.tl gt
    have e3 := eqF_gives e1 e2
    rw [path_ofBits, path_ofBits, len_ofBits, len_ofBits] at e3
    have h1 : (tget k t).size ≤ 4 * ub + 1 := by
      obtain ⟨a1, a2⟩ := ht.path k
      rw [a1]
      exact (size_ofBits _).trans (by omega)
    have h2 : Does θ fBoth x (insSem (S := S) θ mu cb kinds T ub (.both k k') t) (300 * insCost T ub (.both k k')) := by
      simp only [insSem, insCost]
      by_cases h : tget k t = tget k' t
      · rw [if_pos h]
        have e4 : bit (decide (tget k t = tget k' t)) ≠ .nil := by simp [h, bit, one]
        exact (Does.ite_true e3 e4 gt).mono (by omega)
      · rw [if_neg h]
        have e4 : bit (decide (tget k t = tget k' t)) = .nil := by simp [h, bit]
        rw [e4] at e3
        exact (Does.ite_false e3 (Does.fail _)).mono (by omega)
    have e5 := switchF_does (θ := θ) g0 (fs := fs) (f := fBoth) rfl h2
    refine e5.mono ?_
    have h3 : (κs + κp * (κl + 2) + κi * 10 + κk + sw + 1900) * insCost T ub (.both k k') =
      κs * insCost T ub (.both k k') + κp * (κl + 2) * insCost T ub (.both k k') + κi * 10 * insCost T ub (.both k k') +
      κk * insCost T ub (.both k k') + sw * insCost T ub (.both k k') + 1900 * insCost T ub (.both k k') := by ring
    omega
  | one k w =>
    have g0 : Gives θ (.hd (.hd .id)) x (num 3) 3 := (Gives.id _).hd.hd
    have e1 := getF_gives (θ := θ) (x := x) (pf := .hd (.tl (.hd .id))) (p := ofBits k) (Gives.id _).hd.tl.hd gt
    have e3 := eqF_gives e1 (Gives.id (θ := θ) x).hd.tl.tl
    rw [path_ofBits, len_ofBits] at e3
    have h1 : (tget k t).size ≤ 4 * ub + 1 := by
      obtain ⟨a1, a2⟩ := ht.path k
      rw [a1]
      exact (size_ofBits _).trans (by omega)
    have h2 : Does θ fOne x (insSem (S := S) θ mu cb kinds T ub (.one k w) t) (300 * insCost T ub (.one k w)) := by
      simp only [insSem, insCost]
      by_cases h : tget k t = ofBits w
      · rw [if_pos h]
        have e4 : bit (decide (tget k t = x.hd.tl.tl)) ≠ .nil := by
          have : tget k t = x.hd.tl.tl := h
          simp [this, bit, one]
        exact (Does.ite_true e3 e4 gt).mono (by omega)
      · rw [if_neg h]
        have e4 : bit (decide (tget k t = x.hd.tl.tl)) = .nil := by
          have : ¬ tget k t = x.hd.tl.tl := h
          simp [this, bit]
        rw [e4] at e3
        exact (Does.ite_false e3 (Does.fail _)).mono (by omega)
    have e5 := switchF_does (θ := θ) g0 (fs := fs) (f := fOne) rfl h2
    refine e5.mono ?_
    have h3 : (κs + κp * (κl + 2) + κi * 10 + κk + sw + 1900) * insCost T ub (.one k w) =
      κs * insCost T ub (.one k w) + κp * (κl + 2) * insCost T ub (.one k w) + κi * 10 * insCost T ub (.one k w) +
      κk * insCost T ub (.one k w) + sw * insCost T ub (.one k w) + 1900 * insCost T ub (.one k w) := by ring
    omega
  | role j tt slots keys =>
    obtain ⟨z, hz, hsl⟩ := hi
    obtain ⟨G, hG, hG'⟩ := hFk j z hz
    have hj : j < kinds.length := by
      by_contra h
      rw [List.getElem?_eq_none (not_lt.1 h)] at hz
      simp at hz
    have g0 : Gives θ (.hd (.hd .id)) x (num (4 + j)) 3 := (Gives.id _).hd.hd
    have e1 := Gives.cons gU (Gives.cons gt (Gives.id (θ := θ) x).hd.tl)
    have e2 := Does.of_gives e1 (hG' ub tt slots keys t ht hsl)
    have hf : fs[4 + j]? = some (lett (.cons (.hd (.tl (.tl .id))) (.cons (.tl (.tl (.tl .id))) (.tl (.hd .id)))) G) := by
      rw [hfs, add_comm]
      simp [hG]
    have e5 := switchF_does (θ := θ) g0 (fs := fs) hf e2
    refine (e5.replace ?_).mono ?_
    · rw [insSem, hz]
    · simp only [insCost]
      set N := tt * (ub + 1) + putCost ub slots + putCost ub keys + 1 with hN
      have h1 : (4 + j + 1) * (3 + (4 + j) + 1) ≤ sw * N := by
        have h2 : (4 + j + 1) * (3 + (4 + j) + 1) ≤ sw := Nat.mul_le_mul (by omega) (by omega)
        have h3 : 1 ≤ N := by omega
        nlinarith
      have h3 : (κs + κp * (κl + 2) + κi * 10 + κk + sw + 1900) * N = κs * N + κp * (κl + 2) * N + κi * 10 * N + κk * N +
        sw * N + 1900 * N := by ring
      have h4 : 1 ≤ N := by omega
      omega
variable (θ) in
noncomputable def scriptSem (T ub : ℕ) (l : List Ins) (t : Tree) : List (A × Tree) :=
  foldL (insSem (S := S) θ mu cb kinds T ub) l t
theorem ex_group (hc : (sepOf cb).length ≤ c) : ∃ F κ, ∀ (bT bub : List Bool) (l : List Ins),
    (∀ i ∈ l, InsOk S Q c kinds i) →
    Does θ F (scriptT bT bub l) ((scriptSem (S := S) θ mu cb kinds (bval bT) (bval bub) l .nil).map
      (Prod.map id (encG (bval bT) (bval bub))))
      (κ * ((bT.length + 1) * (bval bT + 1) + (bub.length + 1) * (bval bub + 1) +
        (l.map (insCost (bval bT) (bval bub))).sum + l.length)) := by
  obtain ⟨F, κ, hF⟩ := ex_ins (θ := θ) mu cb kinds hc
  refine ⟨foldF F (.cons (unF (.hd (.hd .id))) (.cons (unF (.tl (.hd .id))) (.quote .nil))) (.tl .id), κ + 300,
    fun bT bub l hl => ?_⟩
  have g1 : Gives θ (.hd (.hd .id)) (scriptT bT bub l) (ofBits bT) 3 := (Gives.id _).hd.hd
  have g2 : Gives θ (.tl (.hd .id)) (scriptT bT bub l) (ofBits bub) 3 := (Gives.id _).hd.tl
  have h0 := Gives.cons (unF_gives g1) (Gives.cons (unF_gives g2) (Gives.quote .nil (scriptT bT bub l)))
  have h1 := foldT (θ := θ) (A := A) (encE := Ins.tree) (xs := l) (enc := encG (bval bT) (bval bub)) (s₀ := .nil)
    (f := insSem (S := S) θ mu cb kinds (bval bT) (bval bub)) (Inv := fun _ t => TOk (bval bub) t)
    (d := fun i => κ * insCost (bval bT) (bval bub) i) (step := F) (l := .tl .id) (x := scriptT bT bub l) h0
    (Gives.id _).tl (fun i _ t hi ht => ⟨hF _ _ i t (hl i hi) ht, fun q hq => ht.insSem mu cb kinds q hq⟩) (tOk_nil _)
  refine h1.mono ?_
  have h2 : ∀ l : List Ins, (l.map fun i => κ * insCost (bval bT) (bval bub) i + 30).sum =
      κ * (l.map (insCost (bval bT) (bval bub))).sum + 30 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring
  rw [h2]
  set P := (bT.length + 1) * (bval bT + 1) with hP
  set R := (bub.length + 1) * (bval bub + 1) with hR
  set Sm := (l.map (insCost (bval bT) (bval bub))).sum
  have p1 : bT.length * (bval bT * 62 + 130) ≤ 130 * P := by rw [hP]; nlinarith
  have p2 : bub.length * (bval bub * 62 + 130) ≤ 130 * R := by rw [hR]; nlinarith
  have p3 : 1 ≤ P := Nat.succ_le_of_lt (by positivity)
  have p4 : (κ + 300) * (P + R + Sm + l.length) = κ * (P + R + l.length) + κ * Sm + 300 * (P + R + Sm + l.length) := by ring
  omega
end group
end Nc.Grp
end

-- Nc.Grp.SumPut
section
namespace Nc.Grp
open NS1 NS1.Tree Finset
def putsAll (ub : ℕ) : List (List (List Bool) × List Bool) → Tree → Tree
  | [], t => t
  | p :: r, t => putsAll ub r (putAll p.1 (fun i => uwBits (unitsOf ub p.2 i)) t)
theorem putsL_eq {ub : ℕ} (hub : 0 < ub) (P : List (List (List Bool) × List Bool)) (t : Tree) :
    putsL ub (P.map Prod.fst) (P.map fun p => p.2 ++ [true]) t =
      if ∀ p ∈ P, ucount ub p.2 = p.1.length then [putsAll ub P t] else [] := by
  induction P generalizing t with
  | nil => simp [putsL, putsAll]
  | cons p P ih =>
    rw [List.map_cons, List.map_cons, putsL, List.headD_cons, List.tail_cons, putL_eq hub]
    by_cases hp : ucount ub p.2 = p.1.length
    · rw [if_pos hp, List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
      by_cases hP : ∀ p ∈ P, ucount ub p.2 = p.1.length
      · rw [if_pos hP, if_pos (by
          intro p' hp'
          rcases List.mem_cons.1 hp' with rfl | hp'
          · exact hp
          · exact hP p' hp')]
        rfl
      · rw [if_neg hP, if_neg fun h => hP fun p' hp' => h p' (List.mem_cons_of_mem _ hp')]
    · rw [if_neg hp, if_neg fun h => hp (h p List.mem_cons_self)]
      rfl
theorem tget_putsAll_not {ub : ℕ} {P : List (List (List Bool) × List Bool)} (hP : (P.flatMap Prod.fst).Nodup)
    {k : List Bool} (hk : k ∉ P.flatMap Prod.fst) (t : Tree) : tget k (putsAll ub P t) = tget k t := by
  induction P generalizing t with
  | nil => rfl
  | cons p P ih =>
    rw [List.flatMap_cons, List.nodup_append] at hP
    rw [List.flatMap_cons, List.mem_append, not_or] at hk
    rw [putsAll, ih hP.2.1 hk.2, tget_putAll _ hP.1, if_neg hk.1]
theorem tget_putsAll {ub : ℕ} {P : List (List (List Bool) × List Bool)} (hP : (P.flatMap Prod.fst).Nodup)
    {p : List (List Bool) × List Bool} (hp : p ∈ P) {i : ℕ} {k : List Bool} (hk : p.1[i]? = some k) (t : Tree) :
    tget k (putsAll ub P t) = ofBits (uwBits (unitsOf ub p.2 i)) := by
  induction P generalizing t with
  | nil => simp at hp
  | cons p' P ih =>
    rw [List.flatMap_cons, List.nodup_append] at hP
    rw [putsAll]
    rcases List.mem_cons.1 hp with rfl | hp
    · have hmem : k ∈ p.1 := List.mem_of_getElem? hk
      have hnot : k ∉ P.flatMap Prod.fst := fun h => hP.2.2 k hmem k h rfl
      rw [tget_putsAll_not hP.2.1 hnot, tget_putAll _ hP.1, if_pos hmem]
      congr 3
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hk
      exact hP.1.idxOf_getElem i hi
    · exact ih hP.2.1 hp _
theorem TOk.putAll {ub : ℕ} {keys : List (List Bool)} {u : ℕ → List Bool} (hu : ∀ i, (u i).length ≤ ub) {t : Tree}
    (h : TOk ub t) : TOk ub (putAll keys u t) := by
  induction keys generalizing u t with
  | nil => exact h
  | cons k ks ih => exact ih (fun i => hu (i + 1)) (h.tset k _ (hu 0))
theorem length_uwBits_le {ub : ℕ} (w : UW ub) : (uwBits w).length ≤ ub := by
  cases w with
  | none => exact Nat.zero_le _
  | some w => simp [uwBits]
theorem TOk.putsAll {ub : ℕ} {P : List (List (List Bool) × List Bool)} {t : Tree} (h : TOk ub t) :
    TOk ub (Grp.putsAll ub P t) := by
  induction P generalizing t with
  | nil => exact h
  | cons p P ih => exact ih (h.putAll fun i => length_uwBits_le _)
theorem filter_finRange {U c : ℕ} (h : c ≤ U) :
    (List.finRange U).filter (fun k => k.1 < c) = List.ofFn fun i : Fin c => Fin.castLE h i := by
  have h1 : Function.Injective (List.map (Fin.val : Fin U → ℕ)) := List.map_injective_iff.2 Fin.val_injective
  apply h1
  have h2 : ((List.finRange U).filter (fun k => k.1 < c)).map Fin.val = (List.range U).filter (fun k => k < c) := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map]
    rfl
  have h3 : (List.range U).filter (fun k => k < c) = List.range c := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.range_add, List.filter_append]
    have e1 : (List.range c).filter (fun k => k < c) = List.range c :=
      List.filter_eq_self.2 fun k hk => by simpa using hk
    have e2 : ((List.range d).map (c + ·)).filter (fun k => k < c) = [] :=
      List.filter_eq_nil_iff.2 fun k hk => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hk
        simp
    rw [e1, e2, List.append_nil]
  rw [h2, h3, List.map_ofFn]
  apply List.ext_getElem
  · simp
  · intro i h4 h5
    simp
variable {A : Type} [CommRing A] {θ : List Bool → A}
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {c : ℕ}
  {mu : Letter S Unit Γ → Matrix Q Q A} {cb : Option Γ → Fin c → Bool} {kinds : List (Σ L : G.Law A, L.Ro)}
theorem sumL_script_cons (T ub : ℕ) (i : Ins) (l : List Ins) (t : Tree) (Ψ : Tree → A) :
    sumL (scriptSem (S := S) θ mu cb kinds T ub (i :: l) t) Ψ = sumL (insSem (S := S) θ mu cb kinds T ub i t) fun t' =>
      sumL (scriptSem (S := S) θ mu cb kinds T ub l t') Ψ := by
  rw [scriptSem, foldL, sumL_bindL]
  rfl
theorem sumL_script_nil (T ub : ℕ) (t : Tree) (Ψ : Tree → A) :
    sumL (scriptSem (S := S) θ mu cb kinds T ub [] t) Ψ = Ψ t := by
  rw [scriptSem, foldL, sumL_single]
theorem sumL_script_append (T ub : ℕ) (l l' : List Ins) (t : Tree) (Ψ : Tree → A) :
    sumL (scriptSem (S := S) θ mu cb kinds T ub (l ++ l') t) Ψ =
      sumL (scriptSem (S := S) θ mu cb kinds T ub l t) fun t' =>
        sumL (scriptSem (S := S) θ mu cb kinds T ub l' t') Ψ :=
  foldL_append _ _ _ _ _
theorem sumL_boths {ι : Type} (T ub : ℕ) (ks : List ι) (f g : ι → List Bool) (t : Tree) (Ψ : Tree → A) :
    sumL (scriptSem (S := S) θ mu cb kinds T ub (ks.map fun k => Ins.both (f k) (g k)) t) Ψ =
      if ∀ k ∈ ks, tget (f k) t = tget (g k) t then Ψ t else 0 := by
  induction ks with
  | nil => simp [sumL_script_nil]
  | cons k ks ih =>
    rw [List.map_cons, sumL_script_cons, insSem]
    by_cases h : tget (f k) t = tget (g k) t
    · rw [if_pos h, sumL_single, ih]
      by_cases h' : ∀ k ∈ ks, tget (f k) t = tget (g k) t
      · rw [if_pos h', if_pos (by
          intro k' hk'
          rcases List.mem_cons.1 hk' with rfl | hk'
          · exact h
          · exact h' k' hk')]
      · rw [if_neg h', if_neg fun h1 => h' fun k' hk' => h1 k' (List.mem_cons_of_mem _ hk')]
    · rw [if_neg h, sumL_nil, if_neg fun h1 => h (h1 k List.mem_cons_self)]
end Nc.Grp
end

-- Nc.Grp.SumBase
section
namespace Nc.Grp
open NS1 NS1.Tree Finset Nc.G Nc.Cut
variable {A : Type} [CommRing A] {θ : List Bool → A}
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
  {A' K E U0 U1 ub c T : ℕ} {Gr : Type} [DecidableEq Gr]
  {mu : Letter S Unit Γ → Matrix Q Q A} {cb : Option Γ → Fin c → Bool} {kinds : List (Σ L : G.Law A, L.Ro)}
  {F : Type} [CommRing F] {M : Sys F (K + K + A') E} {q : Fin (K + 1) → Q} {x : Fin K → List Γ}
  {ρ : Option S → Fin (K + K) → RowData (K + K)} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
  {o : M.N → Fin U1} {grp : Fin (K + K + A') → Gr} {g : Gr}
  {key : Cell M U0 U1 → List Bool} {dkey : Fin (K + K) × Fin U0 → List Bool}
def Rep (ub : ℕ) (key : Cell M U0 U1 → List Bool) (t : Tree) (σ : Cell M U0 U1 → UW ub) : Prop :=
  TOk ub t ∧ ∀ c, tget (key c) t = ofBits (uwBits (σ c))
noncomputable def tapeEquiv (S : Type) [Fintype S] [DecidableEq S] : Fin (nT S) ≃ Option S :=
  List.Nodup.getEquivOfForallMemList (tapes S) (Finset.nodup_toList _) fun s => Finset.mem_toList.2 (mem_univ s)
theorem tapeEquiv_apply (i : Fin (nT S)) : tapeEquiv S i = (tapes S).get i := rfl
theorem joined_tapes (X : Option S → List Γ) :
    joined (code cb) (sepOf cb) (fun i : Fin (nT S) => X ((tapes S).get i)) = strOf cb X := by
  have h1 : (List.ofFn fun i : Fin (nT S) => (X ((tapes S).get i)).flatMap (code cb) ++ sepOf cb) =
      (tapes S).map fun s => (X s).flatMap (code cb) ++ sepOf cb := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp
  rw [joined, h1, strOf, joinSeg, bitsOf, ← List.flatMap_def, List.flatMap_assoc]
  refine List.flatMap_congr fun s _ => ?_
  rw [List.flatMap_append, List.flatMap_map]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl
theorem flags_rowOk {m : ℕ} {d : RowData m} (hd : d.1 = false → d.2.1 ≤ d.2.2) (X : Fin m → List Γ) :
    (∀ b, okFlag (rowFlag d b) (decide (X b ≠ [])) = true) ↔ RowOk d X := by
  unfold RowOk
  by_cases h : d.1 = true
  · rw [if_pos h]
    refine forall_congr' fun b => ?_
    simp [rowFlag, h, okFlag]
  · rw [if_neg h]
    have h' : d.1 = false := by simpa using h
    have hle := hd h'
    constructor
    · intro hb
      refine ⟨?_, ?_, fun b hXb => ?_⟩
      · have := hb d.2.1
        simpa [rowFlag, h', okFlag] using this
      · have := hb d.2.2
        simpa [rowFlag, h', okFlag] using this
      · have := hb b
        by_cases e1 : b = d.2.1 ∨ b = d.2.2
        · rcases e1 with rfl | rfl
          · exact ⟨le_rfl, hle⟩
          · exact ⟨hle, le_rfl⟩
        · by_cases e2 : d.2.1 ≤ b ∧ b ≤ d.2.2
          · exact e2
          · simp [rowFlag, h', e1, e2, okFlag, hXb] at this
    · rintro ⟨h1, h2, h3⟩ b
      by_cases e1 : b = d.2.1 ∨ b = d.2.2
      · have : X b ≠ [] := by
          rcases e1 with rfl | rfl
          · exact h1
          · exact h2
        simp [rowFlag, h', e1, okFlag, this]
      · by_cases e2 : d.2.1 ≤ b ∧ b ≤ d.2.2
        · simp [rowFlag, h', e1, e2, okFlag]
        · have : X b = [] := by
            by_contra hne
            exact e2 (h3 b hne)
          simp [rowFlag, h', e1, e2, okFlag, this]
theorem sum_pi_pi_coe {ι κ β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq β]
    (s : Finset β) (f : (ι → κ → β) → A) :
    ∑ x ∈ Fintype.piFinset fun _ : ι => Fintype.piFinset fun _ : κ => s, f x =
      ∑ x : ι → κ → s, f fun i j => (x i j : β) := by
  symm
  refine Finset.sum_bij (fun (x : ι → κ → s) _ => fun i j => (x i j : β)) ?_ ?_ ?_ ?_
  · intro x _
    exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => (x i j).2
  · intro x _ y _ h
    funext i j
    exact Subtype.ext (congrFun (congrFun h i) j)
  · intro y hy
    exact ⟨fun i j => ⟨y i j, Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hy i) j⟩, Finset.mem_univ _, rfl⟩
  · intro x _
    rfl
abbrev Segs (S Γ : Type) [Fintype Γ] [DecidableEq Γ] (m T : ℕ) := Option S → Fin m → Wt Γ T
def Segs.words {m : ℕ} (X : Segs S Γ m T) : Option S → Fin m → List Γ := fun s b => (X s b : List Γ)
noncomputable def kRl (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (key : Cell M U0 U1 → List Bool) (p b : Fin (K + K)) :
    List (List Bool) := ((List.finRange U0).filter fun k => k.1 < (n p b).1).map fun k =>
  key (Fin.castAdd A' p, .init p b k)
noncomputable def kCl (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (key : Cell M U0 U1 → List Bool)
    (dkey : Fin (K + K) × Fin U0 → List Bool) (p b : Fin (K + K)) :
    List (List Bool) := ((List.finRange U0).filter fun k => k.1 < (n b p).1).map fun k =>
  if b = p then dkey (p, k) else key (Fin.castAdd A' p, .init b p k)
noncomputable def PR (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (key : Cell M U0 U1 → List Bool)
    (cb : Option Γ → Fin c → Bool) (p : Fin (K + K)) (R : Option S → Fin (K + K) → List Γ) :
    List (List (List Bool) × List Bool) := List.ofFn fun b => (kRl n key p b, strOf cb fun s => R s b)
noncomputable def PC (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (key : Cell M U0 U1 → List Bool)
    (dkey : Fin (K + K) × Fin U0 → List Bool) (cb : Option Γ → Fin c → Bool) (p : Fin (K + K))
    (C : Option S → Fin (K + K) → List Γ) :
    List (List (List Bool) × List Bool) := List.ofFn fun b => (kCl n key dkey p b, strOf cb fun s => C s b)
theorem sum_segs_equiv {m : ℕ} (f : (Fin (nT S) → Fin m → Wt Γ T) → A) :
    ∑ X, f X = ∑ X : Segs S Γ m T, f fun i => X ((tapes S).get i) :=
  Fintype.sum_equiv ((tapeEquiv S).arrowCongr (Equiv.refl _)) _ _ fun X => by
    congr 1
    funext i
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    rw [← tapeEquiv_apply, Equiv.symm_apply_apply]
theorem forall_tapes {p : Option S → Prop} : (∀ i : Fin (nT S), p ((tapes S).get i)) ↔ ∀ s, p s := by
  constructor
  · intro h s
    obtain ⟨i, rfl⟩ := (tapeEquiv S).surjective s
    exact h i
  · intro h i
    exact h _
open Classical in
theorem sumL_pack (hub : 0 < ub) (hK : 0 < K + K) {p : Fin (K + K)}
    (hρ : ∀ s, (ρ s p).1 = false → (ρ s p).2.1 ≤ (ρ s p).2.2) {wl rl : Option S → List Γ}
    (hwl : ∀ s, (wl s).length ≤ T) (hrl : ∀ s, (rl s).length ≤ T) {out : Outs S}
    (h1 : ∀ i, out (Fin.castAdd (nT S) i) = ((wl ((tapes S).get i)).map (code cb)).reverse)
    (h2 : ∀ i, out (Fin.natAdd (nT S) i) = ((rl ((tapes S).get i)).map (code cb)).reverse) (t : Tree) (Ψ : Tree → A) :
    sumL (packSem A (sepOf cb) ub (bodyOf ρ n key dkey p) out t) Ψ =
      ∑ R : Segs S Γ (K + K) T, ∑ C : Segs S Γ (K + K) T,
        if (∀ s, cat (R.words s) = wl s) ∧ (∀ s, cat (C.words s) = rl s) ∧ (∀ s, RowOk (ρ s p) (R.words s)) ∧
          (∀ b, ucount ub (strOf cb fun s => R.words s b) = n p b) ∧
          (∀ b, ucount ub (strOf cb fun s => C.words s b) = n b p) then
          Ψ (putsAll ub (PC n key dkey cb p C.words) (putsAll ub (PR n key cb p R.words) t)) else 0 := by
  have hm : (bodyOf ρ n key dkey p).kR.length = K + K := by simp [bodyOf]
  have hrep : List.replicate (K + K) [true] = (List.ofFn fun _ : Fin (K + K) => [true]).reverse := by
    rw [List.ofFn_const, List.reverse_replicate]
  have hflags : ∀ i : Fin (nT S), (bodyOf ρ n key dkey p).flags.getD i.rev [] =
      (List.ofFn fun b => rowFlag (ρ ((tapes S).get i.rev) p) b).reverse := by
    intro i
    have hlt : (i.rev : ℕ) < (bodyOf ρ n key dkey p).flags.length := by
      simp only [bodyOf, List.length_map]
      exact i.rev.2
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [bodyOf, List.getElem_map]
    rfl
  have eR : itemsR (bodyOf ρ n key dkey p).flags out = List.ofFn fun i : Fin (nT S) =>
      ((List.ofFn fun b => rowFlag (ρ ((tapes S).get i.rev) p) b).reverse,
        ((wl ((tapes S).get i.rev)).map (code cb)).reverse) := by
    rw [itemsR]
    congr 1
    funext i
    rw [hflags, h1]
  have eC : itemsC (K + K) out = List.ofFn fun i : Fin (nT S) =>
      ((List.ofFn fun _ : Fin (K + K) => 2).reverse, ((rl ((tapes S).get i.rev)).map (code cb)).reverse) := by
    rw [itemsC]
    congr 1
    funext i
    rw [h2, List.ofFn_const, List.reverse_replicate]
  have hlenR : ∀ b, (kRl n key p b).length = n p b := by
    intro b
    rw [kRl, List.length_map, filter_finRange (by have := (n p b).2; omega), List.length_ofFn]
  have hlenC : ∀ b, (kCl n key dkey p b).length = n b p := by
    intro b
    rw [kCl, List.length_map, filter_finRange (by have := (n b p).2; omega), List.length_ofFn]
  rw [packSem, hm, hrep, sumL_bindL, eR,
    sumL_segs (sepOf cb) hK (code cb) T (fun i b => rowFlag (ρ ((tapes S).get i) p) b) (fun i => wl ((tapes S).get i))
      (fun i => hwl _), sum_segs_equiv]
  refine Finset.sum_congr rfl fun R _ => ?_
  have cR : (∀ i : Fin (nT S), CutOk (fun b => rowFlag (ρ ((tapes S).get i) p) b) (wl ((tapes S).get i))
      fun b => (R ((tapes S).get i) b : List Γ)) ↔ (∀ s, cat (R.words s) = wl s) ∧ ∀ s, RowOk (ρ s p) (R.words s) := by
    rw [forall_tapes (p := fun s => CutOk (fun b => rowFlag (ρ s p) b) (wl s) fun b => (R s b : List Γ)), ← forall_and]
    refine forall_congr' fun s => ?_
    unfold CutOk
    rw [flags_rowOk (hρ s)]
    rfl
  by_cases hR : (∀ s, cat (R.words s) = wl s) ∧ ∀ s, RowOk (ρ s p) (R.words s)
  swap
  · rw [if_neg fun h => hR (cR.1 h)]
    symm
    refine Finset.sum_eq_zero fun C _ => if_neg fun h => hR ⟨h.1, h.2.2.1⟩
  rw [if_pos (cR.2 hR), List.reverse_reverse, sumL_bindL]
  have sR : (List.ofFn fun b => joined (code cb) (sepOf cb) (fun i : Fin (nT S) => (R ((tapes S).get i) b : List Γ)) ++ [true]) =
      (PR n key cb p R.words).map fun z => z.2 ++ [true] := by
    rw [PR, List.map_ofFn]
    congr 1
    funext b
    show _ = strOf cb (fun s => R.words s b) ++ [true]
    rw [← joined_tapes]
    rfl
  have kR : (bodyOf ρ n key dkey p).kR = (PR n key cb p R.words).map Prod.fst := by
    rw [PR, List.map_ofFn]
    rfl
  rw [sR, kR, putsL_eq hub]
  have cR2 : (∀ z ∈ PR n key cb p R.words, ucount ub z.2 = z.1.length) ↔
      ∀ b, ucount ub (strOf cb fun s => R.words s b) = n p b := by
    rw [PR, List.forall_mem_ofFn_iff]
    refine forall_congr' fun b => ?_
    rw [hlenR]
  by_cases hR2 : ∀ b, ucount ub (strOf cb fun s => R.words s b) = n p b
  swap
  · rw [if_neg fun h => hR2 (cR2.1 h)]
    symm
    refine Finset.sum_eq_zero fun C _ => if_neg fun h => hR2 h.2.2.2.1
  rw [if_pos (cR2.2 hR2)]
  simp only [encT, List.map_cons, List.map_nil, sumL_single]
  rw [sumL_bindL, eC, sumL_segs (sepOf cb) hK (code cb) T (fun _ _ => 2) (fun i => rl ((tapes S).get i))
    (fun i => hrl _), sum_segs_equiv]
  refine Finset.sum_congr rfl fun C _ => ?_
  have cC : (∀ i : Fin (nT S), CutOk (fun _ => 2) (rl ((tapes S).get i)) fun b => (C ((tapes S).get i) b : List Γ)) ↔
      ∀ s, cat (C.words s) = rl s := by
    rw [forall_tapes (p := fun s => CutOk (fun _ => 2) (rl s) fun b => (C s b : List Γ))]
    refine forall_congr' fun s => ?_
    unfold CutOk
    refine and_iff_left fun b => ?_
    simp [okFlag]
  by_cases hC : ∀ s, cat (C.words s) = rl s
  swap
  · rw [if_neg fun h => hC (cC.1 h), if_neg fun h => hC h.2.1]
  rw [if_pos (cC.2 hC), List.reverse_reverse]
  have sC : (List.ofFn fun b => joined (code cb) (sepOf cb) (fun i : Fin (nT S) => (C ((tapes S).get i) b : List Γ)) ++ [true]) =
      (PC n key dkey cb p C.words).map fun z => z.2 ++ [true] := by
    rw [PC, List.map_ofFn]
    congr 1
    funext b
    show _ = strOf cb (fun s => C.words s b) ++ [true]
    rw [← joined_tapes]
    rfl
  have kC : (bodyOf ρ n key dkey p).kC = (PC n key dkey cb p C.words).map Prod.fst := by
    rw [PC, List.map_ofFn]
    rfl
  rw [sC, kC, putsL_eq hub]
  have cC2 : (∀ z ∈ PC n key dkey cb p C.words, ucount ub z.2 = z.1.length) ↔
      ∀ b, ucount ub (strOf cb fun s => C.words s b) = n b p := by
    rw [PC, List.forall_mem_ofFn_iff]
    refine forall_congr' fun b => ?_
    rw [hlenC]
  by_cases hC2 : ∀ b, ucount ub (strOf cb fun s => C.words s b) = n b p
  · rw [if_pos (cC2.2 hC2), if_pos ⟨hR.1, hC, hR.2, hR2, hC2⟩]
    simp only [List.map_cons, List.map_nil, sumL_single]
  · rw [if_neg fun h => hC2 (cC2.1 h), if_neg fun h => hC2 h.2.2.2.2]
    rfl
end Nc.Grp
end

-- Nc.Grp.StepBase
section
namespace Nc.Grp
open NS1 NS1.Tree Finset Nc.G Nc.Cut
variable {A : Type} [CommRing A] {θ : List Bool → A}
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
  {A' K E U0 U1 ub c T : ℕ} {Gr : Type} [DecidableEq Gr]
  {mu : Letter S Unit Γ → Matrix Q Q A} {cb : Option Γ → Fin c → Bool} {kinds : List (Σ L : G.Law A, L.Ro)}
  {M : Sys A (K + K + A') E} {q : Fin (K + 1) → Q} {x : Fin K → List Γ}
  {ρ : Option S → Fin (K + K) → RowData (K + K)} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
  {o : M.N → Fin U1} {grp : Fin (K + K + A') → Gr} {g : Gr}
  {key : Cell M U0 U1 → List Bool} {dkey : Fin (K + K) × Fin U0 → List Bool}
theorem ofBits_injective : Function.Injective ofBits := by
  intro v w h
  rw [← path_ofBits v, h, path_ofBits]
variable (θ mu cb kinds T key) in
def StepOK (I : List Ins) (s : WStep A (Cell M U0 U1) (UW ub)) : Prop :=
  ∀ (t : Tree) (σ : Cell M U0 U1 → UW ub) (Ψ : Tree → A) (Ψ' : (Cell M U0 U1 → UW ub) → A), Rep ub key t σ →
    (∀ t' σ', Rep ub key t' σ' → Ψ t' = Ψ' σ') →
    sumL (scriptSem (S := S) θ mu cb kinds T ub I t) Ψ = ∑ ω ∈ s.Om, s.w ω σ * Ψ' (ovr s.wr (s.v ω σ) σ)
theorem mem_kRl {p b : Fin (K + K)} {k : List Bool} :
    k ∈ kRl n key p b ↔ ∃ i : Fin U0, i.1 < (n p b).1 ∧ k = key (Fin.castAdd A' p, .init p b i) := by
  simp only [kRl, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
theorem mem_kCl {p b : Fin (K + K)} {k : List Bool} :
    k ∈ kCl n key dkey p b ↔ ∃ i : Fin U0, i.1 < (n b p).1 ∧
      k = if b = p then dkey (p, i) else key (Fin.castAdd A' p, .init b p i) := by
  simp only [kCl, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
theorem getElem_map_filter {U d : ℕ} (h : d ≤ U) (f : Fin U → List Bool) (i : Fin U) (hi : i.1 < d) :
    (((List.finRange U).filter fun k => k.1 < d).map f)[i.1]? = some (f i) := by
  rw [filter_finRange h, List.map_ofFn, List.getElem?_eq_getElem (by simpa using hi)]
  simp
section keys
variable (hkey : Function.Injective (Sum.elim key dkey))
include hkey
theorem key_injective : Function.Injective key := fun a b h => by
  have := hkey (a₁ := Sum.inl a) (a₂ := Sum.inl b) h
  simpa using this
theorem dkey_injective : Function.Injective dkey := fun a b h => by
  have := hkey (a₁ := Sum.inr a) (a₂ := Sum.inr b) h
  simpa using this
theorem key_ne_dkey (a : Cell M U0 U1) (b : Fin (K + K) × Fin U0) : key a ≠ dkey b := fun h => by
  have := hkey (a₁ := Sum.inl a) (a₂ := Sum.inr b) h
  simp at this
theorem nodup_PR (p : Fin (K + K)) (R : Option S → Fin (K + K) → List Γ) :
    ((PR n key cb p R).flatMap Prod.fst).Nodup := by
  have hk := key_injective hkey
  rw [PR, List.ofFn_eq_map, List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun b _ => ?_, (List.nodup_finRange _).imp fun {b b'} hb => ?_⟩
  · refine ((List.nodup_finRange _).filter _).map fun i j h => ?_
    have := hk h
    simpa using this
  · rw [Function.onFun, List.disjoint_left]
    intro k hk1 hk2
    obtain ⟨i, -, rfl⟩ := mem_kRl.1 hk1
    obtain ⟨j, -, h⟩ := mem_kRl.1 hk2
    have := hk h
    simp only [Prod.mk.injEq, true_and, G.Uid.init.injEq] at this
    exact hb this.1
theorem nodup_PC (p : Fin (K + K)) (C : Option S → Fin (K + K) → List Γ) :
    ((PC n key dkey cb p C).flatMap Prod.fst).Nodup := by
  have hk := key_injective hkey
  have hd := dkey_injective hkey
  rw [PC, List.ofFn_eq_map, List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun b _ => ?_, (List.nodup_finRange _).imp fun {b b'} hb => ?_⟩
  · refine ((List.nodup_finRange _).filter _).map fun i j h => ?_
    by_cases hbp : b = p
    · simp only [hbp, if_true] at h
      have := hd h
      simpa using this
    · simp only [hbp, if_false] at h
      have := hk h
      simpa using this
  · rw [Function.onFun, List.disjoint_left]
    intro k hk1 hk2
    obtain ⟨i, -, h1⟩ := mem_kCl.1 hk1
    obtain ⟨j, -, h2⟩ := mem_kCl.1 hk2
    rw [h1] at h2
    by_cases hbp : b = p
    · have hbp' : b' ≠ p := fun h => hb (hbp.trans h.symm)
      rw [if_pos hbp, if_neg hbp'] at h2
      exact key_ne_dkey hkey _ _ h2.symm
    · rw [if_neg hbp] at h2
      by_cases hbp' : b' = p
      · rw [if_pos hbp'] at h2
        exact key_ne_dkey hkey _ _ h2
      · rw [if_neg hbp'] at h2
        have := hk h2
        simp only [Prod.mk.injEq, true_and, G.Uid.init.injEq] at this
        exact hb this.1
theorem mem_PR {p : Fin (K + K)} {R : Option S → Fin (K + K) → List Γ} {k : List Bool} :
    k ∈ (PR n key cb p R).flatMap Prod.fst ↔ ∃ b, ∃ i : Fin U0, i.1 < (n p b).1 ∧
      k = key (Fin.castAdd A' p, .init p b i) := by
  rw [PR, List.ofFn_eq_map, List.flatMap_map, List.mem_flatMap]
  simp only [List.mem_finRange, true_and, mem_kRl]
theorem mem_PC {p : Fin (K + K)} {C : Option S → Fin (K + K) → List Γ} {k : List Bool} :
    k ∈ (PC n key dkey cb p C).flatMap Prod.fst ↔ ∃ b, ∃ i : Fin U0, i.1 < (n b p).1 ∧
      k = if b = p then dkey (p, i) else key (Fin.castAdd A' p, .init b p i) := by
  rw [PC, List.ofFn_eq_map, List.flatMap_map, List.mem_flatMap]
  simp only [List.mem_finRange, true_and, mem_kCl]
noncomputable def baseT (ub : ℕ) (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (key : Cell M U0 U1 → List Bool)
    (dkey : Fin (K + K) × Fin U0 → List Bool) (cb : Option Γ → Fin c → Bool) (p : Fin (K + K))
    (R C : Option S → Fin (K + K) → List Γ) (t : Tree) : Tree :=
  putsAll ub (PC n key dkey cb p C) (putsAll ub (PR n key cb p R) t)
theorem baseT_R (p b : Fin (K + K)) (R C : Option S → Fin (K + K) → List Γ) (t : Tree) (i : Fin U0)
    (hi : i.1 < (n p b).1) : tget (key (Fin.castAdd A' p, .init p b i)) (baseT ub n key dkey cb p R C t) =
      ofBits (uwBits (unitsOf ub (strOf cb fun s => R s b) i)) := by
  rw [baseT, tget_putsAll_not (nodup_PC hkey p C)]
  · have hmem : (kRl n key p b, strOf cb fun s => R s b) ∈ PR n key cb p R :=
      List.mem_ofFn.2 ⟨b, rfl⟩
    exact tget_putsAll (nodup_PR hkey p R) hmem (getElem_map_filter (by have := (n p b).2; omega) _ i hi) t
  · rw [mem_PC hkey]
    rintro ⟨b', j, -, h⟩
    by_cases hb : b' = p
    · rw [if_pos hb] at h
      exact key_ne_dkey hkey _ _ h
    · rw [if_neg hb] at h
      have := key_injective hkey h
      simp only [Prod.mk.injEq, true_and, G.Uid.init.injEq] at this
      exact hb this.1.symm
theorem baseT_C (p b : Fin (K + K)) (R C : Option S → Fin (K + K) → List Γ) (t : Tree) (i : Fin U0)
    (hi : i.1 < (n b p).1) : tget (if b = p then dkey (p, i) else key (Fin.castAdd A' p, .init b p i))
      (baseT ub n key dkey cb p R C t) = ofBits (uwBits (unitsOf ub (strOf cb fun s => C s b) i)) := by
  rw [baseT]
  have hmem : (kCl n key dkey p b, strOf cb fun s => C s b) ∈ PC n key dkey cb p C :=
    List.mem_ofFn.2 ⟨b, rfl⟩
  exact tget_putsAll (nodup_PC hkey p C) hmem (getElem_map_filter (by have := (n b p).2; omega)
    (fun k => if b = p then dkey (p, k) else key (Fin.castAdd A' p, .init b p k)) i hi) _
theorem baseT_not (p : Fin (K + K)) (R C : Option S → Fin (K + K) → List Γ) (t : Tree) {k : List Bool}
    (h1 : ∀ b, ∀ i : Fin U0, i.1 < (n p b).1 → k ≠ key (Fin.castAdd A' p, .init p b i))
    (h2 : ∀ b, ∀ i : Fin U0, i.1 < (n b p).1 → k ≠ if b = p then dkey (p, i) else key (Fin.castAdd A' p, .init b p i)) :
    tget k (baseT ub n key dkey cb p R C t) = tget k t := by
  rw [baseT, tget_putsAll_not (nodup_PC hkey p C), tget_putsAll_not (nodup_PR hkey p R)]
  · rw [mem_PR hkey]
    rintro ⟨b, i, hi, h⟩
    exact h1 b i hi h
  · rw [mem_PC hkey]
    rintro ⟨b, i, hi, h⟩
    exact h2 b i hi h
theorem rep_baseT {p : Fin (K + K)} (hp : grp (Fin.castAdd A' p) = g) (R C : Option S → Fin (K + K) → List Γ) {t : Tree}
    {σ : Cell M U0 U1 → UW ub} (h : Rep ub key t σ) : Rep ub key (baseT ub n key dkey cb p R C t)
      (ovr ((dom n o grp g).filter fun c => c.1 = Fin.castAdd A' p ∧ isInit c.2 = true)
        (fun c => initV cb ub M.N U0 U1 R C p c.2) σ) := by
  refine ⟨h.1.putsAll.putsAll, fun c' => ?_⟩
  obtain ⟨a, id⟩ := c'
  by_cases hc : (a, id) ∈ (dom n o grp g).filter fun c => c.1 = Fin.castAdd A' p ∧ isInit c.2 = true
  · rw [ovr, if_pos hc]
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hc
    simp only at h2
    subst h2
    cases id using Nc.G.Uid.splitId with
    | new _ _ => simp [isInit] at h3
    | init a' b' k =>
      have hk : k.1 < (n a' b').1 := G.Plan.init_mem_seenAt.1 (mem_dom.1 h1).2.1
      simp only [initV]
      by_cases hap : a' = p
      · subst hap
        rw [if_pos rfl]
        exact baseT_R hkey a' b' R C t k hk
      · rw [if_neg hap]
        have hbp : b' = p := by
          rcases (mem_dom.1 h1).2.2 with h | h
          · exact absurd (Fin.castAdd_injective _ _ h).symm hap
          · exact (Fin.castAdd_injective _ _ h).symm
        subst hbp
        have := baseT_C (cb := cb) (ub := ub) hkey b' a' R C t k hk
        rw [if_neg hap] at this
        exact this
  · rw [ovr, if_neg hc, ← h.2]
    refine baseT_not hkey p R C t (fun b i hi he => hc ?_) fun b i hi he => hc ?_
    · have := key_injective hkey he
      rw [this]
      exact mem_filter.2 ⟨mem_dom.2 ⟨hp, G.Plan.init_mem_seenAt.2 hi, Or.inl rfl⟩, rfl, rfl⟩
    · by_cases hb : b = p
      · rw [if_pos hb] at he
        exact absurd he (key_ne_dkey hkey _ _)
      · rw [if_neg hb] at he
        have := key_injective hkey he
        rw [this]
        exact mem_filter.2 ⟨mem_dom.2 ⟨hp, G.Plan.init_mem_seenAt.2 hi, Or.inr rfl⟩, rfl, rfl⟩
theorem diag_iff (hub : 0 < ub) {p : Fin (K + K)} {R C : Option S → Fin (K + K) → List Γ}
    (hR : ucount ub (strOf cb fun s => R s p) = n p p) (hC : ucount ub (strOf cb fun s => C s p) = n p p) (t : Tree) :
    (∀ k ∈ (List.finRange U0).filter fun k => k.1 < (n p p).1,
      tget (key (Fin.castAdd A' p, .init p p k)) (baseT ub n key dkey cb p R C t) =
        tget (dkey (p, k)) (baseT ub n key dkey cb p R C t)) ↔
      ∀ k : Fin U0, unitsOf ub (strOf cb fun s => R s p) k = unitsOf ub (strOf cb fun s => C s p) k := by
  constructor
  · intro h k
    by_cases hk : k.1 < (n p p).1
    · have h1 := h k (by simp [hk])
      rw [baseT_R hkey p p R C t k hk] at h1
      have h2 := baseT_C (cb := cb) (ub := ub) hkey p p R C t k hk
      rw [if_pos rfl] at h2
      rw [h2] at h1
      refine G.uwBits_inj ?_ ?_ (ofBits_injective h1)
      · rw [Ne, unitsOf_eq_none]
        omega
      · rw [Ne, unitsOf_eq_none]
        omega
    · rw [unitsOf_eq_none.2 (by omega), unitsOf_eq_none.2 (by omega)]
  · intro h k hk
    have hk' : k.1 < (n p p).1 := by simpa using hk
    have h2 := baseT_C (cb := cb) (ub := ub) hkey p p R C t k hk'
    rw [if_pos rfl] at h2
    rw [h2, baseT_R hkey p p R C t k hk', h k]
end keys
open Classical in
theorem base_core (hkey : Function.Injective (Sum.elim key dkey)) (hub : 0 < ub) {p : Fin (K + K)}
    (hp : grp (Fin.castAdd A' p) = g) (hρ : ∀ s, (ρ s p).1 = false → (ρ s p).2.1 ≤ (ρ s p).2.2)
    {wl rl : Option S → List Γ} (hwl : ∀ s, (wl s).length ≤ T) (hrl : ∀ s, (rl s).length ≤ T) {out : Outs S}
    (h1 : ∀ i, out (Fin.castAdd (nT S) i) = ((wl ((tapes S).get i)).map (code cb)).reverse)
    (h2 : ∀ i, out (Fin.natAdd (nT S) i) = ((rl ((tapes S).get i)).map (code cb)).reverse) {t : Tree}
    {σ : Cell M U0 U1 → UW ub} (h : Rep ub key t σ) {Ψ : Tree → A} {Ψ' : (Cell M U0 U1 → UW ub) → A}
    (hΨ : ∀ t' σ', Rep ub key t' σ' → Ψ t' = Ψ' σ') :
    sumL (packSem A (sepOf cb) ub (bodyOf ρ n key dkey p) out t) (fun t' =>
        if ∀ k ∈ (List.finRange U0).filter fun k => k.1 < (n p p).1,
          tget (key (Fin.castAdd A' p, .init p p k)) t' = tget (dkey (p, k)) t' then Ψ t' else 0) =
      ∑ R : Segs S Γ (K + K) T, ∑ C : Segs S Γ (K + K) T,
        if (∀ s, cat (R.words s) = wl s) ∧ (∀ s, cat (C.words s) = rl s) ∧
          InitC cb ub U0 (fun a b => (n a b).1) (fun s => ρ s p) p R.words C.words then
          Ψ' (ovr ((dom n o grp g).filter fun c => c.1 = Fin.castAdd A' p ∧ isInit c.2 = true)
            (fun c => initV cb ub M.N U0 U1 R.words C.words p c.2) σ) else 0 := by
  have hK : 0 < K + K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2
  rw [sumL_pack hub hK hρ hwl hrl h1 h2]
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun C _ => ?_
  by_cases hc : (∀ s, cat (R.words s) = wl s) ∧ (∀ s, cat (C.words s) = rl s) ∧ (∀ s, RowOk (ρ s p) (R.words s)) ∧
          (∀ b, ucount ub (strOf cb fun s => R.words s b) = n p b) ∧
          (∀ b, ucount ub (strOf cb fun s => C.words s b) = n b p)
  · rw [if_pos hc]
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    have hd := diag_iff (cb := cb) hkey hub (c4 p) (c5 p) t
    by_cases hdiag : ∀ k : Fin U0, unitsOf ub (strOf cb fun s => R.words s p) k = unitsOf ub (strOf cb fun s => C.words s p) k
    · refine (if_pos (hd.2 hdiag)).trans ?_
      rw [if_pos ⟨c1, c2, c3, c4, c5, hdiag⟩]
      exact hΨ _ _ (rep_baseT hkey hp R.words C.words h)
    · refine (if_neg fun hh => hdiag (hd.1 hh)).trans ?_
      rw [if_neg (fun hh => hdiag hh.2.2.2.2.2)]
  · rw [if_neg hc, if_neg fun hh => hc ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1⟩]
theorem length_wr (w : List (Letter S Unit Γ)) (s : Option S) : (wr w s).length ≤ w.length := by
  cases s with
  | none => exact Nat.zero_le _
  | some s => exact length_emit_le w _
theorem length_rdr (w : List (Letter S Unit Γ)) (s : Option S) : (rdr w s).length ≤ w.length := by
  cases s with
  | none => exact length_emit_le w _
  | some s => exact length_emit_le w _
theorem emit_eq_vec {m : ℕ} (w : List (Letter S Unit Γ)) (R C : Option S → Fin m → List Γ) :
    ((∀ s, cat (R s) = wr w s) ∧ ∀ s, cat (C s) = rdr w s) ↔ (∀ b, R none b = []) ∧ emit w = vec R C := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨cat_eq_nil.1 (h1 none), funext fun z => ?_⟩
    cases z using Nc.Ch.splitCh with
    | tp s b =>
      cases b with
      | false => exact (h1 (some s)).symm
      | true => exact (h2 (some s)).symm
    | inp u => exact (h2 none).symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun s => ?_, fun s => ?_⟩
    · cases s with
      | none => exact cat_eq_nil.2 h1
      | some s => exact (congrFun h2 (.tp s false)).symm
    · cases s with
      | none => exact (congrFun h2 (.inp ())).symm
      | some s => exact (congrFun h2 (.tp s true)).symm
open Classical in
theorem stepOK_base (hkey : Function.Injective (Sum.elim key dkey)) (hub : 0 < ub)
    (hmu : ∀ z q q', ∃ e : WE, e.val θ = mu z q q') (hx : ∀ κ, (x κ).length ≤ T) {p : Fin (K + K)}
    (hp : grp (Fin.castAdd A' p) = g) (hρ : ∀ s, (ρ s p).1 = false → (ρ s p).2.1 ≤ (ρ s p).2.2) :
    StepOK θ T mu cb kinds key (baseIns (fun z => (qn Q z : ℕ)) cb q x ρ n key dkey p)
      (baseStep mu T cb q x ρ n o grp g ub p) := by
  intro t σ Ψ Ψ' hrep hΨ
  have hR : ∑ ω ∈ (baseStep mu T cb q x ρ n o grp g ub p).Om, (baseStep mu T cb q x ρ n o grp g ub p).w ω σ *
      Ψ' (ovr (baseStep mu T cb q x ρ n o grp g ub p).wr ((baseStep mu T cb q x ρ n o grp g ub p).v ω σ) σ) =
      ∑ R : Segs S Γ (K + K) T, ∑ C : Segs S Γ (K + K) T,
        (if InitC cb ub U0 (fun a b => (n a b).1) (fun s => ρ s p) p R.words C.words then
          partyW mu T q x p R.words C.words else 0) *
          Ψ' (ovr ((dom n o grp g).filter fun c => c.1 = Fin.castAdd A' p ∧ isInit c.2 = true)
            (fun c => initV cb ub M.N U0 U1 R.words C.words p c.2) σ) := by
    show ∑ ω ∈ (Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) => wordsLe Γ T) ×ˢ
      (Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) => wordsLe Γ T), _ = _
    rw [Finset.sum_product, sum_pi_pi_coe]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [sum_pi_pi_coe]
    rfl
  rw [hR]
  have hB : (fun t' => sumL (scriptSem (S := S) θ mu cb kinds T ub (((List.finRange U0).filter fun k => k.1 < (n p p).1).map
      fun k => Ins.both (key (Fin.castAdd A' p, .init p p k)) (dkey (p, k))) t') Ψ) =
      fun t' => if ∀ k ∈ (List.finRange U0).filter fun k => k.1 < (n p p).1,
        tget (key (Fin.castAdd A' p, .init p p k)) t' = tget (dkey (p, k)) t' then Ψ t' else 0 := by
    funext t'
    rw [sumL_boths]
    by_cases hh : ∀ k ∈ (List.finRange U0).filter fun k => k.1 < (n p p).1,
        tget (key (Fin.castAdd A' p, .init p p k)) t' = tget (dkey (p, k)) t'
    · rw [if_pos hh, if_pos hh]
    · rw [if_neg hh, if_neg hh]
  unfold baseIns
  rw [sumL_script_cons, hB]
  refine Fin.addCases (motive := fun p => grp (Fin.castAdd A' p) = g → (∀ s, (ρ s p).1 = false → (ρ s p).2.1 ≤ (ρ s p).2.2) →
    sumL (insSem θ mu cb kinds T ub (Fin.addCases (motive := fun _ => Ins)
      (fun κ => .block (qn Q (q κ.castSucc)) (qn Q (q κ.succ)) (bodyOf ρ n key dkey (Fin.castAdd K κ)))
      (fun κ => .input ((x κ).map fun a => List.ofFn (cb (some a))).reverse (bodyOf ρ n key dkey (Fin.natAdd K κ))) p) t)
      (fun t' => if ∀ k ∈ (List.finRange U0).filter fun k => k.1 < (n p p).1,
        tget (key (Fin.castAdd A' p, .init p p k)) t' = tget (dkey (p, k)) t' then Ψ t' else 0) =
    ∑ R : Segs S Γ (K + K) T, ∑ C : Segs S Γ (K + K) T,
        (if InitC cb ub U0 (fun a b => (n a b).1) (fun s => ρ s p) p R.words C.words then
          partyW mu T q x p R.words C.words else 0) *
          Ψ' (ovr ((dom n o grp g).filter fun c => c.1 = Fin.castAdd A' p ∧ isInit c.2 = true)
            (fun c => initV cb ub M.N U0 U1 R.words C.words p c.2) σ)) ?_ ?_ p hp hρ
  · intro κ hp hρ
    rw [Fin.addCases_left, insSem, dif_pos ⟨(qn Q _).2, (qn Q _).2⟩, sumL_bindL, sumL_simSem mu cb hmu]
    have h1 : ∀ w : Fin T → Letter S Unit Γ, sumL (packSem A (sepOf cb) ub (bodyOf ρ n key dkey (Fin.castAdd K κ))
        (outsOf cb (List.ofFn w)) t) (fun t' => if ∀ k ∈ (List.finRange U0).filter fun k =>
          k.1 < (n (Fin.castAdd K κ) (Fin.castAdd K κ)).1, tget (key (Fin.castAdd A' (Fin.castAdd K κ),
          .init (Fin.castAdd K κ) (Fin.castAdd K κ) k)) t' = tget (dkey (Fin.castAdd K κ, k)) t' then Ψ t' else 0) = _ :=
      fun w => base_core (n := n) (o := o) hkey hub hp hρ (T := T) (wl := wr (List.ofFn w)) (rl := rdr (List.ofFn w))
        (fun s => (length_wr _ s).trans (by simp)) (fun s => (length_rdr _ s).trans (by simp))
        (outsOf_left cb _) (outsOf_right cb _) hrep hΨ
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [partyW_block, blockW]
    by_cases hi : InitC cb ub U0 (fun a b => (n a b).1) (fun s => ρ s (Fin.castAdd K κ)) (Fin.castAdd K κ) R.words C.words
    · rw [if_pos hi]
      by_cases hn : ∀ b, R.words none b = []
      · rw [if_pos hn, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        have he := emit_eq_vec (List.ofFn w) R.words C.words
        by_cases hw : emit (List.ofFn w) = vec R.words C.words
        · obtain ⟨e1, e2⟩ := he.2 ⟨hn, hw⟩
          rw [if_pos hw, if_pos ⟨e1, e2, hi⟩]
        · rw [if_neg hw, if_neg fun hh => hw (he.1 ⟨hh.1, hh.2.1⟩).2, mul_zero, zero_mul]
      · rw [if_neg hn, zero_mul]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [if_neg fun hh => hn ((emit_eq_vec (List.ofFn w) R.words C.words).1 ⟨hh.1, hh.2.1⟩).1, mul_zero]
    · rw [if_neg hi, zero_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg fun hh => hi hh.2.2, mul_zero]
  · intro κ hp hρ
    rw [Fin.addCases_right, insSem]
    have h1 := base_core (n := n) (o := o) hkey hub hp hρ (T := T) (wl := fun s => if s = none then x κ else []) (rl := fun _ => [])
      (out := inOuts (S := S) ((x κ).map (code cb)).reverse)
      (fun s => by split_ifs; exacts [hx κ, Nat.zero_le _]) (fun s => Nat.zero_le _)
      (fun i => inOuts_left cb (x κ) i) (fun i => inOuts_right cb (x κ) i) hrep hΨ
    refine h1.trans ?_
    refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun C _ => ?_
    rw [partyW_input]
    have he : ((∀ s, cat (R.words s) = if s = none then x κ else []) ∧ ∀ s, cat (C.words s) = []) ↔
        (∀ s b, R.words (some s) b = []) ∧ (∀ s b, C.words s b = []) ∧ cat (R.words none) = x κ := by
      constructor
      · rintro ⟨a, b⟩
        refine ⟨fun s => cat_eq_nil.1 ?_, fun s => cat_eq_nil.1 (b s), ?_⟩
        · have := a (some s)
          simpa using this
        · have := a none
          simpa using this
      · rintro ⟨a, b, d⟩
        refine ⟨fun s => ?_, fun s => cat_eq_nil.2 (b s)⟩
        cases s with
        | none => simpa using d
        | some s => simpa using cat_eq_nil.2 (a s)
    by_cases hi : InitC cb ub U0 (fun a b => (n a b).1) (fun s => ρ s (Fin.natAdd K κ)) (Fin.natAdd K κ) R.words C.words
    · rw [if_pos hi]
      by_cases hw : (∀ s b, R.words (some s) b = []) ∧ (∀ s b, C.words s b = []) ∧ cat (R.words none) = x κ
      · rw [if_pos hw, if_pos ⟨(he.2 hw).1, (he.2 hw).2, hi⟩, one_mul]
      · rw [if_neg hw, if_neg fun hh => hw (he.1 ⟨hh.1, hh.2.1⟩), zero_mul]
    · rw [if_neg hi, if_neg fun hh => hi hh.2.2, zero_mul]
end Nc.Grp
end

-- Nc.Grp.SumRole
section
namespace Nc.Grp
open NS1 NS1.Tree Finset
variable {A : Type} [CommRing A] {θ : List Bool → A}
theorem chS_cons (L : G.Law A) (p : L.Ro) {B : ℕ} (z : Bk L p) (f : Fin B → Bk L p) (ν : L.CnAt p) :
    chS L p (Fin.cons z f : Fin (B + 1) → Bk L p) ν = (List.ofFn (L.lab z.1) ++ List.ofFn (z.2 ν)) ++ chS L p f ν := by
  unfold chS Nc.G.chString
  rw [List.ofFn_succ, List.flatten_cons]
  rfl
theorem headD_getD (w : List Bool) : w.headD false = w.getD 0 false := by cases w <;> rfl
theorem tail_getD (w : List Bool) (k : ℕ) : w.tail.getD k false = w.getD (k + 1) false := by cases w <;> simp
theorem sumL_role_gen (L : G.Law A) (p : L.Ro) (htab : ∀ i x g, ∃ e : WE, e.val θ = L.tab p i x g) (B : ℕ)
    (ins : Fin (slList L p).length → List Bool) (out : Fin (cnList L p).length → List Bool)
    (G : TSt 1 (slList L p).length (cnList L p).length Bool → A) :
    sumL (runL θ (roleTab θ L p) B (0, ins, out)) G = ∑ f : Fin B → Bk L p,
      (∏ k, L.tab p (f k).1 (fun e => (ins (slIdx L p e)).getD k false) (f k).2) *
        G (0, fun i => (ins i).drop B, fun j => (chS L p f ((cnList L p).get j)).reverse ++ out j) := by
  induction B generalizing ins out with
  | zero =>
    rw [runL, List.replicate_zero, foldL, sumL_single, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, List.drop_zero, chS, Nc.G.chString, List.ofFn_zero,
      List.flatten_nil, List.reverse_nil, List.nil_append]
  | succ B ih =>
    rw [sumL_runL_succ]
    have h1 : sumL (stepL θ (roleTab θ L p) (0, ins, out)) (fun s' => sumL (runL θ (roleTab θ L p) B s') G) =
        ∑ z : Bk L p, L.tab p z.1 (fun e => (ins (slIdx L p e)).headD false) z.2 *
          sumL (runL θ (roleTab θ L p) B (0, fun i => (ins i).tail, fun j =>
            (List.ofFn (L.lab z.1) ++ List.ofFn (z.2 ((cnList L p).get j))).reverse ++ out j)) G := by
      rw [stepL, roleTab, List.map_map, sumL_toList]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Function.comp_apply, Opt.app, we_val (htab _ _ _)]
    rw [h1, ← (Fin.consEquiv fun _ : Fin (B + 1) => Bk L p).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have e1 : (Fin.consEquiv fun _ : Fin (B + 1) => Bk L p) (z, f) = Fin.cons z f := rfl
    rw [e1, Fin.prod_univ_succ, ← mul_assoc]
    congr 1
    · congr 1
      · show L.tab p z.1 (fun e => (ins (slIdx L p e)).headD false) z.2 =
          L.tab p z.1 (fun e => (ins (slIdx L p e)).getD 0 false) z.2
        simp only [headD_getD]
      · refine Finset.prod_congr rfl fun k _ => ?_
        show L.tab p (f k).1 (fun e => (ins (slIdx L p e)).tail.getD k false) (f k).2 =
          L.tab p (f k).1 (fun e => (ins (slIdx L p e)).getD (k + 1) false) (f k).2
        simp only [tail_getD]
    · congr 1
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext i
        show (ins i).tail.drop B = (ins i).drop (B + 1)
        cases ins i <;> simp
      · funext j
        show (chS L p f ((cnList L p).get j)).reverse ++ ((List.ofFn (L.lab z.1) ++
          List.ofFn (z.2 ((cnList L p).get j))).reverse ++ out j) =
          (chS L p (Fin.cons z f : Fin (B + 1) → Bk L p) ((cnList L p).get j)).reverse ++ out j
        rw [chS_cons]
        simp only [List.reverse_append, List.append_assoc]
theorem sumL_role (L : G.Law A) (p : L.Ro) (htab : ∀ i x g, ∃ e : WE, e.val θ = L.tab p i x g) (B : ℕ)
    (ins : Fin (slList L p).length → List Bool) (G : TSt 1 (slList L p).length (cnList L p).length Bool → A) :
    sumL (runL θ (roleTab θ L p) B (0, ins, fun _ => [])) G = ∑ f : Fin B → Bk L p,
      (∏ k, L.tab p (f k).1 (fun e => (ins (slIdx L p e)).getD k false) (f k).2) *
        G (0, fun i => (ins i).drop B, fun j => (chS L p f ((cnList L p).get j)).reverse) := by
  rw [sumL_role_gen L p htab]
  simp only [List.append_nil]
end Nc.Grp
end

-- Nc.Grp.StepRole
section
namespace Nc.Grp
open NS1 NS1.Tree Finset Nc.G Nc.Cut
variable {A : Type} [CommRing A] {θ : List Bool → A}
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
  {A' K E U0 U1 ub c T : ℕ} {Gr : Type} [DecidableEq Gr]
  {mu : Letter S Unit Γ → Matrix Q Q A} {cb : Option Γ → Fin c → Bool} {kinds : List (Σ L : G.Law A, L.Ro)}
  {M : Sys A (K + K + A') E} {P : G.Plan M U0 U1} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
  {o : M.N → Fin U1} {grp : Fin (K + K + A') → Gr} {g : Gr}
  {key : Cell M U0 U1 → List Bool} {tg : M.R → ℕ}
noncomputable def kNew (o : M.N → Fin U1) (key : Cell M U0 U1 → List Bool) (r : M.R) (ν : (M.kind r.1).CnAt r.2) :
    List (List Bool) := ((List.finRange U1).filter fun k => k ≤ o ⟨r.1, ν.1⟩).map fun k => key (M.rp r, .new ⟨r.1, ν.1⟩ k)
theorem kNew_eq (r : M.R) (ν : (M.kind r.1).CnAt r.2) : kNew o key r ν =
    ((List.finRange U1).filter fun k => k.1 < (o ⟨r.1, ν.1⟩).1 + 1).map fun k => key (M.rp r, .new ⟨r.1, ν.1⟩ k) := by
  unfold kNew
  congr 1
  refine List.filter_congr fun k _ => ?_
  rw [decide_eq_decide, Nat.lt_succ_iff]
  rfl
theorem length_kNew (r : M.R) (ν : (M.kind r.1).CnAt r.2) : (kNew o key r ν).length = (o ⟨r.1, ν.1⟩).1 + 1 := by
  rw [kNew_eq, List.length_map, filter_finRange (by have := (o ⟨r.1, ν.1⟩).2; omega), List.length_ofFn]
theorem mem_kNew {r : M.R} {ν : (M.kind r.1).CnAt r.2} {k : List Bool} :
    k ∈ kNew o key r ν ↔ ∃ i : Fin U1, i ≤ o ⟨r.1, ν.1⟩ ∧ k = key (M.rp r, .new ⟨r.1, ν.1⟩ i) := by
  simp only [kNew, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
noncomputable def PN (o : M.N → Fin U1) (key : Cell M U0 U1 → List Bool) (r : M.R) {B : ℕ}
    (f : Fin B → Bk (M.kind r.1) r.2) : List (List (List Bool) × List Bool) :=
  (cnList (M.kind r.1) r.2).map fun ν => (kNew o key r ν, chS (M.kind r.1) r.2 f ν)
theorem mem_cnList {L : G.Law A} {p : L.Ro} (ν : L.CnAt p) : ν ∈ cnList L p := Finset.mem_toList.2 (mem_univ ν)
theorem mem_PN {r : M.R} {B : ℕ} {f : Fin B → Bk (M.kind r.1) r.2} {k : List Bool} :
    k ∈ (PN o key r f).flatMap Prod.fst ↔ ∃ ν : (M.kind r.1).CnAt r.2, ∃ i : Fin U1, i ≤ o ⟨r.1, ν.1⟩ ∧
      k = key (M.rp r, .new ⟨r.1, ν.1⟩ i) := by
  rw [PN, List.flatMap_map, List.mem_flatMap]
  constructor
  · rintro ⟨ν, -, h⟩
    exact ⟨ν, mem_kNew.1 h⟩
  · rintro ⟨ν, h⟩
    exact ⟨ν, mem_cnList ν, mem_kNew.2 h⟩
theorem nodup_PN (hkey : Function.Injective key) (r : M.R) {B : ℕ} (f : Fin B → Bk (M.kind r.1) r.2) :
    ((PN o key r f).flatMap Prod.fst).Nodup := by
  rw [PN, List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun ν _ => ?_, (Finset.nodup_toList _).imp fun {ν ν'} hν => ?_⟩
  · refine ((List.nodup_finRange _).filter _).map fun i j h => ?_
    have := hkey h
    simpa using this
  · rw [Function.onFun, List.disjoint_left]
    intro k hk1 hk2
    obtain ⟨i, -, rfl⟩ := mem_kNew.1 hk1
    obtain ⟨j, -, h⟩ := mem_kNew.1 hk2
    have := hkey h
    simp only [Prod.mk.injEq, true_and, G.Uid.new.injEq, Sigma.mk.injEq, heq_eq_eq] at this
    exact hν (Subtype.ext this.1)
theorem rep_role (hkey : Function.Injective key) {r : M.R} (hr : grp (M.rp r) = g) {B : ℕ}
    (f : Fin B → Bk (M.kind r.1) r.2) {t : Tree} {σ : Cell M U0 U1 → UW ub} (h : Rep ub key t σ) :
    Rep ub key (putsAll ub (PN o key r f) t)
      (ovr ((dom n o grp g).filter fun c => c.1 = M.rp r ∧ isNewOf r.1 c.2 = true) (fun c => roleV ub r f c.2) σ) := by
  refine ⟨h.1.putsAll, fun c' => ?_⟩
  obtain ⟨a, id⟩ := c'
  by_cases hc : (a, id) ∈ (dom n o grp g).filter fun c => c.1 = M.rp r ∧ isNewOf r.1 c.2 = true
  · rw [ovr, if_pos hc]
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hc
    simp only at h2
    subst h2
    cases id using Nc.G.Uid.splitId with
    | init _ _ _ => simp [isNewOf] at h3
    | new ν k =>
      simp only [isNewOf, decide_eq_true_eq] at h3
      have hk := (G.Plan.new_mem_seenAt.1 (mem_dom.1 h1).2.1).2
      obtain ⟨ν, rfl⟩ := exists_cnAt h3 (mem_dom.1 h1).2.2
      simp only
      rw [roleV_new]
      have hmem : (kNew o key r ν, chS (M.kind r.1) r.2 f ν) ∈ PN o key r f :=
        List.mem_map.2 ⟨ν, mem_cnList ν, rfl⟩
      refine tget_putsAll (nodup_PN hkey r f) hmem ?_ t
      simp only
      rw [kNew_eq]
      exact getElem_map_filter (by have := (o ⟨r.1, ν.1⟩).2; omega) _ k (Nat.lt_succ_of_le hk)
  · rw [ovr, if_neg hc, ← h.2, tget_putsAll_not (nodup_PN hkey r f)]
    rw [mem_PN]
    rintro ⟨ν, i, hi, he⟩
    have := hkey he
    rw [this] at hc
    exact hc (mem_filter.2 ⟨mem_dom.2 ⟨hr, G.Plan.new_mem_seenAt.2 ⟨r.1.2, hi⟩, holds_cnAt ν i⟩, rfl, by simp [isNewOf]⟩)
theorem uwBits_ne_nil (hub : 0 < ub) (w : UW ub) : uwBits w ≠ [] ↔ w ≠ none := by
  cases w with
  | none => simp [uwBits]
  | some w =>
    have : (List.ofFn w).length ≠ 0 := by
      rw [List.length_ofFn]
      omega
    simp only [uwBits, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    intro h
    rw [h] at this
    simp at this
theorem getD_append_replicate (l : List Bool) (m k : ℕ) : (l ++ List.replicate m false).getD k false = l.getD k false := by
  rcases lt_or_ge k l.length with h | h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_default l _ h]
    rcases lt_or_ge (k - l.length) m with h' | h'
    · rw [List.getD_eq_getElem _ _ (by simpa using h'), List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (by simpa using h')]
open Classical in
theorem stepOK_role (hkey : Function.Injective key) (hub : 0 < ub) {r : M.R} (hr : grp (M.rp r) = g)
    (hkind : kinds[tg r]? = some ⟨M.kind r.1, r.2⟩)
    (htab : ∀ i y h, ∃ e : WE, e.val θ = (M.kind r.1).tab r.2 i y h) :
    StepOK (S := S) θ T mu cb kinds key [roleIns P n o key tg r] (roleStep P n o grp g ub r) := by
  intro t σ Ψ Ψ' hrep hΨ
  rw [sumL_script_cons]
  simp only [sumL_script_nil]
  rw [roleIns, insSem, hkind]
  simp only
  have hct : ∀ id, (tget (key (M.rp r, id)) t).path = uwBits (σ (M.rp r, id)) := by
    intro id
    rw [hrep.2, path_ofBits]
  have hpres : (∀ es ∈ (univ : Finset ((M.kind r.1).SlAt r.2)).toList.map (fun e =>
      ((P.ids n o ⟨r.1, e.1⟩).map fun id => key (M.rp r, id)).reverse), ∀ k ∈ es, (tget k t).path ≠ []) ↔
      ∀ e : (M.kind r.1).SlAt r.2, ∀ id ∈ P.ids n o ⟨r.1, e.1⟩, σ (M.rp r, id) ≠ none := by
    simp only [List.forall_mem_map, Finset.mem_toList, mem_univ, true_imp_iff, List.mem_reverse]
    refine forall_congr' fun e => forall₂_congr fun id _ => ?_
    rw [hct, uwBits_ne_nil hub]
  by_cases hp : ∀ e : (M.kind r.1).SlAt r.2, ∀ id ∈ P.ids n o ⟨r.1, e.1⟩, σ (M.rp r, id) ≠ none
  swap
  · rw [roleSem, if_neg fun h => hp (hpres.1 h), sumL_nil]
    symm
    refine Finset.sum_eq_zero fun f _ => ?_
    have : (roleStep P n o grp g ub r).w f σ = 0 := if_neg fun h => hp h.1
    rw [this, zero_mul]
  rw [roleSem, if_pos (hpres.2 hp), sumL_bindL, sumL_role _ _ htab]
  show _ = ∑ f : Fin (P.num n o r.1 * ub) → Bk (M.kind r.1) r.2, _
  refine Finset.sum_congr rfl fun f _ => ?_
  have hins : ∀ e : (M.kind r.1).SlAt r.2, ∀ k : ℕ,
      ((((univ : Finset ((M.kind r.1).SlAt r.2)).toList.map (fun e =>
        ((P.ids n o ⟨r.1, e.1⟩).map fun id => key (M.rp r, id)).reverse)).map fun es =>
          es.reverse.flatMap fun k => (tget k t).path).getD (slIdx (M.kind r.1) r.2 e) []).getD k false =
      (slotBits (P.num n o r.1) (P.ids n o ⟨r.1, e.1⟩) fun id => σ (M.rp r, id)).getD k false := by
    intro e k
    have hlt : (slIdx (M.kind r.1) r.2 e : ℕ) < ((univ : Finset ((M.kind r.1).SlAt r.2)).toList).length :=
      (slIdx (M.kind r.1) r.2 e).2
    have hget : ((univ : Finset ((M.kind r.1).SlAt r.2)).toList)[(slIdx (M.kind r.1) r.2 e : ℕ)]'hlt = e :=
      List.getElem_idxOf hlt
    have hlist : (((univ : Finset ((M.kind r.1).SlAt r.2)).toList.map (fun e =>
        ((P.ids n o ⟨r.1, e.1⟩).map fun id => key (M.rp r, id)).reverse)).map fun es =>
          es.reverse.flatMap fun k => (tget k t).path).getD (slIdx (M.kind r.1) r.2 e) [] =
        (P.ids n o ⟨r.1, e.1⟩).flatMap fun id => uwBits (σ (M.rp r, id)) := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_map]; exact hlt), List.getElem_map,
        List.getElem_map, hget, List.reverse_reverse, List.flatMap_map]
      exact List.flatMap_congr fun id _ => hct id
    rw [hlist, slotBits, getD_append_replicate]
  have hkeys : ((univ : Finset ((M.kind r.1).CnAt r.2)).toList.map fun ν =>
      ((List.finRange U1).filter fun k => k ≤ o ⟨r.1, ν.1⟩).map fun k => key (M.rp r, .new ⟨r.1, ν.1⟩ k)) =
      (PN o key r f).map Prod.fst := by
    rw [PN, List.map_map]
    rfl
  have hstr : (List.ofFn fun j => ((chS (M.kind r.1) r.2 f ((cnList (M.kind r.1) r.2).get j)).reverse).reverse ++ [true]) =
      (PN o key r f).map fun z => z.2 ++ [true] := by
    rw [PN, List.map_map]
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp
  simp only [hins]
  rw [hkeys, hstr, putsL_eq hub]
  have hcnt : (∀ z ∈ PN o key r f, ucount ub z.2 = z.1.length) ↔
      ∀ ν : (M.kind r.1).CnAt r.2, ucount ub (chS (M.kind r.1) r.2 f ν) = (o ⟨r.1, ν.1⟩).1 + 1 := by
    rw [PN, List.forall_mem_map]
    constructor
    · intro h ν
      rw [h ν (mem_cnList ν), length_kNew]
    · intro h ν _
      rw [h ν, length_kNew]
  by_cases hc : ∀ ν : (M.kind r.1).CnAt r.2, ucount ub (chS (M.kind r.1) r.2 f ν) = (o ⟨r.1, ν.1⟩).1 + 1
  · rw [if_pos (hcnt.2 hc)]
    have hw : (roleStep P n o grp g ub r).w f σ = ∏ k, (M.kind r.1).tab r.2 (f k).1 (fun e =>
        (slotBits (P.num n o r.1) (P.ids n o ⟨r.1, e.1⟩) fun id => σ (M.rp r, id)).getD k false) (f k).2 := if_pos ⟨hp, hc⟩
    rw [hw]
    simp only [encT, List.map_cons, List.map_nil, sumL_single]
    congr 1
    exact hΨ _ _ (rep_role hkey hr f hrep)
  · rw [if_neg fun h => hc (hcnt.1 h)]
    have hw : (roleStep P n o grp g ub r).w f σ = 0 := if_neg fun h => hc h.2
    rw [hw, zero_mul]
    simp
end Nc.Grp
end

-- Nc.Grp.GrpVal
section
namespace Nc.Grp
open Finset Nc.G Nc.Cut
variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {A' K E U0 U1 ub c cap : ℕ} {Gr : Type} [DecidableEq Gr]
  {mu : Letter S Unit Γ → Matrix Q Q F} {T : ℕ} {cb : Option Γ → Fin c → Bool}
  {M : Sys F (K + K + A') E} {P : G.Plan M U0 U1} {q : Fin (K + 1) → Q} {x : Fin K → List Γ}
  {ρ : Option S → Fin (K + K) → RowData (K + K)} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
  {o : M.N → Fin U1} {grp : Fin (K + K + A') → Gr} {g : Gr}
theorem phi_baseStep {p : Fin (K + K)} (hp : grp (Fin.castAdd A' p) = g) {y : Cell M U0 U1 → UW ub}
    (hy : ∀ c, c ∉ dom n o grp g → y c = none) :
    (baseStep mu T cb q x ρ n o grp g ub p).phi y =
      G.tabInit mu T cb q x (fun s => ρ s p) (fun a b => (n a b).1) p fun id => y (Fin.castAdd A' p, id) := by
  classical
  rw [G.tabInit, ← Finset.sum_product']
  refine Finset.sum_congr rfl ?_
  rintro ⟨R, C⟩ -
  have key : ((∀ s, RowOk (ρ s p) (R s)) ∧
        (∀ b, ucount ub (strOf cb fun s => R s b) = n p b ∧
          ∀ k : Fin U0, y (Fin.castAdd A' p, .init p b k) = unitsOf ub (strOf cb fun s => R s b) k) ∧
        (∀ b, ucount ub (strOf cb fun s => C s b) = n b p ∧
          ∀ k : Fin U0, y (Fin.castAdd A' p, .init b p k) = unitsOf ub (strOf cb fun s => C s b) k)) ↔
      (∀ c ∈ (baseStep mu T cb q x ρ n o grp g ub p).wr, y c = initV cb ub M.N U0 U1 R C p c.2) ∧
        InitC cb ub U0 (fun a b => (n a b).1) (fun s => ρ s p) p R C := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h1, fun b => (h2 b).1, fun b => (h3 b).1, fun k => ?_⟩
      · rintro ⟨a, id⟩ hc
        obtain ⟨h4, h5, h6⟩ := mem_filter.1 hc
        simp only at h5
        subst h5
        cases id using Nc.G.Uid.splitId with
        | new _ _ => simp [isInit] at h6
        | init a b k =>
          simp only [initV]
          by_cases hap : a = p
          · subst hap
            rw [if_pos rfl]
            exact (h2 b).2 k
          · rw [if_neg hap]
            have hbp : b = p := by
              rcases (mem_dom.1 h4).2.2 with h | h
              · exact absurd (Fin.castAdd_injective _ _ h).symm hap
              · exact (Fin.castAdd_injective _ _ h).symm
            subst hbp
            exact (h3 a).2 k
      · rw [← (h2 p).2 k, ← (h3 p).2 k]
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have hin : ∀ a b (k : Fin U0), (a = p ∨ b = p) → k.1 < (n a b).1 →
          y (Fin.castAdd A' p, .init a b k) = initV cb ub M.N U0 U1 R C p (.init a b k) := by
        intro a b k hab hk
        refine h1 (Fin.castAdd A' p, .init a b k) (mem_filter.2 ⟨mem_dom.2 ⟨hp, G.Plan.init_mem_seenAt.2 hk, ?_⟩, rfl, rfl⟩)
        rcases hab with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hout : ∀ a b (k : Fin U0), ¬ k.1 < (n a b).1 → y (Fin.castAdd A' p, .init a b k) = none := by
        intro a b k hk
        exact hy _ fun h => hk (G.Plan.init_mem_seenAt.1 (mem_dom.1 h).2.1)
      refine ⟨h2, fun b => ⟨h3 b, fun k => ?_⟩, fun b => ⟨h4 b, fun k => ?_⟩⟩
      · by_cases hk : k.1 < (n p b).1
        · rw [hin p b k (Or.inl rfl) hk, initV, if_pos rfl]
        · rw [hout p b k hk]
          exact (unitsOf_eq_none.2 (by rw [h3 b]; exact not_lt.1 hk)).symm
      · by_cases hk : k.1 < (n b p).1
        · rw [hin b p k (Or.inr rfl) hk, initV]
          by_cases hbp : b = p
          · subst hbp
            rw [if_pos rfl]
            exact h5 k
          · rw [if_neg hbp]
        · rw [hout b p k hk]
          exact (unitsOf_eq_none.2 (by rw [h4 b]; exact not_lt.1 hk)).symm
  by_cases hA : ∀ c ∈ (baseStep mu T cb q x ρ n o grp g ub p).wr, y c = initV cb ub M.N U0 U1 R C p c.2
  · by_cases h2 : InitC cb ub U0 (fun a b => (n a b).1) (fun s => ρ s p) p R C
    · exact (if_pos hA).trans ((if_pos h2).trans (if_pos (key.2 ⟨hA, h2⟩)).symm)
    · exact (if_pos hA).trans ((if_neg h2).trans (if_neg fun h => h2 (key.1 h).2).symm)
  · exact (if_neg hA).trans (if_neg fun h => hA (key.1 h).1).symm
def bkEquiv (L : Law F) (p : L.Ro) (B : ℕ) : (Fin B → Bk L p) ≃
    Σ i : Fin B → L.I, ∀ k, ∀ ν : L.CnAt p, Fin (L.len (i k) ν) → Bool where
  toFun f := ⟨fun k => (f k).1, fun k => (f k).2⟩
  invFun z k := ⟨z.1 k, z.2 k⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem phi_roleStep {r : M.R} (hr : grp (M.rp r) = g) {y : Cell M U0 U1 → UW ub}
    (hy : ∀ c, c ∉ dom n o grp g → y c = none) :
    (roleStep P n o grp g ub r).phi y = G.roleAt P n o r fun id => y (M.rp r, id) := by
  classical
  rw [G.roleAt, G.role]
  by_cases hne : ∀ e : (M.kind r.1).SlAt r.2, ∀ id ∈ P.ids n o ⟨r.1, e.1⟩, y (M.rp r, id) ≠ none
  swap
  · rw [if_neg hne, WStep.phi]
    refine Finset.sum_eq_zero fun f _ => ?_
    have : (roleStep P n o grp g ub r).w f y = 0 := if_neg fun h => hne h.1
    rw [this, ite_self]
  rw [if_pos hne, WStep.phi]
  have hsig := Finset.sum_sigma' (univ : Finset (Fin (P.num n o r.1 * ub) → (M.kind r.1).I)) (fun _ => univ)
    (fun i (g : ∀ k, ∀ ν : (M.kind r.1).CnAt r.2, Fin ((M.kind r.1).len (i k) ν) → Bool) =>
      if ∀ ν : (M.kind r.1).CnAt r.2, ChOk ⟨r.1, ν.1⟩ (o ⟨r.1, ν.1⟩).1
          (chString (M.kind r.1).lab (fun j => (M.kind r.1).len j ν) i fun k => g k ν) (fun id => y (M.rp r, id))
        then ∏ k : Fin (P.num n o r.1 * ub), (M.kind r.1).tab r.2 (i k) (fun e =>
          (slotBits (P.num n o r.1) (P.ids n o ⟨r.1, e.1⟩) fun id => y (M.rp r, id)).getD k false) (g k) else 0)
  rw [hsig, Finset.univ_sigma_univ]
  refine Fintype.sum_equiv (bkEquiv (M.kind r.1) r.2 (P.num n o r.1 * ub)) _ _ fun f => ?_
  have key : (∀ ν : (M.kind r.1).CnAt r.2, ChOk ⟨r.1, ν.1⟩ (o ⟨r.1, ν.1⟩).1
        (chS (M.kind r.1) r.2 f ν) (fun id => y (M.rp r, id))) ↔
      (∀ c ∈ (roleStep P n o grp g ub r).wr, y c = roleV ub r f c.2) ∧
        ∀ ν : (M.kind r.1).CnAt r.2, ucount ub (chS (M.kind r.1) r.2 f ν) = (o ⟨r.1, ν.1⟩).1 + 1 := by
    constructor
    · intro h
      refine ⟨?_, fun ν => (h ν).1⟩
      rintro ⟨a, id⟩ hc
      obtain ⟨h4, h5, h6⟩ := mem_filter.1 hc
      simp only at h5
      subst h5
      cases id using Nc.G.Uid.splitId with
      | init _ _ _ => simp [isNewOf] at h6
      | new ν k =>
        simp only [isNewOf, decide_eq_true_eq] at h6
        obtain ⟨ν, rfl⟩ := exists_cnAt h6 (mem_dom.1 h4).2.2
        simp only
        rw [roleV_new]
        exact (h ν).2 k
    · rintro ⟨h1, h2⟩ ν
      refine ⟨h2 ν, fun k => ?_⟩
      by_cases hk : k ≤ o ⟨r.1, ν.1⟩
      · have hc : (M.rp r, G.Uid.new ⟨r.1, ν.1⟩ k) ∈ (roleStep P n o grp g ub r).wr := by
          refine mem_filter.2 ⟨mem_dom.2 ⟨hr, G.Plan.new_mem_seenAt.2 ⟨r.1.2, hk⟩, holds_cnAt ν k⟩, rfl, ?_⟩
          simp [isNewOf]
        have := h1 _ hc
        rw [roleV_new] at this
        exact this
      · have : y (M.rp r, G.Uid.new ⟨r.1, ν.1⟩ k) = none :=
          hy _ fun h => hk (G.Plan.new_mem_seenAt.1 (mem_dom.1 h).2.1).2
        show y (M.rp r, G.Uid.new ⟨r.1, ν.1⟩ k) = _
        rw [this]
        refine (unitsOf_eq_none.2 ?_).symm
        have h3 : (o ⟨r.1, ν.1⟩).1 < k.1 := not_le.1 hk
        show ucount ub (chS (M.kind r.1) r.2 f ν) ≤ k.1
        rw [h2 ν]
        exact h3
  by_cases h1 : ∀ c ∈ (roleStep P n o grp g ub r).wr, y c = roleV ub r f c.2
  · by_cases h2 : ∀ ν : (M.kind r.1).CnAt r.2, ucount ub (chS (M.kind r.1) r.2 f ν) = (o ⟨r.1, ν.1⟩).1 + 1
    · exact (if_pos h1).trans ((if_pos ⟨hne, h2⟩).trans (if_pos (key.2 ⟨h1, h2⟩)).symm)
    · exact (if_pos h1).trans ((if_neg fun h => h2 h.2).trans (if_neg fun h => h2 (key.1 h).2).symm)
  · exact (if_neg h1).trans (if_neg fun h => h1 (key.1 h).1).symm
theorem prod_phi {y : Cell M U0 U1 → UW ub} (hy : ∀ c, c ∉ dom n o grp g → y c = none) :
    ((steps mu T cb P q x ρ n o grp g ub).map fun s => s.phi y).prod =
      ∏ a ∈ univ.filter (fun a => grp a = g), G.tabFinal mu T cb P q x ρ n o a fun id => y (a, id) := by
  classical
  rw [steps, List.map_append, List.prod_append, List.map_map, List.map_map]
  have e1 : ((baseList grp g).map ((fun s => s.phi y) ∘ baseStep mu T cb q x ρ n o grp g ub)).prod =
      ∏ p ∈ univ.filter (fun p => grp (Fin.castAdd A' p) = g),
        G.tabInit mu T cb q x (fun s => ρ s p) (fun a b => (n a b).1) p fun id => y (Fin.castAdd A' p, id) := by
    rw [← List.prod_toFinset _ nodup_baseList]
    refine Finset.prod_congr ?_ fun p hp => phi_baseStep (mem_filter.1 hp).2 hy
    ext p
    simp [mem_baseList]
  have hnd : (roleList grp g M).Nodup := pairwise_roleList.imp fun h => h.1
  have e2 : ((roleList grp g M).map ((fun s => s.phi y) ∘ roleStep P n o grp g ub)).prod =
      ∏ r ∈ univ.filter (fun r => grp (M.rp r) = g), G.roleAt P n o r fun id => y (M.rp r, id) := by
    rw [← List.prod_toFinset _ hnd]
    refine Finset.prod_congr ?_ fun r hr => phi_roleStep (mem_filter.1 hr).2 hy
    ext r
    simp [mem_roleList]
  rw [e1, e2]
  have e3 : ∀ a, (G.tabFinal mu T cb P q x ρ n o a fun id => y (a, id)) =
      G.initAll mu T cb A' q x ρ n a (fun id => y (a, id)) *
        ∏ r : M.R, if M.rp r = a then G.roleAt P n o r (fun id => y (a, id)) else 1 := by
    intro a
    rw [G.tabFinal_eq, G.partyTab]
  rw [Finset.prod_congr rfl fun a _ => e3 a, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_filter, Finset.prod_filter]
    have h := Fin.prod_univ_add (fun a : Fin (K + K + A') => if grp a = g then
      G.initAll mu T cb A' q x ρ n a (fun id => y (a, id)) else 1)
    refine Eq.trans ?_ h.symm
    have h1 : (∏ p : Fin A', if grp (Fin.natAdd (K + K) p) = g then
        G.initAll mu T cb A' q x ρ n (Fin.natAdd (K + K) p) (fun id => y (Fin.natAdd (K + K) p, id)) else 1) = 1 := by
      refine Finset.prod_eq_one fun p _ => ?_
      rw [G.initAll, Fin.addCases_right, ite_self]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [G.initAll, Fin.addCases_left]
  · rw [Finset.prod_comm, Finset.prod_filter]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Finset.prod_ite_eq]
    simp only [mem_filter, mem_univ, true_and]
open Classical in
theorem grpVal_eq_exec [Fintype Gr] (hP : P.Ok cap) (b : G.Uid (K + K) U0 M.N U1 → UW ub) :
    G.grpVal mu T cb P q x ρ n o grp g b = WStep.exec (steps mu T cb P q x ρ n o grp g ub)
      (fun y => if GAgree (G.hold0 M.np) (G.hold1 M.np) grp g (P.cur n o E) b (fun a id => y (a, id)) then 1 else 0)
      (fun _ => none) := by
  rw [← WStep.sum_eq_exec _ (seq_steps hP), G.grpVal, groupVal]
  refine Finset.sum_equiv (Equiv.curry (Fin (K + K + A')) (G.Uid (K + K) U0 M.N U1) (UW ub)).symm ?_ ?_
  · intro y
    rw [mem_gcontents_iff, mem_filter]
    simp only [mem_univ, true_and, wrs_steps]
    constructor
    · rintro h ⟨a, id⟩ hc
      exact h a id fun h' => hc (mem_dom.2 h')
    · intro h a id hc
      exact h (a, id) fun h' => hc (mem_dom.1 h')
  · intro y hy
    rw [mem_gcontents_iff] at hy
    have hy' : ∀ c, c ∉ dom n o grp g → (Equiv.curry (Fin (K + K + A')) (G.Uid (K + K) U0 M.N U1) (UW ub)).symm y c = none := by
      rintro ⟨a, id⟩ hc
      exact hy a id fun h' => hc (mem_dom.2 h')
    rw [prod_phi hy', mul_ite, mul_one, mul_zero]
    rfl
end Nc.Grp
end

-- Nc.Grp.Group
section
namespace Nc.Grp
open NS1 NS1.Tree Finset Nc.G Nc.Cut
variable {A : Type} [CommRing A] {θ : List Bool → A}
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
  {A' K E U0 U1 ub c T cap : ℕ} {Gr : Type} [DecidableEq Gr]
  {mu : Letter S Unit Γ → Matrix Q Q A} {cb : Option Γ → Fin c → Bool} {kinds : List (Σ L : G.Law A, L.Ro)}
  {M : Sys A (K + K + A') E} {P : G.Plan M U0 U1} {q : Fin (K + 1) → Q} {x : Fin K → List Γ}
  {ρ : Option S → Fin (K + K) → RowData (K + K)} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
  {o : M.N → Fin U1} {grp : Fin (K + K + A') → Gr} {g : Gr}
  {key : Cell M U0 U1 → List Bool} {dkey : Fin (K + K) × Fin U0 → List Bool} {tg : M.R → ℕ}
theorem sumL_steps {ι : Type} (l : List ι) (I : ι → List Ins) (s : ι → WStep A (Cell M U0 U1) (UW ub))
    (h : ∀ i ∈ l, StepOK (S := S) θ T mu cb kinds key (I i) (s i)) (J : List Ins) (G : (Cell M U0 U1 → UW ub) → A)
    (hJ : ∀ t σ, Rep ub key t σ → sumL (scriptSem (S := S) θ mu cb kinds T ub J t) (fun _ => 1) = G σ) (t : Tree)
    (σ : Cell M U0 U1 → UW ub) (hr : Rep ub key t σ) :
    sumL (scriptSem (S := S) θ mu cb kinds T ub (l.flatMap I ++ J) t) (fun _ => 1) = WStep.exec (l.map s) G σ := by
  induction l generalizing t σ with
  | nil => exact hJ t σ hr
  | cons i l ih =>
    rw [List.flatMap_cons, List.append_assoc, sumL_script_append, List.map_cons, WStep.exec]
    exact h i List.mem_cons_self t σ _ _ hr fun t' σ' hr' => ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) t' σ' hr'
def EndOk (grp : Fin (K + K + A') → Gr) (g : Gr) (σ : Cell M U0 U1 → UW ub) (b : G.Uid (K + K) U0 M.N U1 → UW ub)
    (id : G.Uid (K + K) U0 M.N U1) : Prop :=
  (grp (G.hold0 M.np id) = g → grp (G.hold1 M.np id) = g →
      uwBits (σ (G.hold0 M.np id, id)) = uwBits (σ (G.hold1 M.np id, id))) ∧
    (grp (G.hold0 M.np id) = g → grp (G.hold1 M.np id) ≠ g → uwBits (σ (G.hold0 M.np id, id)) = uwBits (b id)) ∧
    (grp (G.hold0 M.np id) ≠ g → grp (G.hold1 M.np id) = g → uwBits (σ (G.hold1 M.np id, id)) = uwBits (b id))
open Classical in
theorem sumL_end (b : G.Uid (K + K) U0 M.N U1 → UW ub) (l : List (G.Uid (K + K) U0 M.N U1)) (t : Tree)
    (σ : Cell M U0 U1 → UW ub) (hr : Rep ub key t σ) :
    sumL (scriptSem (S := S) θ mu cb kinds T ub (l.filterMap fun id =>
      if grp (G.hold0 M.np id) = g then
        if grp (G.hold1 M.np id) = g then some (.both (key (G.hold0 M.np id, id)) (key (G.hold1 M.np id, id)))
        else some (.one (key (G.hold0 M.np id, id)) (uwBits (b id)))
      else if grp (G.hold1 M.np id) = g then some (.one (key (G.hold1 M.np id, id)) (uwBits (b id)))
      else none) t) (fun _ => 1) =
    if ∀ id ∈ l, EndOk grp g σ b id then 1 else 0 := by
  have hof : ∀ v w : List Bool, ofBits v = ofBits w ↔ v = w := fun v w => ofBits_injective.eq_iff
  induction l with
  | nil => simp [sumL_script_nil]
  | cons id l ih =>
    have hcons : (∀ i ∈ id :: l, EndOk grp g σ b i) ↔ EndOk grp g σ b id ∧ ∀ i ∈ l, EndOk grp g σ b i :=
      List.forall_mem_cons
    by_cases h0 : grp (G.hold0 M.np id) = g
    · by_cases h1 : grp (G.hold1 M.np id) = g
      · rw [List.filterMap_cons_some (by rw [if_pos h0, if_pos h1]), sumL_script_cons, insSem]
        simp only [hr.2, hof]
        by_cases he : uwBits (σ (G.hold0 M.np id, id)) = uwBits (σ (G.hold1 M.np id, id))
        · rw [if_pos he, sumL_single, ih]
          refine if_congr ?_ rfl rfl
          rw [hcons]
          simp [EndOk, h0, h1, he]
        · rw [if_neg he, sumL_nil, if_neg fun h => he ((hcons.1 h).1.1 h0 h1)]
      · rw [List.filterMap_cons_some (by rw [if_pos h0, if_neg h1]), sumL_script_cons, insSem]
        simp only [hr.2, hof]
        by_cases he : uwBits (σ (G.hold0 M.np id, id)) = uwBits (b id)
        · rw [if_pos he, sumL_single, ih]
          refine if_congr ?_ rfl rfl
          rw [hcons]
          simp [EndOk, h0, h1, he]
        · rw [if_neg he, sumL_nil, if_neg fun h => he ((hcons.1 h).1.2.1 h0 h1)]
    · by_cases h1 : grp (G.hold1 M.np id) = g
      · rw [List.filterMap_cons_some (by rw [if_neg h0, if_pos h1]), sumL_script_cons, insSem]
        simp only [hr.2, hof]
        by_cases he : uwBits (σ (G.hold1 M.np id, id)) = uwBits (b id)
        · rw [if_pos he, sumL_single, ih]
          refine if_congr ?_ rfl rfl
          rw [hcons]
          simp [EndOk, h0, h1, he]
        · rw [if_neg he, sumL_nil, if_neg fun h => he ((hcons.1 h).1.2.2 h0 h1)]
      · rw [List.filterMap_cons_none (by rw [if_neg h0, if_neg h1]), ih]
        refine if_congr ?_ rfl rfl
        rw [hcons]
        simp [EndOk, h0, h1]
theorem uwBits_injective (hub : 0 < ub) : Function.Injective (uwBits (ub := ub)) := by
  intro v w h
  by_cases hv : v = none
  · by_cases hw : w = none
    · rw [hv, hw]
    · have := (uwBits_ne_nil hub w).2 hw
      rw [← h, hv] at this
      exact absurd rfl this
  · by_cases hw : w = none
    · have := (uwBits_ne_nil hub v).2 hv
      rw [h, hw] at this
      exact absurd rfl this
    · exact G.uwBits_inj hv hw h
theorem rep_nil : Rep ub key .nil (fun _ : Cell M U0 U1 => none) :=
  ⟨tOk_nil ub, fun c => by rw [tget_nil]; rfl⟩
theorem sumL_script [Fintype Gr] (hkey : Function.Injective (Sum.elim key dkey)) (hub : 0 < ub) (hP : P.Ok cap)
    (hmu : ∀ z q q', ∃ e : WE, e.val θ = mu z q q') (hx : ∀ κ, (x κ).length ≤ T)
    (hρ : ∀ s p, (ρ s p).1 = false → (ρ s p).2.1 ≤ (ρ s p).2.2)
    (hkind : ∀ r, kinds[tg r]? = some ⟨M.kind r.1, r.2⟩)
    (htab : ∀ (r : M.R) i y h, ∃ e : WE, e.val θ = (M.kind r.1).tab r.2 i y h)
    (b : G.Uid (K + K) U0 M.N U1 → UW ub) :
    sumL (scriptSem (S := S) θ mu cb kinds T ub
      (script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b) .nil) (fun _ => 1) =
      G.grpVal mu T cb P q x ρ n o grp g b := by
  classical
  rw [grpVal_eq_exec hP]
  have hk : Function.Injective key := key_injective hkey
  let I : Fin (K + K) ⊕ M.R → List Ins := Sum.elim (baseIns (fun z => (qn Q z : ℕ)) cb q x ρ n key dkey)
    fun r => [roleIns P n o key tg r]
  let s : Fin (K + K) ⊕ M.R → WStep A (Cell M U0 U1) (UW ub) := Sum.elim (baseStep mu T cb q x ρ n o grp g ub)
    (roleStep P n o grp g ub)
  let l : List (Fin (K + K) ⊕ M.R) := (baseList (A' := A') grp g).map Sum.inl ++ (roleList grp g M).map Sum.inr
  have hl : l.map s = steps mu T cb P q x ρ n o grp g ub := by
    simp only [l, s, List.map_append, List.map_map, steps]
    rfl
  have hI : script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b = l.flatMap I ++ endIns P n o grp g key b := by
    simp only [l, I, List.flatMap_append, List.flatMap_map, script, Sum.elim_inl, Sum.elim_inr]
    rw [flatMap_single]
  rw [hI, ← hl]
  refine sumL_steps (key := key) l I s ?_ _ _ ?_ _ _ rep_nil
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
      exact stepOK_base hkey hub hmu hx (mem_baseList.1 hp) fun s => hρ s p
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hi
      exact stepOK_role hk hub (mem_roleList.1 hr) (hkind r) (htab r)
  · intro t σ hr
    rw [endIns, sumL_end b _ t σ hr]
    refine if_congr ?_ rfl rfl
    have huw : ∀ v w : UW ub, uwBits v = uwBits w ↔ v = w := fun v w => (uwBits_injective hub).eq_iff
    simp only [List.mem_filter, G.allIds, Finset.mem_toList, mem_univ, true_and, decide_eq_true_eq, EndOk, huw]
    constructor
    · intro h
      exact ⟨fun id hid => (h id hid).1, fun id hid => (h id hid).2.1, fun id hid => (h id hid).2.2⟩
    · intro h id hid
      exact ⟨h.1 id hid, h.2.1 id hid, h.2.2 id hid⟩
theorem insOk_script (hkind : ∀ r, kinds[tg r]? = some ⟨M.kind r.1, r.2⟩) (b : G.Uid (K + K) U0 M.N U1 → UW ub) :
    ∀ i ∈ script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b, InsOk S Q c kinds i := by
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨p, -, hi⟩ := List.mem_flatMap.1 hi
      rcases List.mem_cons.1 hi with rfl | hi
      · refine Fin.addCases (motive := fun p => InsOk S Q c kinds (Fin.addCases (motive := fun _ => Ins)
          (fun κ => .block (qn Q (q κ.castSucc)) (qn Q (q κ.succ)) (bodyOf ρ n key dkey (Fin.castAdd K κ)))
          (fun κ => .input ((x κ).map fun a => List.ofFn (cb (some a))).reverse (bodyOf ρ n key dkey (Fin.natAdd K κ))) p))
          ?_ ?_ p
        · intro κ
          rw [Fin.addCases_left]
          exact ⟨(qn Q _).2, (qn Q _).2⟩
        · intro κ
          rw [Fin.addCases_right]
          intro a ha
          rw [List.mem_reverse] at ha
          obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
          simp
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
        trivial
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hi
      exact ⟨_, hkind r, by simp [slList]⟩
  · obtain ⟨id, -, h⟩ := List.mem_filterMap.1 hi
    split_ifs at h
    · simp only [Option.some.injEq] at h
      subst h
      trivial
    · simp only [Option.some.injEq] at h
      subst h
      trivial
    · simp only [Option.some.injEq] at h
      subst h
      trivial
end Nc.Grp
end

-- Nc.Cut.Facts
section
namespace Nc.Cut
open Finset
variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {K U0 E U1 : ℕ} {mu : Letter S Unit Γ → Matrix Q Q F} {T : ℕ} {ub : ℕ} {c : ℕ}
  {cb : Option Γ → Fin c → Bool}
theorem sum_div_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) : ∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans Nat.div_add_div_le_add_div
theorem sum_length_cat {A : ℕ} (X : Fin A → List Γ) : ∑ b, (X b).length = (cat X).length := by
  rw [cat, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  rfl
theorem sum_ucount_le {A : ℕ} {X : Option S → Fin A → List Γ} (h : ∑ s, (cat (X s)).length ≤ T) :
    ∑ b, ucount ub (strOf cb fun s => X s b) ≤ (T + A * (Fintype.card S + 1)) * c / ub + A := by
  have e1 : ∀ b, ucount ub (strOf cb fun s => X s b) =
      (∑ s, (X s b).length + (Fintype.card S + 1)) * c / ub + 1 := by
    intro b
    rw [ucount, length_strOf]
  simp only [e1]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  refine Nat.add_le_add_right ((sum_div_le _ _ _).trans (Nat.div_le_div_right ?_)) _
  rw [← Finset.sum_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [sum_length_cat, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.add_le_add_right h _
end Nc.Cut
end

-- Nc.Grp.Facts
section
namespace Nc.Grp
open NS1 NS1.Tree Finset Nc.G Nc.Cut
variable {A B' : Type} [CommRing A] [CommRing B'] {θ : List Bool → A} {α β ε : Type}
theorem snd_bindL (l : List (A × α)) (f : α → List (A × β)) :
    (bindL l f).map Prod.snd = (l.map Prod.snd).flatMap fun a => (f a).map Prod.snd := by
  simp only [bindL, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
theorem snd_foldL {f : ε → β → List (A × β)} {f' : ε → β → List (B' × β)}
    (h : ∀ x s, (f x s).map Prod.snd = (f' x s).map Prod.snd) (xs : List ε) (s : β) :
    (foldL f xs s).map Prod.snd = (foldL f' xs s).map Prod.snd := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [foldL, foldL, snd_bindL, snd_bindL, h]
    exact List.flatMap_congr fun a _ => ih a
theorem snd_segsL (sep : List Bool) (items : List Item) (accs : List (List Bool)) :
    (segsL A sep items accs).map Prod.snd = (segsL B' sep items accs).map Prod.snd := by
  refine snd_foldL (fun it s => ?_) items accs
  simp [segOne]
variable {S : Type} [Fintype S] [DecidableEq S]
theorem snd_packSem (sep : List Bool) (ub : ℕ) (B : Body) (o : Outs S) (t : Tree) :
    (packSem A sep ub B o t).map Prod.snd = (packSem B' sep ub B o t).map Prod.snd := by
  simp only [packSem, snd_bindL, snd_segsL (A := A) (B' := B'), encT, List.map_map, Function.comp_def]
def Ones (l : List (A × α)) : Prop := ∀ p ∈ l, p.1 = 1
theorem Ones.bindL {l : List (A × α)} {f : α → List (A × β)} (hl : Ones l) (hf : ∀ a, Ones (f a)) : Ones (bindL l f) := by
  intro p hp
  unfold Grp.bindL at hp
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  simp only [hl a ha, hf _ r hr, mul_one]
theorem ones_map (l : List α) (g : α → β) : Ones (l.map fun t => ((1 : A), g t)) := by
  intro p hp
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  rfl
theorem Ones.foldL {f : ε → β → List (A × β)} (hf : ∀ x s, Ones (f x s)) (xs : List ε) (s : β) : Ones (foldL f xs s) := by
  induction xs generalizing s with
  | nil =>
    intro p hp
    rw [Grp.foldL, List.mem_singleton] at hp
    rw [hp]
  | cons x xs ih => exact Ones.bindL (hf x s) ih
theorem ones_packSem (sep : List Bool) (ub : ℕ) (B : Body) (o : Outs S) (t : Tree) : Ones (packSem A sep ub B o t) := by
  have hs : ∀ items accs, Ones (segsL A sep items accs) := fun items accs =>
    Ones.foldL (fun it s => ones_map _ _) items accs
  refine (hs _ _).bindL fun sR => (ones_map _ _).bindL fun t1 => (hs _ _).bindL fun sC => ones_map _ _
theorem sumL_ones {l : List (ℤ × α)} (h : Ones l) : sumL l (fun _ => 1) = l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [sumL_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq), h p List.mem_cons_self, List.length_cons]
    push_cast
    ring
theorem foldL_ne_nil {f : ε → β → List (A × β)} {xs : List ε} {s : β} (h : foldL f xs s ≠ []) :
    ∀ x ∈ xs, ∃ s', f x s' ≠ [] := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rw [foldL] at h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨a, ha, r, hr, -⟩ := mem_bindL hp
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨s, List.ne_nil_of_mem ha⟩
    · exact ih (List.ne_nil_of_mem hr) y hy
variable {Γ Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]
  {A' K E U0 U1 ub c T cap : ℕ} {Gr : Type} [DecidableEq Gr]
  {mu : Letter S Unit Γ → Matrix Q Q A} {cb : Option Γ → Fin c → Bool} {kinds : List (Σ L : G.Law A, L.Ro)}
  {M : Sys A (K + K + A') E} {P : G.Plan M U0 U1} {q : Fin (K + 1) → Q} {x : Fin K → List Γ}
  {ρ : Option S → Fin (K + K) → RowData (K + K)} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
  {o : M.N → Fin U1} {grp : Fin (K + K + A') → Gr} {g : Gr}
  {key : Cell M U0 U1 → List Bool} {dkey : Fin (K + K) × Fin U0 → List Bool} {tg : M.R → ℕ}
theorem mem_runL_sim (k : ℕ) (s : TSt (Fintype.card Q) 0 (nT S + nT S) (List Bool)) :
    ∀ r ∈ runL θ (simTab θ mu cb) k s, ∃ w : List (Letter S Unit Γ), w.length = k ∧
      r.2.2.2 = fun j => w.reverse.flatMap (fun z => pushOf cb z j) ++ s.2.2 j := by
  induction k generalizing s with
  | zero =>
    intro r hr
    rw [runL, List.replicate_zero, foldL, List.mem_singleton] at hr
    subst hr
    exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    intro r hr
    rw [runL, List.replicate_succ, foldL] at hr
    obtain ⟨a, ha, r', hr', e⟩ := mem_bindL hr
    obtain ⟨op, hop, rfl⟩ := List.mem_map.1 ha
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hop
    obtain ⟨w, hw, e'⟩ := ih _ r' hr'
    refine ⟨z.1 :: w, by rw [List.length_cons, hw], ?_⟩
    rw [e, e']
    funext j
    simp [Opt.app]
theorem mem_simSem {T : ℕ} {a b : Fin (Fintype.card Q)} {r : A × Outs S} (h : r ∈ simSem θ mu cb T a b) :
    ∃ w : List (Letter S Unit Γ), w.length = T ∧ r.2 = outsOf cb w := by
  obtain ⟨s, hs, z, hz, e⟩ := mem_bindL h
  obtain ⟨w, hw, e'⟩ := mem_runL_sim T _ s hs
  refine ⟨w, hw, ?_⟩
  split_ifs at hz
  · rw [List.mem_singleton] at hz
    rw [e, hz]
    simp only
    rw [e']
    funext j
    simp [outsOf]
  · simp at hz
theorem exists_of_pack (hub : 0 < ub) {p : Fin (K + K)}
    (hρ : ∀ s, (ρ s p).1 = false → (ρ s p).2.1 ≤ (ρ s p).2.2) {wl rl : Option S → List Γ}
    (hwl : ∀ s, (wl s).length ≤ T) (hrl : ∀ s, (rl s).length ≤ T) {out : Outs S}
    (h1 : ∀ i, out (Fin.castAdd (nT S) i) = ((wl ((tapes S).get i)).map (code cb)).reverse)
    (h2 : ∀ i, out (Fin.natAdd (nT S) i) = ((rl ((tapes S).get i)).map (code cb)).reverse) {t : Tree}
    (h : packSem A (sepOf cb) ub (bodyOf ρ n key dkey p) out t ≠ []) :
    ∃ R C : Option S → Fin (K + K) → List Γ, (∀ s, cat (R s) = wl s) ∧ (∀ s, cat (C s) = rl s) ∧
      (∀ b, ucount ub (strOf cb fun s => R s b) = n p b) ∧ ∀ b, ucount ub (strOf cb fun s => C s b) = n b p := by
  have hK : 0 < K + K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2
  have h3 : packSem ℤ (sepOf cb) ub (bodyOf ρ n key dkey p) out t ≠ [] := by
    intro h0
    have := snd_packSem (A := A) (B' := ℤ) (sepOf cb) ub (bodyOf ρ n key dkey p) out t
    rw [h0, List.map_nil, List.map_eq_nil_iff] at this
    exact h this
  have h4 := sumL_ones (ones_packSem (A := ℤ) (sepOf cb) ub (bodyOf ρ n key dkey p) out t)
  rw [sumL_pack hub hK hρ hwl hrl h1 h2] at h4
  have h5 : ((packSem ℤ (sepOf cb) ub (bodyOf ρ n key dkey p) out t).length : ℤ) ≠ 0 := by
    have := List.length_pos_iff.2 h3
    omega
  rw [← h4] at h5
  obtain ⟨R, -, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
  split_ifs at hC with hc
  · exact ⟨R.words, C.words, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
  · exact absurd rfl hC
theorem sum_wr_le (w : List (Letter S Unit Γ)) : ∑ s, (wr w s).length ≤ w.length := by
  have h1 : ∑ z, (emit w z).length ≤ w.length := by
    unfold emit
    rw [sum_length_proj]
    exact List.reduceOption_length_le w
  refine le_trans ?_ h1
  rw [Fintype.sum_option]
  simp only [wr, List.length_nil, zero_add]
  rw [← Finset.sum_image (f := fun z : Ch S Unit => (emit w z).length) (s := univ) (g := fun s : S => .tp s false)]
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · intro s _ s' _ e
    simpa [Ch.tp, Ch] using e
theorem sum_rdr_le (w : List (Letter S Unit Γ)) : ∑ s, (rdr w s).length ≤ w.length := by
  have h1 : ∑ z, (emit w z).length ≤ w.length := by
    unfold emit
    rw [sum_length_proj]
    exact List.reduceOption_length_le w
  refine le_trans ?_ h1
  let f : Option S → Ch S Unit := fun s => s.elim (.inp ()) fun s => .tp s true
  have hf : ∑ s, (rdr w s).length = ∑ s, (emit w (f s)).length := by
    refine Finset.sum_congr rfl fun s _ => ?_
    cases s <;> simp [f, rdr]
  have inj : Function.Injective f := by
    intro s s' e
    cases s <;> cases s' <;> simp [f, Ch.tp, Ch.inp, Ch] at e ⊢
    exact e
  rw [hf, ← Finset.sum_image (f := fun z : Ch S Unit => (emit w z).length) (s := univ) (g := f)
    fun s _ s' _ e => inj e]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
theorem count_of_accept (hub : 0 < ub) (hx : ∀ κ, (x κ).length ≤ T)
    (hρ : ∀ s p, (ρ s p).1 = false → (ρ s p).2.1 ≤ (ρ s p).2.2) {b : G.Uid (K + K) U0 M.N U1 → UW ub} {t : Tree}
    (h : scriptSem (S := S) θ mu cb kinds T ub
      (script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b) t ≠ []) {p : Fin (K + K)}
    (hp : grp (Fin.castAdd A' p) = g) :
    ∑ b, ((n p b : ℕ) + n b p) ≤ 2 * ((T + (K + K) * (Fintype.card S + 1)) * c / ub + (K + K)) := by
  have hmem : Fin.addCases (motive := fun _ => Ins)
      (fun κ => .block (qn Q (q κ.castSucc)) (qn Q (q κ.succ)) (bodyOf ρ n key dkey (Fin.castAdd K κ)))
      (fun κ => .input ((x κ).map fun a => List.ofFn (cb (some a))).reverse (bodyOf ρ n key dkey (Fin.natAdd K κ))) p ∈
      script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, mem_baseList.2 hp, List.mem_cons_self⟩))
  obtain ⟨t', ht'⟩ := foldL_ne_nil h _ hmem
  have key1 : ∃ R C : Option S → Fin (K + K) → List Γ, ∑ s, (cat (R s)).length ≤ T ∧ ∑ s, (cat (C s)).length ≤ T ∧
      (∀ b, ucount ub (strOf cb fun s => R s b) = n p b) ∧ ∀ b, ucount ub (strOf cb fun s => C s b) = n b p := by
    revert ht'
    refine Fin.addCases (motive := fun p => insSem θ mu cb kinds T ub (Fin.addCases (motive := fun _ => Ins)
      (fun κ => .block (qn Q (q κ.castSucc)) (qn Q (q κ.succ)) (bodyOf ρ n key dkey (Fin.castAdd K κ)))
      (fun κ => .input ((x κ).map fun a => List.ofFn (cb (some a))).reverse (bodyOf ρ n key dkey (Fin.natAdd K κ))) p) t' ≠ [] →
      ∃ R C : Option S → Fin (K + K) → List Γ, ∑ s, (cat (R s)).length ≤ T ∧ ∑ s, (cat (C s)).length ≤ T ∧
      (∀ b, ucount ub (strOf cb fun s => R s b) = n p b) ∧ ∀ b, ucount ub (strOf cb fun s => C s b) = n b p) ?_ ?_ p
    · intro κ ht'
      rw [Fin.addCases_left, insSem, dif_pos ⟨(qn Q _).2, (qn Q _).2⟩] at ht'
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ ht'
      obtain ⟨a, ha, r', hr', -⟩ := mem_bindL hr
      obtain ⟨w, hw, ew⟩ := mem_simSem ha
      rw [ew] at hr'
      obtain ⟨R, C, h1, h2, h3, h4⟩ := exists_of_pack (A := A) (T := T) hub (fun s => hρ s _) (wl := wr w) (rl := rdr w)
        (fun s => hw ▸ length_wr w s) (fun s => hw ▸ length_rdr w s) (outsOf_left cb w) (outsOf_right cb w)
        (List.ne_nil_of_mem hr')
      refine ⟨R, C, ?_, ?_, h3, h4⟩
      · simp only [h1]
        exact hw ▸ sum_wr_le w
      · simp only [h2]
        exact hw ▸ sum_rdr_le w
    · intro κ ht'
      rw [Fin.addCases_right, insSem] at ht'
      obtain ⟨R, C, h1, h2, h3, h4⟩ := exists_of_pack (A := A) (T := T) hub (fun s => hρ s _)
        (wl := fun s => if s = none then x κ else []) (rl := fun _ => [])
        (fun s => by split_ifs; exacts [hx κ, Nat.zero_le _]) (fun s => Nat.zero_le _)
        (fun i => inOuts_left cb (x κ) i) (fun i => inOuts_right cb (x κ) i) ht'
      refine ⟨R, C, ?_, ?_, h3, h4⟩
      · simp only [h1]
        rw [Fintype.sum_option]
        simpa using hx κ
      · simp only [h2]
        simp
  obtain ⟨R, C, h1, h2, h3, h4⟩ := key1
  have e1 : ∑ b, (n p b : ℕ) ≤ (T + (K + K) * (Fintype.card S + 1)) * c / ub + (K + K) := by
    rw [Finset.sum_congr rfl fun b _ => (h3 b).symm]
    exact sum_ucount_le h1
  have e2 : ∑ b, (n b p : ℕ) ≤ (T + (K + K) * (Fintype.card S + 1)) * c / ub + (K + K) := by
    rw [Finset.sum_congr rfl fun b _ => (h4 b).symm]
    exact sum_ucount_le h2
  rw [Finset.sum_add_distrib]
  omega
theorem mem_runL_roleTab (L : G.Law A) (p : L.Ro) (B : ℕ) (s : TSt 1 (slList L p).length (cnList L p).length Bool) :
    ∀ r ∈ runL θ (roleTab θ L p) B s, ∃ f : Fin B → Bk L p,
      ∀ j, r.2.2.2 j = (chS L p f ((cnList L p).get j)).reverse ++ s.2.2 j := by
  induction B generalizing s with
  | zero =>
    intro r hr
    rw [runL, List.replicate_zero, foldL, List.mem_singleton] at hr
    subst hr
    exact ⟨Fin.elim0, fun j => by simp [chS, G.chString]⟩
  | succ B ih =>
    intro r hr
    rw [runL, List.replicate_succ, foldL] at hr
    obtain ⟨a, ha, r', hr', e⟩ := mem_bindL hr
    obtain ⟨op, hop, rfl⟩ := List.mem_map.1 ha
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hop
    obtain ⟨f, hf⟩ := ih _ r' hr'
    refine ⟨Fin.cons z f, fun j => ?_⟩
    rw [e, hf, chS_cons]
    simp [Opt.app]
theorem putsL_ne_nil {kss : List (List (List Bool))} {strs : List (List Bool)} {t : Tree} (h : putsL ub kss strs t ≠ [])
    {P : List (List (List Bool) × List Bool)} (hub : 0 < ub) (h1 : kss = P.map Prod.fst)
    (h2 : strs = P.map fun p => p.2 ++ [true]) : ∀ p ∈ P, ucount ub p.2 = p.1.length := by
  rw [h1, h2, putsL_eq hub] at h
  by_contra hc
  rw [if_neg hc] at h
  exact h rfl
theorem outcome_of_accept (hub : 0 < ub) (hkind : ∀ r, kinds[tg r]? = some ⟨M.kind r.1, r.2⟩)
    {b : G.Uid (K + K) U0 M.N U1 → UW ub} {t : Tree}
    (h : scriptSem (S := S) θ mu cb kinds T ub
      (script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b) t ≠ []) {r : M.R} (hr : grp (M.rp r) = g) :
    ∃ ι : Fin (P.num n o r.1 * ub) → (M.kind r.1).I, ∀ ν : (M.kind r.1).CnAt r.2,
      (o ⟨r.1, ν.1⟩ : ℕ) = (∑ k, ((M.kind r.1).lam + (M.kind r.1).len (ι k) ν.1)) / ub := by
  have hmem : roleIns P n o key tg r ∈ script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨r, mem_roleList.2 hr, rfl⟩))
  obtain ⟨t', ht'⟩ := foldL_ne_nil h _ hmem
  rw [roleIns, insSem, hkind] at ht'
  simp only [roleSem] at ht'
  split_ifs at ht' with hs
  swap
  · exact absurd rfl ht'
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ ht'
  obtain ⟨a, ha, z', hz', -⟩ := mem_bindL hz
  obtain ⟨f, hf⟩ := mem_runL_roleTab (M.kind r.1) r.2 _ _ a ha
  have hne : putsL ub ((univ : Finset ((M.kind r.1).CnAt r.2)).toList.map fun ν =>
      ((List.finRange U1).filter fun k => k ≤ o ⟨r.1, ν.1⟩).map fun k => key (M.rp r, .new ⟨r.1, ν.1⟩ k))
      (List.ofFn fun j => (a.2.2.2 j).reverse ++ [true]) t' ≠ [] :=
    List.ne_nil_of_mem (mem_encT hz')
  have hkeys : ((univ : Finset ((M.kind r.1).CnAt r.2)).toList.map fun ν =>
      ((List.finRange U1).filter fun k => k ≤ o ⟨r.1, ν.1⟩).map fun k => key (M.rp r, .new ⟨r.1, ν.1⟩ k)) =
      (PN o key r f).map Prod.fst := by
    rw [PN, List.map_map]
    rfl
  have hstr : (List.ofFn fun j => (a.2.2.2 j).reverse ++ [true]) = (PN o key r f).map fun z => z.2 ++ [true] := by
    rw [PN, List.map_map]
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp [hf]
  have hcnt := putsL_ne_nil hne hub hkeys hstr
  refine ⟨fun k => (f k).1, fun ν => ?_⟩
  have h1 := hcnt (kNew o key r ν, chS (M.kind r.1) r.2 f ν) (List.mem_map.2 ⟨ν, mem_cnList ν, rfl⟩)
  simp only at h1
  rw [length_kNew, ucount, Nat.add_right_cancel_iff] at h1
  rw [← h1]
  congr 1
  rw [chS, G.length_chString]
end Nc.Grp
end

-- Nc.Grp.GroupThm
section
namespace Nc.Grp
open NS1 NS1.Tree Finset Nc.G Nc.Cut
variable {A : Type} [CommRing A] {θ : List Bool → A}
variable {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {c : ℕ}
def grpTime (bT bub : List Bool) (l : List Ins) : ℕ :=
  (bT.length + 1) * (bval bT + 1) + (bub.length + 1) * (bval bub + 1) + (l.map (insCost (bval bT) (bval bub))).sum + l.length
theorem exists_group (mu : Letter S Unit Γ → Matrix Q Q A) (cb : Option Γ → Fin c → Bool)
    (kinds : List (Σ L : G.Law A, L.Ro)) (hmu : ∀ z q q', ∃ e : WE, e.val θ = mu z q q')
    (htab : ∀ z ∈ kinds, ∀ i y h, ∃ e : WE, e.val θ = z.1.tab z.2 i y h) :
    ∃ (GROUP : Fm) (κ : ℕ), ∀ {A' K E U0 U1 cap : ℕ} {Gr : Type} [DecidableEq Gr] [Fintype Gr]
      {M : Sys A (K + K + A') E} (P : G.Plan M U0 U1) (q : Fin (K + 1) → Q) (x : Fin K → List Γ)
      (ρ : Option S → Fin (K + K) → RowData (K + K)) (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1))
      (o : M.N → Fin U1) (grp : Fin (K + K + A') → Gr) (g : Gr) (key : Cell M U0 U1 → List Bool)
      (dkey : Fin (K + K) × Fin U0 → List Bool) (tg : M.R → ℕ) (bT bub : List Bool)
      (b : G.Uid (K + K) U0 M.N U1 → UW (bval bub)),
      Function.Injective (Sum.elim key dkey) → 0 < bval bub → P.Ok cap → (∀ κ, (x κ).length ≤ bval bT) →
      (∀ s p, (ρ s p).1 = false → (ρ s p).2.1 ≤ (ρ s p).2.2) → (∀ r, kinds[tg r]? = some ⟨M.kind r.1, r.2⟩) →
      Plain θ (κ * grpTime bT bub (script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b))
        (.cons GROUP.code (scriptT bT bub (script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b))) ∧
      pv θ (.cons GROUP.code (scriptT bT bub (script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b))) =
        G.grpVal mu (bval bT) cb P q x ρ n o grp g b ∧
      (evl θ GROUP (scriptT bT bub (script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b)) ≠ [] →
        (∀ p, grp (Fin.castAdd A' p) = g → ∑ b, ((n p b : ℕ) + n b p) ≤
          2 * ((bval bT + (K + K) * (Fintype.card S + 1)) * c / bval bub + (K + K))) ∧
        ∀ r : M.R, grp (M.rp r) = g → ∃ ι : Fin (P.num n o r.1 * bval bub) → (M.kind r.1).I,
          ∀ ν : (M.kind r.1).CnAt r.2,
            (o ⟨r.1, ν.1⟩ : ℕ) = (∑ k, ((M.kind r.1).lam + (M.kind r.1).len (ι k) ν.1)) / bval bub) := by
  obtain ⟨F, κ, hF⟩ := ex_group (S := S) (θ := θ) mu cb kinds (by simp [sepOf])
  refine ⟨F, κ, fun {A' K E U0 U1 cap Gr} _ _ {M} P q x ρ n o grp g key dkey tg bT bub b hkey hub hP hx hρ hkind => ?_⟩
  have h1 := hF bT bub (script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b) (insOk_script hkind b)
  have htab' : ∀ (r : M.R) i y h, ∃ e : WE, e.val θ = (M.kind r.1).tab r.2 i y h := fun r =>
    htab ⟨M.kind r.1, r.2⟩ (List.mem_of_getElem? (hkind r))
  have h2 := sumL_script (cb := cb) (kinds := kinds) (tg := tg) hkey hub hP hmu hx hρ hkind htab' (q := q) (o := o) (n := n)
    (grp := grp) (g := g) b
  obtain ⟨p1, p2⟩ := h1.plain
  refine ⟨p1, ?_, fun hacc => ?_⟩
  · rw [p2, ← h2, sumL, List.map_map]
    congr 1
    exact List.map_congr_left fun z _ => by simp
  · have hne : scriptSem (S := S) θ mu cb kinds (bval bT) (bval bub)
        (script (fun z => (qn Q z : ℕ)) cb P q x ρ n o grp g key dkey tg b) .nil ≠ [] := by
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hacc
      obtain ⟨-, -, z, hz, -⟩ := h1.evl.1 r hr
      obtain ⟨z', hz', -⟩ := List.mem_map.1 hz
      exact List.ne_nil_of_mem hz'
    exact ⟨fun p hp => count_of_accept hub hx hρ hne hp, fun r hr => outcome_of_accept hub hkind hne hr⟩
end Nc.Grp
end

namespace Paper
open NS1
universe v
def recode {T : Type} (z : T) (p : T → T → T) : Tree → T
  | .nil => z
  | .cons x y => p (recode z p x) (recode z p y)
def transFm {T D : Type} (f : Tree → T) (q : T → D) (id : D) (hd tl : D → D)
    (pair : D → D → D) (cond : D → D → D → D) (app : D → D → D) (coin fail : D) (wt bill : D → D) : Fm → D
  | .quote t => q (f t)
  | .id => id
  | .hd a => hd (transFm f q id hd tl pair cond app coin fail wt bill a)
  | .tl a => tl (transFm f q id hd tl pair cond app coin fail wt bill a)
  | .cons a b => pair (transFm f q id hd tl pair cond app coin fail wt bill a)
      (transFm f q id hd tl pair cond app coin fail wt bill b)
  | .ite a b c => cond (transFm f q id hd tl pair cond app coin fail wt bill a)
      (transFm f q id hd tl pair cond app coin fail wt bill b) (transFm f q id hd tl pair cond app coin fail wt bill c)
  | .run a b => app (transFm f q id hd tl pair cond app coin fail wt bill a)
      (transFm f q id hd tl pair cond app coin fail wt bill b)
  | .guess => coin
  | .fail => fail
  | .theta a => wt (transFm f q id hd tl pair cond app coin fail wt bill a)
  | .mul a => bill (transFm f q id hd tl pair cond app coin fail wt bill a)
end Paper
namespace Paper
open NS1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
variable {A : Type} [CommRing A] (θ : List Bool → A)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma portableSelf : (portable θ Tree (Run A) NS1.Tree.nil NS1.Tree.cons
    (fun p => Ev θ (Fm.ofTree p)) Run.cost Run.th Run.bill Run.out).choose := by
  classical
  apply (portable θ Tree (Run A) NS1.Tree.nil NS1.Tree.cons
    (fun p => Ev θ (Fm.ofTree p)) Run.cost Run.th Run.bill Run.out).choose_spec.mpr
  intro T F R z p hd tl sz len path q ident fst snd pair cond app coin fail wt bill read mk c v b out ev hclosed
  obtain ⟨hne, hhd, htl, hh0, ht0, hs0, hsz, hl0, hlen, hp0, hp,
    hm, hr0, hr, hq, hid, hf, hg, hc, hi, ha, hcoin, hfail, hw, hb⟩ := (closed θ T F R z p hd tl sz len path q ident fst snd pair cond app coin fail wt bill read mk c v b out ev).choose_spec.mp hclosed
  let t := recode z p
  have t0 : t .nil = z := rfl
  have tp : ∀ a b, t (.cons a b) = p (t a) (t b) := fun _ _ => rfl
  have hn : ∀ a, t a = z ↔ a = .nil := by
    intro a
    cases a <;> simp [t0,tp,hne]
  have tinj : Function.Injective t := by
    intro a
    induction a with
    | nil => intro x h; exact ((hn x).mp h.symm).symm
    | cons a y ih iy =>
      rintro (_ | ⟨a',y'⟩) h
      · exact absurd h (hne _ _)
      · rw [tp,tp] at h
        have e1 := congrArg hd h
        have e2 := congrArg tl h
        rw [hhd,hhd] at e1
        rw [htl,htl] at e2
        rw [ih e1, iy e2]
  have th : ∀ x, hd (t x) = t x.hd := by intro x; cases x <;> simp [t0,tp,hhd,hh0]
  have tt : ∀ x, tl (t x) = t x.tl := by intro x; cases x <;> simp [t0,tp,htl,ht0]
  have ts : ∀ x, sz (t x) = x.size := by
    intro x; induction x with
    | nil => exact hs0
    | cons a b ia ib => rw [tp,hsz,ia,ib,Tree.size]
  have tlg : ∀ x, len (t x) = x.len := by
    intro x; induction x with
    | nil => exact hl0
    | cons a b ia ib => rw [tp,hlen,ib,Tree.len]
  have tpath : ∀ x, path (t x) = x.path := by
    intro x
    induction x with
    | nil => exact hp0
    | cons a y _ ih => rw [tp,hp,ih,Tree.path]; simp [hn]
  let d := transFm t q ident fst snd pair cond app coin fail wt bill
  have tr : ∀ x, read (t x) = d (Fm.ofTree x) := by
    intro x
    induction x using (measure Tree.size).wf.induction with
    | h x ih =>
      cases x with
      | nil => rw [t0,hr0,Fm.ofTree]; rfl
      | cons o a =>
        have h1 := a.size_hd_le
        have h2 := a.size_tl_le
        have h3 := a.tl.size_hd_le
        have h4 := a.tl.size_tl_le
        have step : ∀ y : Tree, y.size ≤ a.size → read (t y) = d (Fm.ofTree y) :=
          fun y hy => ih y (by change y.size < o.size + a.size + 1; omega)
        rw [tp,hr,tlg,Fm.ofTree]
        simp only [th,tt,step a le_rfl,step a.hd h1,step a.tl h2,
          step a.tl.hd (h3.trans h2),step a.tl.tl (h4.trans h2)]
        generalize o.len = m
        cases m with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ m =>
              cases m with
              | zero => rfl
              | succ m =>
                cases m with
                | zero => rfl
                | succ m =>
                  cases m with
                  | zero => rfl
                  | succ m =>
                    cases m with
                    | zero => rfl
                    | succ m =>
                      cases m with
                      | zero => rfl
                      | succ m =>
                        cases m with
                        | zero => rfl
                        | succ m =>
                          cases m with
                          | zero => rfl
                          | succ m =>
                            cases m with
                            | zero => rfl
                            | succ m => rfl
  let g := fun r : Run A => mk r.cost r.th r.bill (t r.out)
  have gc : ∀ r, c (g r) = r.cost := fun r => (hm _ _ _ _).1
  have gv : ∀ r, v (g r) = r.th := fun r => (hm _ _ _ _).2.1
  have gb : ∀ r, b (g r) = r.bill := fun r => (hm _ _ _ _).2.2.1
  have go : ∀ r, out (g r) = t r.out := fun r => (hm _ _ _ _).2.2.2
  have gin : Function.Injective g := by
    intro r s he
    have c1 := congrArg c he
    have c2 := congrArg v he
    have c3 := congrArg b he
    have c4 := congrArg out he
    rw [gc,gc] at c1
    rw [gv,gv] at c2
    rw [gb,gb] at c3
    rw [go,go,tinj.eq_iff] at c4
    cases r; cases s; congr
  have : Nonempty (Run A) := ⟨.det 0 .nil⟩
  have inv := Function.leftInverse_invFun gin
  have ge : ∀ {a x l}, Ev θ a x l → ev (d a) (t x) (l.map g) := by
    intro a x l h
    induction h with
    | quote a x => exact hq _ _
    | id x => exact hid _
    | hd _ ih =>
      have hevv := hf _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,th,gc,gb,gv] at hevv ⊢
      exact hevv
    | tl _ ih =>
      have hevv := hg _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,tt,gc,gb,gv] at hevv ⊢
      exact hevv
    | cons _ _ ia ib =>
      have hevv := hc _ _ _ _ _ ia ib
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,go,gc,gb,gv,
        show ∀ n a l x, c (mk n a l x) = n from fun _ _ _ _ => (hm _ _ _ _).1,
        show ∀ n a l x, v (mk n a l x) = a from fun _ _ _ _ => (hm _ _ _ _).2.1,
        show ∀ n a l x, b (mk n a l x) = l from fun _ _ _ _ => (hm _ _ _ _).2.2.1] at hevv ⊢
      exact hevv
    | @ite a a' a'' x la L ha' _ _ ia ib ic =>
      have hh := hi (d a) (d a') (d a'') _ _ (fun r => (L (Function.invFun g r)).map g) ia
      have hh' := hh (by
        simp only [List.forall_mem_map,go,hn,ne_eq,inv _]; exact ib) (by
        simp only [List.forall_mem_map,go,hn,inv _]; exact ic)
      have hevv := hh'
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,go,gc,gb,gv,inv _,
        show ∀ n a l x, c (mk n a l x) = n from fun _ _ _ _ => (hm _ _ _ _).1,
        show ∀ n a l x, v (mk n a l x) = a from fun _ _ _ _ => (hm _ _ _ _).2.1,
        show ∀ n a l x, b (mk n a l x) = l from fun _ _ _ _ => (hm _ _ _ _).2.2.1] at hevv ⊢
      exact hevv
    | @run a a' x la lb L _ _ _ ia ib ic =>
      have hh := ha _ _ _ _ _ (fun r s => (L (Function.invFun g r) (Function.invFun g s)).map g) ia ib (by
        simp only [List.forall_mem_map,go,tr,inv _]; exact ic)
      have hevv := hh
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,go,gc,gb,gv,inv _,
        show ∀ n a l x, c (mk n a l x) = n from fun _ _ _ _ => (hm _ _ _ _).1,
        show ∀ n a l x, v (mk n a l x) = a from fun _ _ _ _ => (hm _ _ _ _).2.1,
        show ∀ n a l x, b (mk n a l x) = l from fun _ _ _ _ => (hm _ _ _ _).2.2.1] at hevv ⊢
      exact hevv
    | guess x => exact hcoin _
    | fail x => exact hfail _
    | theta _ ih =>
      have hevv := hw _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,tpath,gc,gv,gb] at hevv ⊢
      exact hevv
    | mul _ ih =>
      have hevv := hb _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,tpath,gc,gv,gb] at hevv ⊢
      exact hevv
  refine ⟨t, g, t0, tp, gc, gv, gb, go, fun a x l hl => ?_⟩
  rw [tr]
  exact ge hl

end Paper
namespace Paper
open NS1 Nc Nc.Grp Finset OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 65536 in
lemma makeEvaluator : evaluator.choose := by
  classical
  apply evaluator.choose_spec.mpr
  intro A _ θ gen L ro sl cn ix fR dR fS dS fC dC fI dI a z d₀ d₁ lam lab len tab haz hcd hlab law conn
    kinds Γ S Q _ _ _ _ _ _ mu c cb
    Xx Yy Rr nilT push hd tl sz lenT path quoteT ident fst snd pair cond app coin fail wt bill read mk costR valR billR out ev cl
    numT bitsT list B I body block input both one place encode time keys bodyT bc wc
    n0 npush b0 bpush l0 lpush eb ei et eo ep tb ti tt to' tp
  let liftL : L → Nc.G.Law A := fun j => @Nc.G.Law.mk A _ (ro j) (sl j) (cn j) (ix j)
    (fR j) (dR j) (fS j) (dS j) (fC j) (dC j) (fI j) (dI j)
    (a j) (z j) (haz j) (d₀ j) (d₁ j) (hcd j) (lam j) (lab j) (hlab j) (len j) (tab j) (law j) (conn j)
  let liftR : (Σ j, ro j) → (Σ L : Nc.G.Law A, L.Ro) := fun r => ⟨liftL r.1, r.2⟩
  have hgen : ∀ x, ∃ w : WE, w.val θ = x := gen (fun x => ∃ w : WE, w.val θ = x)
    ⟨.zero,rfl⟩ ⟨.one,rfl⟩ (fun w => ⟨.nm w,rfl⟩)
    (by rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩; exact ⟨.add u v,rfl⟩)
    (by rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩; exact ⟨.mul u v,rfl⟩)
  obtain ⟨F, κ, hG⟩ := Nc.Grp.exists_group (θ := θ) (S := S) mu cb (kinds.map liftR)
    (fun _ _ _ => hgen _) (fun _ _ _ _ _ => hgen _)
  obtain ⟨f, g, f0, fp, gc, gv, gb, go, ge⟩ :=
    (portable θ Tree (Run A) NS1.Tree.nil NS1.Tree.cons (fun p => Ev θ (Fm.ofTree p))
      Run.cost Run.th Run.bill Run.out).choose_spec.mp (portableSelf θ)
        Xx Yy Rr nilT push hd tl sz lenT path quoteT ident fst snd pair cond app coin fail wt bill read mk costR valR billR out ev cl
  have fn : ∀ n, f (Tree.num n) = numT n := by
    intro n
    induction n with
    | zero => exact f0.trans n0.symm
    | succ n ih => rw [Tree.num, fp, f0, ih, npush]
  have fb : ∀ w, f (Tree.ofBits w) = bitsT w := by
    intro w
    induction w with
    | nil => exact f0.trans b0.symm
    | cons b w ih =>
      rw [Tree.ofBits, fp, ih, bpush]
      cases b <;> simp [Tree.bit, Tree.one, fp, f0]
  have fl : ∀ l, f (listT l) = list (l.map f) := by
    intro l
    induction l with
    | nil => exact f0.trans l0.symm
    | cons x l ih => rw [listT, fp, ih, List.map_cons, lpush]
  have fk : ∀ u, f (keysT u) = keys u := by
    intro u
    simp only [keysT, fl, List.map_map, Function.comp_def, fb]
    rfl
  have fbody : ∀ d : Body, f d.tree = bodyT d.flags d.kR d.kC := by
    intro d
    simp only [Body.tree, fp, fk, fl, List.map_map, Function.comp_def, fn]
    rfl
  let liftB := fun d : Body => body d.flags d.kR d.kC
  let liftI : Ins → I := fun i => match i with
    | .block j k d => block j k (liftB d)
    | .input l d => input l (liftB d)
    | .both a b => both a b
    | .one a b => one a b
    | .role j k r s => place j k r s
  have fI' : ∀ i, f (Ins.tree i) = encode (liftI i) := by
    intro i
    cases i <;> simp only [Ins.tree, fp, fn, fk, fbody, fb, fl, List.map_map,
      Function.comp_def, liftI, liftB, eb, ei, et, eo, ep]
  have ftime : ∀ T ub i, insCost T ub i = time T ub (liftI i) := by
    intro T ub i
    cases i <;> simp only [insCost, liftI, liftB, tb, ti, tt, to', tp] <;> rfl
  refine ⟨read (f F.code), κ, ?_⟩
  intro A' K ne U0 U1 Gr _ _ k AA Rows Z W Id In Out Site Row lg
    part cons num good cap rp zp np party atJ cur h0 h1 holds hpos hp
    q x ρ n o grp gg key dkey tg bT bub T ub Channel Letter emit cat str rowOk UW bits count units ids slotBits role grd
    b hinj hub hx hρ ht rowFlag bodyOf' qn' base step close' allRows script' payload budget
  obtain ⟨hj, hcausal, hcausal', hcausal'', hsub, hhold, hdisj, hcard, hcap⟩ := hp
  let M : Nc.G.Sys A (K+K+A') ne := ⟨fun x => liftL (k x), part, hj⟩
  let P : Nc.G.Plan M U0 U1 := ⟨cons, num, good⟩
  obtain ⟨po₁, po₂, po₃, po₄, po₅⟩ := hpos
  have ep : @Nc.G.cparty _ _ _ _ _ M.np = party := by
    funext u i
    rcases u with ⟨a,b,j⟩ | ⟨ν,j⟩
    · exact (po₁ a b j i).symm
    · exact (po₂ ν j i).symm
  subst party
  have es : (fun n o x => Nc.G.Plan.seenAt (M := M) n o x) = atJ := by
    funext n o x
    ext u
    rcases u with ⟨a,b,j⟩ | ⟨ν,j⟩
    · exact Nc.G.Plan.init_mem_seenAt.trans (po₃ n o x a b j).symm
    · exact Nc.G.Plan.new_mem_seenAt.trans (po₄ n o x ν j).symm
  subst atJ
  have ec : P.cur = cur := by
    funext n o x
    ext u
    exact Nc.G.Plan.mem_cur.trans (po₅ n o x u).symm
  subst cur
  have hok : P.Ok cap := ⟨hcausal, hcausal', hcausal'', hsub, hhold, hdisj, hcard, hcap⟩
  have hk : ∀ r : M.R, (kinds.map liftR)[tg r]? = some ⟨M.kind r.1,r.2⟩ := by
    intro r
    rw [List.getElem?_map, ht]
    rfl
  let sc := script qn' cb P q x ρ n o grp gg key dkey tg b
  have mapBase : ∀ p, (baseIns (M := M) (U1 := U1) qn' cb q x ρ n key dkey p).map liftI = base p := by
    intro p
    unfold baseIns base
    rw [List.map_cons, List.map_map]
    congr 1
    refine Fin.addCases (fun i => ?_) (fun i => ?_) p <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;> rfl
  have mapEnd : (endIns P n o grp gg key b).map liftI = close' := by
    unfold endIns close'
    rw [List.map_filterMap]
    refine congrArg₂ List.filterMap ?_ rfl
    funext u
    erw [apply_ite (Option.map liftI), apply_ite (Option.map liftI), apply_ite (Option.map liftI)]
    rfl
  have mapScript : sc.map liftI = script' := by
    unfold sc script script'
    rw [List.map_append, List.map_append, mapEnd, List.map_flatMap, List.map_map]
    simp only [Function.comp_def, mapBase]
    rfl
  have fpay : f (scriptT bT bub sc) = payload := by
    unfold payload scriptT
    rw [fp, fp, fb, fb, fl, ← mapScript]
    simp only [List.map_map, Function.comp_def, fI']
  have ftm : grpTime bT bub sc = budget := by
    unfold budget grpTime
    rw [← mapScript, List.length_map, List.map_map]
    simp only [Function.comp_def, ← ftime]
    rfl
  obtain ⟨hp, hv, hn⟩ := hG P q x ρ n o grp gg key dkey tg bT bub b hinj hub hok hx hρ hk
  simp only [Plain, pv, pval, Tree.hd_cons, Tree.tl_cons, Fm.ofTree_code] at hp hv
  have hr := ge F.code (scriptT bT bub sc) (evl θ F (scriptT bT bub sc)) (by rw [Fm.ofTree_code]; exact hp.1.ev)
  rw [fpay] at hr
  refine ⟨_, hr, ?_, ?_, ?_⟩
  · rw [← ftm]
    simp only [List.forall_mem_map, gb, gc]
    exact hp.2
  · simp only [List.map_map, Function.comp_def, gv]
    exact hv
  · intro hd
    exact hn (fun hz => hd (by change evl θ F (scriptT bT bub sc) = [] at hz; rw [hz]; rfl))
end Paper

theorem OMA.solution : OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := Paper.makeEvaluator
