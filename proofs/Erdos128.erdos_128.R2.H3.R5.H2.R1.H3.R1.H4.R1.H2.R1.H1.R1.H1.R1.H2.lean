import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.R1
-- Credit: @huurou

/-
Exact certificate for hypothesis H2 of the Ramsey13 three-region split.
Analytic elimination of the 2-edge 6-vertex mask 1241 reduces H2 to eight
narrow ordered chambers, each closed by a compact binary case tree with
exact integer RLT+SOS quadratic certificates and Farkas feasibility proofs.
-/

namespace W60H2
open Finset

def adjMaskNat : ℕ → ℕ
  | 0 => 4386 | 1 => 581 | 2 => 1162 | 3 => 2324 | 4 => 4648
  | 5 => 1105 | 6 => 2210 | 7 => 4420 | 8 => 649 | 9 => 1298
  | 10 => 2596 | 11 => 5192 | 12 => 2193 | _ => 0

def adjArr : Array ℕ := #[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]

theorem adjArr_eq (i : Fin 13) : adjArr[i.val]?.getD 0 = adjMaskNat i.val := by
  fin_cases i <;> rfl

def adj (i j : Fin 13) : Bool := (adjMaskNat i.val).testBit j.val

theorem adj_eq_orig (i j : Fin 13) :
    ((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193] : Array ℕ)[i.val]?.getD 0).testBit j.val = adj i j := by
  unfold adj; rw [← adjArr_eq i]; rfl

def mass (m : ℕ) (w : Fin 13 → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin 13 => m.testBit i.val = true), w i

def energy (x : Fin 13 → ℝ) : ℝ :=
  ∑ i : Fin 13, ∑ j : Fin 13, if adj i j then x i * x j else 0

def Sol (w : Fin 13 → ℝ) : Prop :=
  ∃ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ (∑ i, x i) = 1 / 2 ∧ 25 * energy x ≤ 1

theorem adj_symm : ∀ i j : Fin 13, adj i j = adj j i := by decide +kernel
theorem adj_irrefl : ∀ i : Fin 13, adj i i = false := by decide +kernel

-- Strict-evaluation helpers for zero-duplication Lean kernel reduction
def forceInt {α : Type*} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

theorem forceInt_eq {α : Type*} (z : ℤ) (k : ℤ → α) : forceInt z k = k z := by
  cases z <;> rfl

-- Fast O(1)-projection 13-vector over ℤ
structure Vec13 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ
  c9 : ℤ
  c10 : ℤ
  c11 : ℤ
  c12 : ℤ

def Vec13.zero : Vec13 := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def Vec13.const (c : ℤ) : Vec13 := ⟨c,c,c,c,c,c,c,c,c,c,c,c,c⟩

def forceVec13 {α : Type*} (v : Vec13) (k : Vec13 → α) : α :=
  match v with
  | ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12⟩ =>
    forceInt c0 fun c0 => forceInt c1 fun c1 => forceInt c2 fun c2 =>
    forceInt c3 fun c3 => forceInt c4 fun c4 => forceInt c5 fun c5 =>
    forceInt c6 fun c6 => forceInt c7 fun c7 => forceInt c8 fun c8 =>
    forceInt c9 fun c9 => forceInt c10 fun c10 => forceInt c11 fun c11 =>
    forceInt c12 fun c12 => k ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12⟩

theorem forceVec13_eq {α : Type*} (v : Vec13) (k : Vec13 → α) : forceVec13 v k = k v := by
  cases v; simp only [forceVec13, forceInt_eq]

def peelVec13 {α : Type*} (v : Vec13) (k : Vec13 → α) : α :=
  match v with
  | ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12⟩ => k ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12⟩

theorem peelVec13_eq {α : Type*} (v : Vec13) (k : Vec13 → α) : peelVec13 v k = k v := by
  cases v; rfl

def getV (v : Vec13) : ℕ → ℤ
  | 0 => v.c0 | 1 => v.c1 | 2 => v.c2 | 3 => v.c3 | 4 => v.c4
  | 5 => v.c5 | 6 => v.c6 | 7 => v.c7 | 8 => v.c8 | 9 => v.c9
  | 10 => v.c10 | 11 => v.c11 | 12 => v.c12 | _ => 0

def negV (v : Vec13) : Vec13 :=
  ⟨-v.c0,-v.c1,-v.c2,-v.c3,-v.c4,-v.c5,-v.c6,-v.c7,-v.c8,-v.c9,-v.c10,-v.c11,-v.c12⟩

def addScaleNat (acc : Vec13) (s : ℕ) (v : Vec13) : Vec13 :=
  match acc, v with
  | ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩, ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ =>
    let k : ℤ := (s : ℤ)
    ⟨a0 + k * b0, a1 + k * b1, a2 + k * b2, a3 + k * b3, a4 + k * b4, a5 + k * b5,
     a6 + k * b6, a7 + k * b7, a8 + k * b8, a9 + k * b9, a10 + k * b10, a11 + k * b11,
     a12 + k * b12⟩

def addScaleZAux (acc : Vec13) (k : ℤ) (v : Vec13) : Vec13 :=
  match acc, v with
  | ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩, ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ =>
    ⟨a0 + k * b0, a1 + k * b1, a2 + k * b2, a3 + k * b3, a4 + k * b4, a5 + k * b5,
     a6 + k * b6, a7 + k * b7, a8 + k * b8, a9 + k * b9, a10 + k * b10, a11 + k * b11,
     a12 + k * b12⟩

def addScaleZ (acc : Vec13) (k : ℤ) (v : Vec13) : Vec13 :=
  match k with
  | Int.ofNat 0 => acc
  | Int.ofNat (n + 1) => addScaleZAux acc (Int.ofNat (n + 1)) v
  | Int.negSucc n => addScaleZAux acc (Int.negSucc n) v

def addMaskScaleV (v : Vec13) (m : ℕ) (c : ℤ) : Vec13 :=
  match m with
  | 0 => v
  | m =>
    match v with
    | ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12⟩ =>
      ⟨if m.testBit 0 then v0 + c else v0,
       if m.testBit 1 then v1 + c else v1,
       if m.testBit 2 then v2 + c else v2,
       if m.testBit 3 then v3 + c else v3,
       if m.testBit 4 then v4 + c else v4,
       if m.testBit 5 then v5 + c else v5,
       if m.testBit 6 then v6 + c else v6,
       if m.testBit 7 then v7 + c else v7,
       if m.testBit 8 then v8 + c else v8,
       if m.testBit 9 then v9 + c else v9,
       if m.testBit 10 then v10 + c else v10,
       if m.testBit 11 then v11 + c else v11,
       if m.testBit 12 then v12 + c else v12⟩

def mkV (f : ℕ → ℤ) : Vec13 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12⟩

theorem getV_mkV (f : ℕ → ℤ) (i : Fin 13) : getV (mkV f) i.val = f i.val := by
  fin_cases i <;> rfl

theorem getV_zero (i : ℕ) : getV Vec13.zero i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem getV_const (c : ℤ) (i : Fin 13) : getV (Vec13.const c) i.val = c := by
  fin_cases i <;> rfl

theorem getV_negV (v : Vec13) (i : Fin 13) : getV (negV v) i.val = -getV v i.val := by
  fin_cases i <;> rfl

theorem getV_addScaleNat (acc : Vec13) (s : ℕ) (v : Vec13) (i : Fin 13) :
    getV (addScaleNat acc s v) i.val = getV acc i.val + (s : ℤ) * getV v i.val := by
  cases acc; cases v; fin_cases i <;> rfl

theorem getV_addScaleZAux (acc : Vec13) (k : ℤ) (v : Vec13) (i : Fin 13) :
    getV (addScaleZAux acc k v) i.val = getV acc i.val + k * getV v i.val := by
  cases acc; cases v; fin_cases i <;> rfl

theorem getV_addScaleZ (acc : Vec13) (k : ℤ) (v : Vec13) (i : Fin 13) :
    getV (addScaleZ acc k v) i.val = getV acc i.val + k * getV v i.val := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp [addScaleZ]
    | succ n => exact getV_addScaleZAux acc (Int.ofNat (n + 1)) v i
  | negSucc n => exact getV_addScaleZAux acc (Int.negSucc n) v i

theorem getV_addMaskScaleV (v : Vec13) (m : ℕ) (c : ℤ) (i : Fin 13) :
    getV (addMaskScaleV v m c) i.val = if m.testBit i.val then getV v i.val + c else getV v i.val := by
  cases m with
  | zero => simp [addMaskScaleV]
  | succ m => cases v; fin_cases i <;> rfl

def evalV (v : Vec13) (w : Fin 13 → ℝ) : ℝ :=
  ∑ i : Fin 13, (getV v i.val : ℝ) * w i

theorem evalV_zero (w : Fin 13 → ℝ) : evalV Vec13.zero w = 0 := by
  simp [evalV, getV_zero]

theorem evalV_const (c : ℤ) (w : Fin 13 → ℝ) (hsum : (∑ i, w i) = 1) :
    evalV (Vec13.const c) w = (c : ℝ) := by
  unfold evalV
  simp_rw [getV_const, ← Finset.mul_sum, hsum, mul_one]

theorem evalV_negV (v : Vec13) (w : Fin 13 → ℝ) : evalV (negV v) w = -evalV v w := by
  unfold evalV
  simp_rw [getV_negV, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem evalV_addScaleNat (acc : Vec13) (s : ℕ) (v : Vec13) (w : Fin 13 → ℝ) :
    evalV (addScaleNat acc s v) w = evalV acc w + (s : ℝ) * evalV v w := by
  unfold evalV
  simp_rw [getV_addScaleNat, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, Finset.sum_add_distrib]
  congr 1; rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => by ring

theorem evalV_addScaleZ (acc : Vec13) (k : ℤ) (v : Vec13) (w : Fin 13 → ℝ) :
    evalV (addScaleZ acc k v) w = evalV acc w + (k : ℝ) * evalV v w := by
  unfold evalV
  simp_rw [getV_addScaleZ, Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib]
  congr 1; rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => by ring

theorem evalV_addMaskScaleV (v : Vec13) (m : ℕ) (c : ℤ) (w : Fin 13 → ℝ) :
    evalV (addMaskScaleV v m c) w = evalV v w + (c : ℝ) * ∑ j : Fin 13, if m.testBit j.val then w j else 0 := by
  unfold evalV
  have h1 : ∀ j : Fin 13, (getV (addMaskScaleV v m c) j.val : ℝ) * w j =
      (getV v j.val : ℝ) * w j + (c : ℝ) * (if m.testBit j.val = true then w j else 0) := by
    intro j; rw [getV_addMaskScaleV]
    cases m.testBit j.val
    · simp
    · simp; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]

-- 13x13 Matrix over ℤ for 1-pass O(nnz) quadratic certificate accumulation
structure Mat13 where
  r0 : Vec13
  r1 : Vec13
  r2 : Vec13
  r3 : Vec13
  r4 : Vec13
  r5 : Vec13
  r6 : Vec13
  r7 : Vec13
  r8 : Vec13
  r9 : Vec13
  r10 : Vec13
  r11 : Vec13
  r12 : Vec13

def Mat13.const (c : ℤ) : Mat13 :=
  let v := Vec13.const c
  ⟨v,v,v,v,v,v,v,v,v,v,v,v,v⟩

def peelMat13 {α : Type*} (m : Mat13) (k : Mat13 → α) : α :=
  match m with
  | ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ =>
    peelVec13 r0 fun r0 => peelVec13 r1 fun r1 => peelVec13 r2 fun r2 =>
    peelVec13 r3 fun r3 => peelVec13 r4 fun r4 => peelVec13 r5 fun r5 =>
    peelVec13 r6 fun r6 => peelVec13 r7 fun r7 => peelVec13 r8 fun r8 =>
    peelVec13 r9 fun r9 => peelVec13 r10 fun r10 => peelVec13 r11 fun r11 =>
    peelVec13 r12 fun r12 => k ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩

theorem peelMat13_eq {α : Type*} (m : Mat13) (k : Mat13 → α) : peelMat13 m k = k m := by
  cases m; simp only [peelMat13, peelVec13_eq]

def getRow (m : Mat13) : ℕ → Vec13
  | 0 => m.r0 | 1 => m.r1 | 2 => m.r2 | 3 => m.r3 | 4 => m.r4
  | 5 => m.r5 | 6 => m.r6 | 7 => m.r7 | 8 => m.r8 | 9 => m.r9
  | 10 => m.r10 | 11 => m.r11 | 12 => m.r12 | _ => Vec13.zero

theorem getRow_const (c : ℤ) (i : Fin 13) : getRow (Mat13.const c) i.val = Vec13.const c := by
  fin_cases i <;> rfl

def evalM (m : Mat13) (w : Fin 13 → ℝ) : ℝ :=
  ∑ i : Fin 13, w i * evalV (getRow m i.val) w

theorem evalM_const (c : ℤ) (w : Fin 13 → ℝ) (hsum : (∑ i, w i) = 1) :
    evalM (Mat13.const c) w = (c : ℝ) := by
  unfold evalM
  simp_rw [getRow_const, evalV_const c w hsum, ← Finset.sum_mul, hsum, one_mul]

def addOuterM (m : Mat13) (c : ℤ) (p q : Vec13) : Mat13 :=
  match m, p with
  | ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩, ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩ =>
    forceVec13 q fun q =>
      ⟨addScaleZ r0 (c * p0) q, addScaleZ r1 (c * p1) q, addScaleZ r2 (c * p2) q,
       addScaleZ r3 (c * p3) q, addScaleZ r4 (c * p4) q, addScaleZ r5 (c * p5) q,
       addScaleZ r6 (c * p6) q, addScaleZ r7 (c * p7) q, addScaleZ r8 (c * p8) q,
       addScaleZ r9 (c * p9) q, addScaleZ r10 (c * p10) q, addScaleZ r11 (c * p11) q,
       addScaleZ r12 (c * p12) q⟩

theorem getRow_addOuterM (m : Mat13) (c : ℤ) (p q : Vec13) (i : Fin 13) :
    getRow (addOuterM m c p q) i.val = addScaleZ (getRow m i.val) (c * getV p i.val) q := by
  cases m; cases p; unfold addOuterM; dsimp only; rw [forceVec13_eq]; fin_cases i <;> rfl

theorem evalM_addOuterM (m : Mat13) (c : ℤ) (p q : Vec13) (w : Fin 13 → ℝ) :
    evalM (addOuterM m c p q) w = evalM m w + (c : ℝ) * (evalV p w * evalV q w) := by
  unfold evalM
  simp_rw [getRow_addOuterM, evalV_addScaleZ, Int.cast_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  unfold evalV
  rw [Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => by ring

def addSelEdgesM (m : Mat13) (sMask : ℕ) (c : ℤ) : Mat13 :=
  match m with
  | ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ =>
    ⟨if sMask.testBit 0 then addMaskScaleV r0 (sMask &&& 4386) c else r0,
     if sMask.testBit 1 then addMaskScaleV r1 (sMask &&& 581) c else r1,
     if sMask.testBit 2 then addMaskScaleV r2 (sMask &&& 1162) c else r2,
     if sMask.testBit 3 then addMaskScaleV r3 (sMask &&& 2324) c else r3,
     if sMask.testBit 4 then addMaskScaleV r4 (sMask &&& 4648) c else r4,
     if sMask.testBit 5 then addMaskScaleV r5 (sMask &&& 1105) c else r5,
     if sMask.testBit 6 then addMaskScaleV r6 (sMask &&& 2210) c else r6,
     if sMask.testBit 7 then addMaskScaleV r7 (sMask &&& 4420) c else r7,
     if sMask.testBit 8 then addMaskScaleV r8 (sMask &&& 649) c else r8,
     if sMask.testBit 9 then addMaskScaleV r9 (sMask &&& 1298) c else r9,
     if sMask.testBit 10 then addMaskScaleV r10 (sMask &&& 2596) c else r10,
     if sMask.testBit 11 then addMaskScaleV r11 (sMask &&& 5192) c else r11,
     if sMask.testBit 12 then addMaskScaleV r12 (sMask &&& 2193) c else r12⟩

theorem getRow_addSelEdgesM (m : Mat13) (sMask : ℕ) (c : ℤ) (i : Fin 13) :
    getRow (addSelEdgesM m sMask c) i.val =
      if sMask.testBit i.val then addMaskScaleV (getRow m i.val) (sMask &&& adjMaskNat i.val) c else getRow m i.val := by
  cases m; fin_cases i <;> rfl

theorem evalM_addSelEdgesM (m : Mat13) (sMask : ℕ) (c : ℤ) (w : Fin 13 → ℝ) :
    evalM (addSelEdgesM m sMask c) w = evalM m w +
      (c : ℝ) * ∑ i : Fin 13, ∑ j : Fin 13, if sMask.testBit i.val && sMask.testBit j.val && adj i j then w i * w j else 0 := by
  unfold evalM
  have hrow : ∀ i : Fin 13, w i * evalV (getRow (addSelEdgesM m sMask c) i.val) w =
      w i * evalV (getRow m i.val) w +
      (c : ℝ) * ∑ j : Fin 13, if sMask.testBit i.val && sMask.testBit j.val && adj i j then w i * w j else 0 := by
    intro i; rw [getRow_addSelEdgesM]
    cases hi : sMask.testBit i.val
    · simp
    · simp only [↓reduceIte, evalV_addMaskScaleV, mul_add, Bool.true_and]
      congr 1
      rw [← mul_assoc, mul_comm (w i) (c : ℝ), mul_assoc, Finset.mul_sum]
      congr 1; refine sum_congr rfl fun j _ => ?_
      have hnb : (sMask &&& adjMaskNat i.val).testBit j.val = (sMask.testBit j.val && adj i j) := by
        rw [Nat.testBit_and]; rfl
      rw [hnb]
      cases (sMask.testBit j.val && adj i j) <;> simp
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]

def checkMatRow (m : Mat13) (i : Fin 13) : Bool :=
  (List.finRange 13).all fun j =>
    if i.val < j.val then decide (0 ≤ getV (getRow m i.val) j.val + getV (getRow m j.val) i.val)
    else if i.val = j.val then decide (0 ≤ getV (getRow m i.val) i.val)
    else true

def checkMatSymNonneg (m : Mat13) : Bool :=
  peelMat13 m fun m => (List.finRange 13).all (checkMatRow m)

theorem checkMatSymNonneg_sound (m : Mat13) (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i)
    (hc : checkMatSymNonneg m = true) : 0 ≤ evalM m w := by
  unfold checkMatSymNonneg at hc
  rw [peelMat13_eq] at hc
  have hpair : ∀ i j : Fin 13, 0 ≤ getV (getRow m i.val) j.val + getV (getRow m j.val) i.val := by
    intro i j
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hi := List.all_eq_true.mp hc i (List.mem_finRange i)
      have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
      simp only [if_pos hlt, decide_eq_true_eq] at hj
      exact hj
    · have hij : i = j := Fin.ext heq
      subst hij
      have hi := List.all_eq_true.mp hc i (List.mem_finRange i)
      have hj := List.all_eq_true.mp hi i (List.mem_finRange i)
      simp only [Nat.lt_irrefl, ↓reduceIte, decide_eq_true_eq] at hj
      omega
    · have hj := List.all_eq_true.mp hc j (List.mem_finRange j)
      have hi := List.all_eq_true.mp hj i (List.mem_finRange i)
      simp only [if_pos hgt, decide_eq_true_eq] at hi
      omega
  have h1 : evalM m w = ∑ i : Fin 13, ∑ j : Fin 13, (getV (getRow m i.val) j.val : ℝ) * (w i * w j) := by
    unfold evalM evalV
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => by ring
  have h2 : evalM m w = ∑ i : Fin 13, ∑ j : Fin 13, (getV (getRow m j.val) i.val : ℝ) * (w i * w j) := by
    rw [h1, Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hsum2 : 2 * evalM m w =
      ∑ i : Fin 13, ∑ j : Fin 13, ((getV (getRow m i.val) j.val + getV (getRow m j.val) i.val : ℤ) : ℝ) * (w i * w j) := by
    have hadd : evalM m w + evalM m w =
        ∑ i : Fin 13, ∑ j : Fin 13,
          ((getV (getRow m i.val) j.val : ℝ) * (w i * w j) + (getV (getRow m j.val) i.val : ℝ) * (w i * w j)) := by
      rw [congrArg₂ (· + ·) h1 h2]
      simp_rw [← Finset.sum_add_distrib]
    rw [two_mul, hadd]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    push_cast; ring
  have hge0 : 0 ≤ 2 * evalM m w := by
    rw [hsum2]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (Int.cast_nonneg (hpair i j)) (mul_nonneg (hnn i) (hnn j))
  linarith only [hge0]

-- Selector definitions and soundness (direct matrix form)
def lowTarget (sMask : ℕ) : Vec13 := mkV fun i => if sMask.testBit i then -1 else 1
def hiTarget (sMask k : ℕ) : Vec13 := mkV fun i => if (sMask ||| (1 <<< k)).testBit i then 1 else -1
def nbrTarget (sMask k : ℕ) : Vec13 := mkV fun i => if (sMask &&& adjMaskNat k).testBit i then 1 else 0

theorem testBit_one_eq (n : ℕ) : (1 : ℕ).testBit n = decide (n = 0) := by
  cases n with
  | zero => rfl
  | succ m => rw [Nat.testBit_succ]; simp

theorem testBit_shiftLeft_one (u i : Fin 13) : (1 <<< u.val).testBit i.val = decide (i = u) := by
  rw [Nat.testBit_shiftLeft, testBit_one_eq]
  by_cases h : i = u
  · subst h; simp
  · have hne : i.val ≠ u.val := fun e => h (Fin.ext e)
    by_cases hge : u.val ≤ i.val
    · have hpos : i.val - u.val ≠ 0 := by omega
      simp [hge, hpos, h]
    · simp [hge, h]

theorem evalV_lowTarget (sMask : ℕ) (w : Fin 13 → ℝ) (hsum : (∑ i, w i) = 1) :
    evalV (lowTarget sMask) w = 1 - 2 * mass sMask w := by
  unfold evalV lowTarget mass
  have h1 : ∀ i : Fin 13, (getV (mkV fun j => if sMask.testBit j then (-1 : ℤ) else 1) i.val : ℝ) * w i =
      w i - 2 * (if sMask.testBit i.val = true then w i else 0) := by
    intro i; rw [getV_mkV]
    cases sMask.testBit i.val
    · simp
    · simp; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hsum]

theorem evalV_hiTarget (sMask : ℕ) (k : Fin 13) (hk : sMask.testBit k.val = false)
    (w : Fin 13 → ℝ) (hsum : (∑ i, w i) = 1) :
    evalV (hiTarget sMask k.val) w = 2 * (mass sMask w + w k) - 1 := by
  unfold evalV hiTarget mass
  have h1 : ∀ i : Fin 13, (getV (mkV fun j => if (sMask ||| (1 <<< k.val)).testBit j then (1 : ℤ) else -1) i.val : ℝ) * w i =
      2 * (if sMask.testBit i.val = true then w i else 0) + 2 * (if i = k then w i else 0) - w i := by
    intro i; rw [getV_mkV, Nat.testBit_or, testBit_shiftLeft_one]
    by_cases heq : i = k
    · subst heq; simp [hk]; ring
    · simp only [heq, decide_false, Bool.or_false, if_false, mul_zero, add_zero]
      cases sMask.testBit i.val
      · simp
      · simp; ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  rw [← Finset.sum_filter, Finset.sum_ite_eq' univ k w, if_pos (mem_univ k)]
  ring

theorem evalV_nbrTarget (sMask : ℕ) (k : Fin 13) (w : Fin 13 → ℝ) :
    evalV (nbrTarget sMask k.val) w = ∑ i : Fin 13, if sMask.testBit i.val && adj i k then w i else 0 := by
  unfold evalV nbrTarget
  refine sum_congr rfl fun i _ => ?_
  rw [getV_mkV]
  have hnb : (sMask &&& adjMaskNat k.val).testBit i.val = (sMask.testBit i.val && adj i k) := by
    rw [Nat.testBit_and, adj_symm i k]; rfl
  rw [hnb]
  cases (sMask.testBit i.val && adj i k) <;> simp

def selMarginReal (sMask k : ℕ) (w : Fin 13 → ℝ) : ℝ :=
  1 - 25 * (evalV (lowTarget sMask) w * evalV (nbrTarget sMask k) w) -
    25 * ∑ i : Fin 13, ∑ j : Fin 13, if sMask.testBit i.val && sMask.testBit j.val && adj i j then w i * w j else 0

theorem selector_sound (sMask : ℕ) (k : Fin 13) (hk : sMask.testBit k.val = false)
    (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hlow : 0 ≤ evalV (lowTarget sMask) w)
    (hhi : 0 ≤ evalV (hiTarget sMask k.val) w)
    (hmarg : 0 ≤ selMarginReal sMask k.val w) :
    Sol w := by
  rw [evalV_lowTarget sMask w hsum] at hlow
  rw [evalV_hiTarget sMask k hk w hsum] at hhi
  let x : Fin 13 → ℝ := fun i =>
    if i = k then 1 / 2 - mass sMask w
    else if sMask.testBit i.val then w i else 0
  have hxbd : ∀ i, 0 ≤ x i ∧ x i ≤ w i := by
    intro i; unfold x
    by_cases hik : i = k
    · subst hik; simp only [if_true]; constructor <;> linarith only [hlow, hhi]
    · simp only [if_neg hik]
      cases sMask.testBit i.val <;> simp [hnn i]
  have hxsum : (∑ i, x i) = 1 / 2 := by
    have hsep : ∀ i : Fin 13, x i =
        (if i = k then 1 / 2 - mass sMask w else 0) +
        (if sMask.testBit i.val = true then w i else 0) := by
      intro i; unfold x
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hik]
    simp_rw [hsep, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' univ k (fun _ => 1 / 2 - mass sMask w), if_pos (mem_univ k), ← Finset.sum_filter]
    change 1 / 2 - mass sMask w + mass sMask w = 1 / 2
    ring
  have henergy : energy x =
      (∑ i : Fin 13, ∑ j : Fin 13, if sMask.testBit i.val && sMask.testBit j.val && adj i j then w i * w j else 0) +
      2 * (1 / 2 - mass sMask w) * (∑ i : Fin 13, if sMask.testBit i.val && adj i k then w i else 0) := by
    unfold energy
    have hterm : ∀ i j : Fin 13, (if adj i j then x i * x j else 0) =
        (if sMask.testBit i.val && sMask.testBit j.val && adj i j then w i * w j else 0) +
        (if i = k then (1 / 2 - mass sMask w) * (if sMask.testBit j.val && adj j k then w j else 0) else 0) +
        (if j = k then (1 / 2 - mass sMask w) * (if sMask.testBit i.val && adj i k then w i else 0) else 0) := by
      intro i j
      by_cases hik : i = k <;> by_cases hjk : j = k
      · subst hik; subst hjk; simp [adj_irrefl, hk]
      · subst hik
        have hsym := adj_symm i j
        unfold x
        simp only [if_true, if_neg hjk, hk, Bool.false_and, Bool.false_eq_true, if_false, zero_add, add_zero]
        cases sMask.testBit j.val <;> cases hadj : adj i j <;> simp [← hsym, hadj]
      · subst hjk
        unfold x
        simp only [if_neg hik, if_true, hk, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, zero_add, add_zero]
        cases sMask.testBit i.val <;> cases adj i j <;> (try simp); ring
      · unfold x
        simp only [if_neg hik, if_neg hjk, add_zero]
        cases sMask.testBit i.val <;> cases sMask.testBit j.val <;> cases adj i j <;> simp
    simp_rw [hterm, Finset.sum_add_distrib]
    have hA : (∑ i : Fin 13, ∑ j : Fin 13,
        if i = k then (1 / 2 - mass sMask w) * (if sMask.testBit j.val && adj j k then w j else 0) else 0) =
        (1 / 2 - mass sMask w) * (∑ j : Fin 13, if sMask.testBit j.val && adj j k then w j else 0) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_ite_eq', mem_univ, if_true, ← Finset.mul_sum]
    have hB : (∑ i : Fin 13, ∑ j : Fin 13,
        if j = k then (1 / 2 - mass sMask w) * (if sMask.testBit i.val && adj i k then w i else 0) else 0) =
        (1 / 2 - mass sMask w) * (∑ i : Fin 13, if sMask.testBit i.val && adj i k then w i else 0) := by
      simp_rw [Finset.sum_ite_eq', mem_univ, if_true, ← Finset.mul_sum]
    rw [hA, hB]; ring
  have hpay : 25 * energy x ≤ 1 := by
    unfold selMarginReal at hmarg
    rw [evalV_lowTarget sMask w hsum, evalV_nbrTarget sMask k w] at hmarg
    rw [henergy]
    linarith only [hmarg]
  exact ⟨x, hxbd, hxsum, hpay⟩

-- O(1) static baseCtx lookup (indices 0..81) + short extra list (indices 82..)
def indepMasks : List ℕ := [85,170,340,581,585,649,680,1097,1105,1161,1162,1169,1170,1298,1360,2069,2193,2194,2210,2322,2324,2338,2340,2565,2596,2689,2720,4138,4386,4388,4420,4644,4648,4676,4680,5130,5192,5378,5440]

theorem indepMasks_ok : ∀ m ∈ indepMasks, ∀ i j : Fin 13,
    m.testBit i.val = true → m.testBit j.val = true → adj i j = false := by decide +kernel

def atomForm (i : Fin 13) : Vec13 := mkV fun j => if j = i.val then -4 else 1
def indepForm (m : ℕ) : Vec13 := mkV fun j => if m.testBit j then -3 else 2
def hallForm (i : Fin 13) : Vec13 := mkV fun j => if j = i.val then -1 else if (adjMaskNat i.val).testBit j then 1 else 0
def diffForm (a b : Fin 13) : Vec13 := mkV fun j => if j = a.val then 1 else if j = b.val then -1 else 0
def maskForm (m : ℕ) : Vec13 := lowTarget m

def baseCtxSpec : List Vec13 :=
  ((List.finRange 13).map atomForm) ++
  (indepMasks.map indepForm) ++
  ((List.finRange 13).map hallForm) ++
  (([1,2,3,4,5,6,7,8,9,10,11,12] : List (Fin 13)).map fun i => diffForm 0 i) ++
  (([5,8,12] : List (Fin 13)).map fun i => diffForm 1 i) ++
  ([2482, 6950].map maskForm)

def baseVec (idx : ℕ) : Vec13 :=
  if idx < 82 then
    if idx < 41 then
      if idx < 20 then
        if idx < 10 then
          if idx < 5 then
            if idx < 2 then
              if idx < 1 then
                ⟨-4,1,1,1,1,1,1,1,1,1,1,1,1⟩
              else
                ⟨1,-4,1,1,1,1,1,1,1,1,1,1,1⟩
            else
              if idx < 3 then
                ⟨1,1,-4,1,1,1,1,1,1,1,1,1,1⟩
              else
                if idx < 4 then
                  ⟨1,1,1,-4,1,1,1,1,1,1,1,1,1⟩
                else
                  ⟨1,1,1,1,-4,1,1,1,1,1,1,1,1⟩
          else
            if idx < 7 then
              if idx < 6 then
                ⟨1,1,1,1,1,-4,1,1,1,1,1,1,1⟩
              else
                ⟨1,1,1,1,1,1,-4,1,1,1,1,1,1⟩
            else
              if idx < 8 then
                ⟨1,1,1,1,1,1,1,-4,1,1,1,1,1⟩
              else
                if idx < 9 then
                  ⟨1,1,1,1,1,1,1,1,-4,1,1,1,1⟩
                else
                  ⟨1,1,1,1,1,1,1,1,1,-4,1,1,1⟩
        else
          if idx < 15 then
            if idx < 12 then
              if idx < 11 then
                ⟨1,1,1,1,1,1,1,1,1,1,-4,1,1⟩
              else
                ⟨1,1,1,1,1,1,1,1,1,1,1,-4,1⟩
            else
              if idx < 13 then
                ⟨1,1,1,1,1,1,1,1,1,1,1,1,-4⟩
              else
                if idx < 14 then
                  ⟨-3,2,-3,2,-3,2,-3,2,2,2,2,2,2⟩
                else
                  ⟨2,-3,2,-3,2,-3,2,-3,2,2,2,2,2⟩
          else
            if idx < 17 then
              if idx < 16 then
                ⟨2,2,-3,2,-3,2,-3,2,-3,2,2,2,2⟩
              else
                ⟨-3,2,-3,2,2,2,-3,2,2,-3,2,2,2⟩
            else
              if idx < 18 then
                ⟨-3,2,2,-3,2,2,-3,2,2,-3,2,2,2⟩
              else
                if idx < 19 then
                  ⟨-3,2,2,-3,2,2,2,-3,2,-3,2,2,2⟩
                else
                  ⟨2,2,2,-3,2,-3,2,-3,2,-3,2,2,2⟩
      else
        if idx < 30 then
          if idx < 25 then
            if idx < 22 then
              if idx < 21 then
                ⟨-3,2,2,-3,2,2,-3,2,2,2,-3,2,2⟩
              else
                ⟨-3,2,2,2,-3,2,-3,2,2,2,-3,2,2⟩
            else
              if idx < 23 then
                ⟨-3,2,2,-3,2,2,2,-3,2,2,-3,2,2⟩
              else
                if idx < 24 then
                  ⟨2,-3,2,-3,2,2,2,-3,2,2,-3,2,2⟩
                else
                  ⟨-3,2,2,2,-3,2,2,-3,2,2,-3,2,2⟩
          else
            if idx < 27 then
              if idx < 26 then
                ⟨2,-3,2,2,-3,2,2,-3,2,2,-3,2,2⟩
              else
                ⟨2,-3,2,2,-3,2,2,2,-3,2,-3,2,2⟩
            else
              if idx < 28 then
                ⟨2,2,2,2,-3,2,-3,2,-3,2,-3,2,2⟩
              else
                if idx < 29 then
                  ⟨-3,2,-3,2,-3,2,2,2,2,2,2,-3,2⟩
                else
                  ⟨-3,2,2,2,-3,2,2,-3,2,2,2,-3,2⟩
        else
          if idx < 35 then
            if idx < 32 then
              if idx < 31 then
                ⟨2,-3,2,2,-3,2,2,-3,2,2,2,-3,2⟩
              else
                ⟨2,-3,2,2,2,-3,2,-3,2,2,2,-3,2⟩
            else
              if idx < 33 then
                ⟨2,-3,2,2,-3,2,2,2,-3,2,2,-3,2⟩
              else
                if idx < 34 then
                  ⟨2,2,-3,2,-3,2,2,2,-3,2,2,-3,2⟩
                else
                  ⟨2,-3,2,2,2,-3,2,2,-3,2,2,-3,2⟩
          else
            if idx < 38 then
              if idx < 36 then
                ⟨2,2,-3,2,2,-3,2,2,-3,2,2,-3,2⟩
              else
                if idx < 37 then
                  ⟨-3,2,-3,2,2,2,2,2,2,-3,2,-3,2⟩
                else
                  ⟨2,2,-3,2,2,-3,2,2,2,-3,2,-3,2⟩
            else
              if idx < 39 then
                ⟨-3,2,2,2,2,2,2,-3,2,-3,2,-3,2⟩
              else
                if idx < 40 then
                  ⟨2,2,2,2,2,-3,2,-3,2,-3,2,-3,2⟩
                else
                  ⟨2,-3,2,-3,2,-3,2,2,2,2,2,2,-3⟩
    else
      if idx < 61 then
        if idx < 51 then
          if idx < 46 then
            if idx < 43 then
              if idx < 42 then
                ⟨2,-3,2,2,2,-3,2,2,-3,2,2,2,-3⟩
              else
                ⟨2,2,-3,2,2,-3,2,2,-3,2,2,2,-3⟩
            else
              if idx < 44 then
                ⟨2,2,-3,2,2,2,-3,2,-3,2,2,2,-3⟩
              else
                if idx < 45 then
                  ⟨2,2,-3,2,2,-3,2,2,2,-3,2,2,-3⟩
                else
                  ⟨2,2,2,-3,2,-3,2,2,2,-3,2,2,-3⟩
          else
            if idx < 48 then
              if idx < 47 then
                ⟨2,2,-3,2,2,2,-3,2,2,-3,2,2,-3⟩
              else
                ⟨2,2,2,-3,2,2,-3,2,2,-3,2,2,-3⟩
            else
              if idx < 49 then
                ⟨2,-3,2,-3,2,2,2,2,2,2,-3,2,-3⟩
              else
                if idx < 50 then
                  ⟨2,2,2,-3,2,2,-3,2,2,2,-3,2,-3⟩
                else
                  ⟨2,-3,2,2,2,2,2,2,-3,2,-3,2,-3⟩
        else
          if idx < 56 then
            if idx < 53 then
              if idx < 52 then
                ⟨2,2,2,2,2,2,-3,2,-3,2,-3,2,-3⟩
              else
                ⟨-1,1,0,0,0,1,0,0,1,0,0,0,1⟩
            else
              if idx < 54 then
                ⟨1,-1,1,0,0,0,1,0,0,1,0,0,0⟩
              else
                if idx < 55 then
                  ⟨0,1,-1,1,0,0,0,1,0,0,1,0,0⟩
                else
                  ⟨0,0,1,-1,1,0,0,0,1,0,0,1,0⟩
          else
            if idx < 58 then
              if idx < 57 then
                ⟨0,0,0,1,-1,1,0,0,0,1,0,0,1⟩
              else
                ⟨1,0,0,0,1,-1,1,0,0,0,1,0,0⟩
            else
              if idx < 59 then
                ⟨0,1,0,0,0,1,-1,1,0,0,0,1,0⟩
              else
                if idx < 60 then
                  ⟨0,0,1,0,0,0,1,-1,1,0,0,0,1⟩
                else
                  ⟨1,0,0,1,0,0,0,1,-1,1,0,0,0⟩
      else
        if idx < 71 then
          if idx < 66 then
            if idx < 63 then
              if idx < 62 then
                ⟨0,1,0,0,1,0,0,0,1,-1,1,0,0⟩
              else
                ⟨0,0,1,0,0,1,0,0,0,1,-1,1,0⟩
            else
              if idx < 64 then
                ⟨0,0,0,1,0,0,1,0,0,0,1,-1,1⟩
              else
                if idx < 65 then
                  ⟨1,0,0,0,1,0,0,1,0,0,0,1,-1⟩
                else
                  ⟨1,-1,0,0,0,0,0,0,0,0,0,0,0⟩
          else
            if idx < 68 then
              if idx < 67 then
                ⟨1,0,-1,0,0,0,0,0,0,0,0,0,0⟩
              else
                ⟨1,0,0,-1,0,0,0,0,0,0,0,0,0⟩
            else
              if idx < 69 then
                ⟨1,0,0,0,-1,0,0,0,0,0,0,0,0⟩
              else
                if idx < 70 then
                  ⟨1,0,0,0,0,-1,0,0,0,0,0,0,0⟩
                else
                  ⟨1,0,0,0,0,0,-1,0,0,0,0,0,0⟩
        else
          if idx < 76 then
            if idx < 73 then
              if idx < 72 then
                ⟨1,0,0,0,0,0,0,-1,0,0,0,0,0⟩
              else
                ⟨1,0,0,0,0,0,0,0,-1,0,0,0,0⟩
            else
              if idx < 74 then
                ⟨1,0,0,0,0,0,0,0,0,-1,0,0,0⟩
              else
                if idx < 75 then
                  ⟨1,0,0,0,0,0,0,0,0,0,-1,0,0⟩
                else
                  ⟨1,0,0,0,0,0,0,0,0,0,0,-1,0⟩
          else
            if idx < 79 then
              if idx < 77 then
                ⟨1,0,0,0,0,0,0,0,0,0,0,0,-1⟩
              else
                if idx < 78 then
                  ⟨0,1,0,0,0,-1,0,0,0,0,0,0,0⟩
                else
                  ⟨0,1,0,0,0,0,0,0,-1,0,0,0,0⟩
            else
              if idx < 80 then
                ⟨0,1,0,0,0,0,0,0,0,0,0,0,-1⟩
              else
                if idx < 81 then
                  ⟨1,-1,1,1,-1,-1,1,-1,-1,1,1,-1,1⟩
                else
                  ⟨1,-1,-1,1,1,-1,1,1,-1,-1,1,-1,-1⟩
  else Vec13.zero

theorem baseVec_eq_spec : (List.range 82).map baseVec = baseCtxSpec := by rfl

def getCtx (extra : List Vec13) (idx : ℕ) : Vec13 :=
  if idx < 82 then baseVec idx else extra.getD (idx - 82) Vec13.zero

theorem getD_mem_or_default {α : Type*} (l : List α) (n : ℕ) (d : α) :
    l.getD n d = d ∨ l.getD n d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[n]? with
  | none => left; rfl
  | some a => right; exact List.mem_of_getElem? h

theorem evalV_getCtx_nonneg (extra : List Vec13) (w : Fin 13 → ℝ)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hextra : ∀ v ∈ extra, 0 ≤ evalV v w) (idx : ℕ) :
    0 ≤ evalV (getCtx extra idx) w := by
  unfold getCtx
  split_ifs with h
  · exact hbase idx h
  · rcases getD_mem_or_default extra (idx - 82) Vec13.zero with h0 | hmem
    · rw [h0, evalV_zero]
    · exact hextra _ hmem

def combineV (extra : List Vec13) (ts : List (ℕ × ℕ)) : Vec13 :=
  ts.foldl (fun acc t => addScaleNat acc t.2 (getCtx extra t.1)) Vec13.zero

theorem evalV_combineV_nonneg (extra : List Vec13) (ts : List (ℕ × ℕ)) (w : Fin 13 → ℝ)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hextra : ∀ v ∈ extra, 0 ≤ evalV v w) :
    0 ≤ evalV (combineV extra ts) w := by
  unfold combineV
  have hgen : ∀ (init : Vec13) (l : List (ℕ × ℕ)), 0 ≤ evalV init w →
      0 ≤ evalV (l.foldl (fun acc t => addScaleNat acc t.2 (getCtx extra t.1)) init) w := by
    intro init l hinit
    induction l generalizing init with
    | nil => exact hinit
    | cons t l ih =>
      simp only [List.foldl_cons]
      apply ih
      rw [evalV_addScaleNat]
      exact add_nonneg hinit (mul_nonneg (Nat.cast_nonneg t.2) (evalV_getCtx_nonneg extra w hbase hextra t.1))
  exact hgen Vec13.zero ts (by rw [evalV_zero])

def leVec13 (a b : Vec13) (d : ℕ) : Bool :=
  match a, b with
  | ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩, ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ =>
    let dz : ℤ := (d : ℤ)
    decide (a0 ≤ dz * b0) && decide (a1 ≤ dz * b1) && decide (a2 ≤ dz * b2) &&
    decide (a3 ≤ dz * b3) && decide (a4 ≤ dz * b4) && decide (a5 ≤ dz * b5) &&
    decide (a6 ≤ dz * b6) && decide (a7 ≤ dz * b7) && decide (a8 ≤ dz * b8) &&
    decide (a9 ≤ dz * b9) && decide (a10 ≤ dz * b10) && decide (a11 ≤ dz * b11) &&
    decide (a12 ≤ dz * b12)

theorem leVec13_sound (a b : Vec13) (d : ℕ) (hc : leVec13 a b d = true) :
    ∀ i : Fin 13, getV a i.val ≤ (d : ℤ) * getV b i.val := by
  cases a; cases b
  unfold leVec13 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12

def checkImp (extra : List Vec13) (target : Vec13) (d : ℕ) (ts : List (ℕ × ℕ)) : Bool :=
  decide (0 < d) && leVec13 (combineV extra ts) target d

theorem checkImp_sound (extra : List Vec13) (target : Vec13) (d : ℕ) (ts : List (ℕ × ℕ))
    (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hextra : ∀ v ∈ extra, 0 ≤ evalV v w)
    (hc : checkImp extra target d ts = true) : 0 ≤ evalV target w := by
  unfold checkImp at hc
  obtain ⟨hd, hle⟩ := Bool.and_eq_true_iff.mp hc
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (of_decide_eq_true hd)
  have hcoord := leVec13_sound _ _ _ hle
  have h1 : evalV (combineV extra ts) w ≤ (d : ℝ) * evalV target w := by
    unfold evalV; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (getV (combineV extra ts) i.val : ℝ) ≤ (d : ℝ) * (getV target i.val : ℝ) := by
      exact_mod_cast hcoord i
    have hm := mul_le_mul_of_nonneg_right hi (hnn i)
    linarith only [hm]
  exact nonneg_of_mul_nonneg_right (le_trans (evalV_combineV_nonneg extra ts w hbase hextra) h1) hdpos

-- 1-pass Mat13 leaf certificate checker and soundness
structure SelSpec where
  sMask : ℕ
  k : ℕ
  wt : ℕ
  lowD : ℕ
  lowT : List (ℕ × ℕ)
  hiD : ℕ
  hiT : List (ℕ × ℕ)

structure LeafCert where
  sels : List SelSpec
  rltGroups : List (ℕ × List (ℕ × ℕ))
  soss : List (Vec13 × ℕ)

def buildLeafMat (extra : List Vec13) (cert : LeafCert) : Mat13 :=
  let totalWt : ℤ := ((cert.sels.foldl (fun acc s => acc + s.wt) 0 : ℕ) : ℤ)
  let m0 := Mat13.const totalWt
  let m1 := cert.sels.foldl (fun m s =>
    let cw : ℤ := -25 * (s.wt : ℤ)
    let m' := addOuterM m cw (lowTarget s.sMask) (nbrTarget s.sMask s.k)
    addSelEdgesM m' s.sMask cw) m0
  let m2 := cert.rltGroups.foldl (fun m g =>
    addOuterM m (-1) (getCtx extra g.1) (combineV extra g.2)) m1
  cert.soss.foldl (fun m s =>
    addOuterM m (-(s.2 : ℤ)) s.1 s.1) m2

def checkLeaf (extra : List Vec13) (cert : LeafCert) : Bool :=
  cert.sels.any (fun s => decide (0 < s.wt)) &&
  (cert.sels.all fun s =>
    decide (s.k < 13) && !s.sMask.testBit s.k &&
    checkImp extra (lowTarget s.sMask) s.lowD s.lowT &&
    checkImp extra (hiTarget s.sMask s.k) s.hiD s.hiT) &&
  checkMatSymNonneg (buildLeafMat extra cert)

theorem foldl_nat_add_eq {α : Type*} (f : α → ℕ) (l : List α) :
    l.foldl (fun acc x => acc + f x) 0 = (l.map f).sum := by
  have hgen : ∀ (init : ℕ) (xs : List α),
      xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons a xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; omega
  simpa using hgen 0 l

theorem evalM_foldl_sels (init : Mat13) (l : List SelSpec) (w : Fin 13 → ℝ) :
    evalM (l.foldl (fun m s =>
      let cw : ℤ := -25 * (s.wt : ℤ)
      addSelEdgesM (addOuterM m cw (lowTarget s.sMask) (nbrTarget s.sMask s.k)) s.sMask cw) init) w =
    evalM init w + (l.map fun s => (s.wt : ℝ) * (selMarginReal s.sMask s.k w - 1)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons s l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, evalM_addSelEdgesM, evalM_addOuterM]
    unfold selMarginReal
    push_cast; ring

theorem evalM_foldl_rlts_le (extra : List Vec13) (init : Mat13) (l : List (ℕ × List (ℕ × ℕ)))
    (w : Fin 13 → ℝ) (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w) (hextra : ∀ v ∈ extra, 0 ≤ evalV v w) :
    evalM (l.foldl (fun m g => addOuterM m (-1) (getCtx extra g.1) (combineV extra g.2)) init) w ≤ evalM init w := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons g l ih =>
    simp only [List.foldl_cons]
    refine le_trans (ih _) ?_
    rw [evalM_addOuterM]
    have hprod : 0 ≤ evalV (getCtx extra g.1) w * evalV (combineV extra g.2) w :=
      mul_nonneg (evalV_getCtx_nonneg extra w hbase hextra g.1) (evalV_combineV_nonneg extra g.2 w hbase hextra)
    push_cast; linarith only [hprod]

theorem evalM_foldl_soss_le (init : Mat13) (l : List (Vec13 × ℕ)) (w : Fin 13 → ℝ) :
    evalM (l.foldl (fun m s => addOuterM m (-(s.2 : ℤ)) s.1 s.1) init) w ≤ evalM init w := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons s l ih =>
    simp only [List.foldl_cons]
    refine le_trans (ih _) ?_
    rw [evalM_addOuterM]
    have hsq : 0 ≤ (s.2 : ℝ) * (evalV s.1 w * evalV s.1 w) :=
      mul_nonneg (Nat.cast_nonneg s.2) (mul_self_nonneg _)
    push_cast; linarith only [hsq]

theorem list_sum_sels_eq (l : List SelSpec) (w : Fin 13 → ℝ) :
    (((l.map fun s => s.wt).sum : ℕ) : ℝ) + (l.map fun s => (s.wt : ℝ) * (selMarginReal s.sMask s.k w - 1)).sum =
      (l.map fun s => (s.wt : ℝ) * selMarginReal s.sMask s.k w).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith only [ih]

theorem leaf_sound (extra : List Vec13) (cert : LeafCert) (w : Fin 13 → ℝ)
    (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hextra : ∀ v ∈ extra, 0 ≤ evalV v w)
    (hc : checkLeaf extra cert = true) : Sol w := by
  unfold checkLeaf at hc
  obtain ⟨h12, hmat⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hany, hsels⟩ := Bool.and_eq_true_iff.mp h12
  have hm_nonneg : 0 ≤ evalM (buildLeafMat extra cert) w := checkMatSymNonneg_sound _ w hnn hmat
  have hm_le : evalM (buildLeafMat extra cert) w ≤
      (cert.sels.map fun s => (s.wt : ℝ) * selMarginReal s.sMask s.k w).sum := by
    unfold buildLeafMat
    refine le_trans (evalM_foldl_soss_le _ cert.soss w) ?_
    refine le_trans (evalM_foldl_rlts_le extra _ cert.rltGroups w hbase hextra) ?_
    rw [evalM_foldl_sels, evalM_const _ w hsum, Int.cast_natCast, foldl_nat_add_eq (fun s : SelSpec => s.wt)]
    exact le_of_eq (list_sum_sels_eq cert.sels w)
  have hsum_sels : 0 ≤ (cert.sels.map fun s => (s.wt : ℝ) * selMarginReal s.sMask s.k w).sum :=
    le_trans hm_nonneg hm_le
  obtain ⟨s0, hs0, hwt0⟩ := List.any_eq_true.mp hany
  have hwt0' : 0 < s0.wt := of_decide_eq_true hwt0
  have hex : ∃ s ∈ cert.sels, 0 < s.wt ∧ 0 ≤ selMarginReal s.sMask s.k w := by
    by_contra hnone
    have hall_le : ∀ s ∈ cert.sels, (s.wt : ℝ) * selMarginReal s.sMask s.k w ≤ 0 := by
      intro s hs
      by_cases hz : s.wt = 0
      · simp [hz]
      · have hpos : 0 < s.wt := Nat.pos_of_ne_zero hz
        exact le_of_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hpos)
          (lt_of_not_ge fun hge => hnone ⟨s, hs, hpos, hge⟩))
    have hneg0 : (s0.wt : ℝ) * selMarginReal s0.sMask s0.k w < 0 :=
      mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hwt0') (lt_of_not_ge fun hge => hnone ⟨s0, hs0, hwt0', hge⟩)
    have hlt := List.sum_lt_sum (fun s : SelSpec => (s.wt : ℝ) * selMarginReal s.sMask s.k w)
      (fun _ : SelSpec => (0 : ℝ)) hall_le ⟨s0, hs0, hneg0⟩
    have hz : (cert.sels.map (fun _ : SelSpec => (0 : ℝ))).sum = 0 := by simp
    rw [hz] at hlt
    linarith only [hsum_sels, hlt]
  obtain ⟨s, hs, _, hmarg⟩ := hex
  have hchk := List.all_eq_true.mp hsels s hs
  obtain ⟨hchk1, hhi_c⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hchk2, hlow_c⟩ := Bool.and_eq_true_iff.mp hchk1
  obtain ⟨hklt, hbit⟩ := Bool.and_eq_true_iff.mp hchk2
  have hkfin : s.k < 13 := of_decide_eq_true hklt
  have hbitf : s.sMask.testBit s.k = false := by
    cases hb : s.sMask.testBit s.k
    · rfl
    · simp [hb] at hbit
  exact selector_sound s.sMask ⟨s.k, hkfin⟩ hbitf w hnn hsum
    (checkImp_sound extra _ _ _ w hnn hbase hextra hlow_c)
    (checkImp_sound extra _ _ _ w hnn hbase hextra hhi_c)
    hmarg

theorem eval_diffForm (a b : Fin 13) (hab : a ≠ b) (w : Fin 13 → ℝ) :
    evalV (diffForm a b) w = w a - w b := by
  unfold evalV diffForm
  have h1 : ∀ j : Fin 13, (getV (mkV fun u => if u = a.val then (1 : ℤ) else if u = b.val then -1 else 0) j.val : ℝ) * w j =
      (if j = a then w j else 0) - (if j = b then w j else 0) := by
    intro j; rw [getV_mkV]
    by_cases ha : j = a
    · subst ha; simp [hab]
    · have hav : j.val ≠ a.val := fun e => ha (Fin.ext e)
      by_cases hb : j = b
      · subst hb; simp [hav, ha]
      · have hbv : j.val ≠ b.val := fun e => hb (Fin.ext e)
        simp [hav, hbv, ha, hb]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true]

theorem baseVec_nonneg (w : Fin 13 → ℝ) (hsum : (∑ i, w i) = 1)
    (hatom : ∀ i, 5 * w i ≤ 1)
    (hind : ∀ I : Finset (Fin 13), (∀ i ∈ I, ∀ j ∈ I, adj i j = false) → 5 * (∑ i ∈ I, w i) ≤ 2)
    (hhall : ∀ i : Fin 13, w i ≤ ∑ j ∈ univ.filter (fun j => adj i j = true), w j)
    (hsym0 : ∀ i, w i ≤ w 0)
    (hsym1 : ∀ i : Fin 13, i = 1 ∨ i = 5 ∨ i = 8 ∨ i = 12 → w i ≤ w 1)
    (hmask : ∀ m ∈ ([2482, 6950] : List ℕ), 2 * mass m w ≤ 1) :
    ∀ i < 82, 0 ≤ evalV (baseVec i) w := by
  have hspec : ∀ v ∈ baseCtxSpec, 0 ≤ evalV v w := by
    intro v hv
    simp only [baseCtxSpec, List.mem_append, List.mem_map] at hv
    rcases hv with (((((⟨i, _, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨m, hm, rfl⟩)
    · have hev : evalV (atomForm i) w = 1 - 5 * w i := by
        unfold evalV atomForm
        have h1 : ∀ j : Fin 13, (getV (mkV fun u => if u = i.val then (-4 : ℤ) else 1) j.val : ℝ) * w j =
            w j - 5 * (if j = i then w j else 0) := by
          intro j; rw [getV_mkV]
          by_cases h : j = i
          · subst h; simp; ring
          · have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
            simp [h, hne]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ, if_true, hsum]
      rw [hev]; linarith only [hatom i]
    · have hev : evalV (indepForm m) w = 2 - 5 * mass m w := by
        unfold evalV indepForm mass
        have h1 : ∀ j : Fin 13, (getV (mkV fun u => if m.testBit u then (-3 : ℤ) else 2) j.val : ℝ) * w j =
            2 * w j - 5 * (if m.testBit j.val = true then w j else 0) := by
          intro j; rw [getV_mkV]
          cases m.testBit j.val
          · simp
          · simp; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hsum]; ring
      rw [hev]
      have hI := hind (univ.filter fun i : Fin 13 => m.testBit i.val = true) (by
        intro a ha b hb
        exact indepMasks_ok m hm a b (mem_filter.mp ha).2 (mem_filter.mp hb).2)
      unfold mass; linarith only [hI]
    · have hev : evalV (hallForm i) w = (∑ j ∈ univ.filter (fun j => adj i j = true), w j) - w i := by
        unfold evalV hallForm
        have h1 : ∀ j : Fin 13, (getV (mkV fun u => if u = i.val then (-1 : ℤ) else if (adjMaskNat i.val).testBit u then 1 else 0) j.val : ℝ) * w j =
            (if adj i j = true then w j else 0) - (if j = i then w j else 0) := by
          intro j; rw [getV_mkV]
          by_cases h : j = i
          · subst h; simp [adj_irrefl]
          · have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
            simp only [if_neg hne, if_neg h, sub_zero]
            cases hadj : adj i j
            · have hb : (adjMaskNat i.val).testBit j.val = false := hadj
              simp [hb]
            · have hb : (adjMaskNat i.val).testBit j.val = true := hadj
              simp [hb]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true, ← Finset.sum_filter]
      rw [hev]; linarith only [hhall i]
    · have hne : (0 : Fin 13) ≠ i := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [eval_diffForm 0 i hne]; linarith only [hsym0 i]
    · have hne : (1 : Fin 13) ≠ i := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> decide
      rw [eval_diffForm 1 i hne]
      have hle : w i ≤ w 1 := hsym1 i (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> simp)
      linarith only [hle]
    · rw [maskForm, evalV_lowTarget m w hsum]
      linarith only [hmask m hm]
  intro i hi
  apply hspec
  rw [← baseVec_eq_spec]
  exact List.mem_map_of_mem (List.mem_range.mpr hi)

-- Analytic 1241 reduction for each of the 8 ordered cases
def caseForms (ch cl ah al : Fin 13) : List Vec13 :=
  let f0 := diffForm ch cl
  let f1 := diffForm ah al
  let f2 := diffForm ch ah
  let m5 := (1 <<< 0) ||| (1 <<< 10) ||| (1 <<< ah.val) ||| (1 <<< al.val) ||| (1 <<< ch.val)
  let f3 := maskForm m5
  let f4 := mkV fun j =>
    1 + (if j = 0 then -10 else 0) + (if j = ch.val then 10 else 0) +
    (if j = ah.val then -10 else 0) + (if j = 10 then -10 else 0)
  let f5 := mkV fun j =>
    11 + (if j = 0 then -50 else 0) + (if j = 10 then -50 else 0)
  let f6 := mkV fun j =>
    -1 + (if j = cl.val then 10 else 0) + (if j = al.val then 5 else 0)
  let f7 := mkV fun j =>
    4 + (if j = 0 then -10 else 0) + (if j = 10 then -10 else 0) +
    (if j = ch.val then -10 else 0) + (if j = ah.val then -10 else 0) + (if j = al.val then -5 else 0)
  [f0, f1, f2, f3, f4, f5, f6, f7]

def ValidOrder1241 (ch cl ah al : Fin 13) : Prop :=
  ([0, 10, ch, cl, ah, al] : List (Fin 13)).Nodup ∧
  (∀ i : Fin 13, (1241 : ℕ).testBit i.val = true ↔ i = 0 ∨ i = 10 ∨ i = ch ∨ i = cl ∨ i = ah ∨ i = al) ∧
  (∀ i j : Fin 13, (i = 0 ∨ i = 10 ∨ i = ch ∨ i = cl ∨ i = ah ∨ i = al) →
    (j = 0 ∨ j = 10 ∨ j = ch ∨ j = cl ∨ j = ah ∨ j = al) →
    adj i j = true → (i = ch ∧ j = cl) ∨ (i = cl ∧ j = ch) ∨ (i = ah ∧ j = al) ∨ (i = al ∧ j = ah))

theorem valid_base : ValidOrder1241 3 4 6 7 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j hi hj hadj
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (first | exact absurd hadj (by decide) | simp)

theorem ValidOrder1241.swap_c {ch cl ah al : Fin 13} (h : ValidOrder1241 ch cl ah al) :
    ValidOrder1241 cl ch ah al := by
  obtain ⟨hn, hb, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hn ⊢
    rcases hn with ⟨⟨a1,a2,a3,a4,a5⟩,⟨b1,b2,b3,b4⟩,⟨c1,c2,c3⟩,⟨d1,d2⟩,e1⟩
    exact ⟨⟨a1,a3,a2,a4,a5⟩,⟨b2,b1,b3,b4⟩,⟨Ne.symm c1,d1,d2⟩,⟨c2,c3⟩,e1⟩
  · intro i; rw [hb i]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  · intro i j hi hj hadj
    have hi' : i = 0 ∨ i = 10 ∨ i = ch ∨ i = cl ∨ i = ah ∨ i = al := by
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hj' : j = 0 ∨ j = 10 ∨ j = ch ∨ j = cl ∨ j = ah ∨ j = al := by
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases he i j hi' hj' hadj with h | h | h | h <;> simp [h]

theorem ValidOrder1241.swap_a {ch cl ah al : Fin 13} (h : ValidOrder1241 ch cl ah al) :
    ValidOrder1241 ch cl al ah := by
  obtain ⟨hn, hb, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hn ⊢
    rcases hn with ⟨⟨a1,a2,a3,a4,a5⟩,⟨b1,b2,b3,b4⟩,⟨c1,c2,c3⟩,⟨d1,d2⟩,e1⟩
    exact ⟨⟨a1,a2,a3,a5,a4⟩,⟨b1,b2,b4,b3⟩,⟨c1,c3,c2⟩,⟨d2,d1⟩,Ne.symm e1⟩
  · intro i; rw [hb i]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  · intro i j hi hj hadj
    have hi' : i = 0 ∨ i = 10 ∨ i = ch ∨ i = cl ∨ i = ah ∨ i = al := by
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hj' : j = 0 ∨ j = 10 ∨ j = ch ∨ j = cl ∨ j = ah ∨ j = al := by
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases he i j hi' hj' hadj with h | h | h | h <;> simp [h]

theorem ValidOrder1241.swap_ca {ch cl ah al : Fin 13} (h : ValidOrder1241 ch cl ah al) :
    ValidOrder1241 ah al ch cl := by
  obtain ⟨hn, hb, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hn ⊢
    rcases hn with ⟨⟨a1,a2,a3,a4,a5⟩,⟨b1,b2,b3,b4⟩,⟨c1,c2,c3⟩,⟨d1,d2⟩,e1⟩
    exact ⟨⟨a1,a4,a5,a2,a3⟩,⟨b3,b4,b1,b2⟩,⟨e1,Ne.symm c2,Ne.symm d1⟩,⟨Ne.symm c3,Ne.symm d2⟩,c1⟩
  · intro i; rw [hb i]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  · intro i j hi hj hadj
    have hi' : i = 0 ∨ i = 10 ∨ i = ch ∨ i = cl ∨ i = ah ∨ i = al := by
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hj' : j = 0 ∨ j = 10 ∨ j = ch ∨ j = cl ∨ j = ah ∨ j = al := by
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases he i j hi' hj' hadj with h | h | h | h <;> simp [h]

theorem mass_1241_ge (w : Fin 13 → ℝ) (hsum : (∑ i, w i) = 1) (h6950 : 2 * mass 6950 w ≤ 1) :
    1 / 2 ≤ mass 1241 w := by
  have hcompl : univ.filter (fun i : Fin 13 => (1241 : ℕ).testBit i.val = true) =
      (univ.filter fun i : Fin 13 => (6950 : ℕ).testBit i.val = true)ᶜ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_compl]
    have hbit : ∀ j : Fin 13, ((1241 : ℕ).testBit j.val = true) ↔ ¬((6950 : ℕ).testBit j.val = true) := by decide +kernel
    exact hbit i
  unfold mass at h6950 ⊢
  rw [hcompl]
  have h := sum_add_sum_compl (univ.filter fun i : Fin 13 => (6950 : ℕ).testBit i.val = true) w
  rw [hsum] at h
  linarith only [h, h6950]

theorem eval_linear_sum (c0 : ℤ) (terms : List (Fin 13 × ℤ)) (w : Fin 13 → ℝ) (hsum : (∑ i, w i) = 1) :
    evalV (mkV fun j => c0 + (terms.map fun t => if j = t.1.val then t.2 else 0).sum) w =
      (c0 : ℝ) + (terms.map fun t => (t.2 : ℝ) * w t.1).sum := by
  unfold evalV
  have hstep : ∀ j : Fin 13,
      (getV (mkV fun u => c0 + (terms.map fun t => if u = t.1.val then t.2 else 0).sum) j.val : ℝ) * w j =
      (c0 : ℝ) * w j + (terms.map fun t => if j = t.1 then (t.2 : ℝ) * w j else 0).sum := by
    intro j; rw [getV_mkV]
    simp only [Int.cast_add, add_mul]; congr 1
    induction terms with
    | nil => simp
    | cons a ts ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
      rw [ih]; congr 1
      by_cases h : j = a.1
      · subst h; simp
      · have hv : j.val ≠ a.1.val := fun e => h (Fin.ext e)
        simp [h, hv]
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
  clear hstep
  congr 1
  induction terms with
  | nil => simp
  | cons a ts ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih]; congr 1
    rw [Finset.sum_ite_eq' univ a.1 (fun x => (a.2 : ℝ) * w x), if_pos (mem_univ a.1)]

theorem cut_1241_case (ch cl ah al : Fin 13) (hval : ValidOrder1241 ch cl ah al)
    (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hatom : ∀ i, 5 * w i ≤ 1)
    (hind : ∀ I : Finset (Fin 13), (∀ i ∈ I, ∀ j ∈ I, adj i j = false) → 5 * (∑ i ∈ I, w i) ≤ 2)
    (hsym0 : ∀ i, w i ≤ w 0) (h6950 : 2 * mass 6950 w ≤ 1)
    (hcl : w cl ≤ w ch) (hal : w al ≤ w ah) (hah : w ah ≤ w ch)
    (hbad : ¬ Sol w) :
    ∀ f ∈ caseForms ch cl ah al, 0 ≤ evalV f w := by
  obtain ⟨hnodup, hbits, hedges⟩ := hval
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnodup
  obtain ⟨⟨h0_10, h0_ch, h0_cl, h0_ah, h0_al⟩, ⟨h10_ch, h10_cl, h10_ah, h10_al⟩,
          ⟨hch_cl, hch_ah, hch_al⟩, ⟨hcl_ah, hcl_al⟩, hah_al⟩ := hnodup
  have hm1241 : 1 / 2 ≤ w 0 + w 10 + w ch + w cl + w ah + w al := by
    have hge := mass_1241_ge w hsum h6950
    have hset : univ.filter (fun i : Fin 13 => (1241 : ℕ).testBit i.val = true) =
        {0, 10, ch, cl, ah, al} := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact hbits i
    unfold mass at hge; rw [hset] at hge
    rw [sum_insert (by simp [h0_10, h0_ch, h0_cl, h0_ah, h0_al]),
        sum_insert (by simp [h10_ch, h10_cl, h10_ah, h10_al]),
        sum_insert (by simp [hch_cl, hch_ah, hch_al]),
        sum_insert (by simp [hcl_ah, hcl_al]),
        sum_insert (by simp [hah_al]), sum_singleton] at hge
    linarith only [hge]
  have hind4 : 5 * (w 0 + w 10 + w ch + w ah) ≤ 2 := by
    let I : Finset (Fin 13) := {0, 10, ch, ah}
    have hI := hind I (by
      intro i hi j hj
      by_contra htr
      have hadj : adj i j = true := by cases h : adj i j <;> simp_all
      simp only [I, mem_insert, mem_singleton] at hi hj
      have hi' : i = 0 ∨ i = 10 ∨ i = ch ∨ i = cl ∨ i = ah ∨ i = al := by
        rcases hi with rfl | rfl | rfl | rfl <;> simp
      have hj' : j = 0 ∨ j = 10 ∨ j = ch ∨ j = cl ∨ j = ah ∨ j = al := by
        rcases hj with rfl | rfl | rfl | rfl <;> simp
      have he := hedges i j hi' hj' hadj
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hj with h | h | h | h
        · exact h0_cl h.symm
        · exact h10_cl h.symm
        · exact hch_cl h.symm
        · exact hcl_ah h
      · rcases hi with h | h | h | h
        · exact h0_cl h.symm
        · exact h10_cl h.symm
        · exact hch_cl h.symm
        · exact hcl_ah h
      · rcases hj with h | h | h | h
        · exact h0_al h.symm
        · exact h10_al h.symm
        · exact hch_al h.symm
        · exact hah_al h.symm
      · rcases hi with h | h | h | h
        · exact h0_al h.symm
        · exact h10_al h.symm
        · exact hch_al h.symm
        · exact hah_al h.symm)
    dsimp only [I] at hI
    rw [sum_insert (by simp [h0_10, h0_ch, h0_ah]),
        sum_insert (by simp [h10_ch, h10_ah]),
        sum_insert (by simp [hch_ah]), sum_singleton] at hI
    linarith only [hI]
  let s : ℝ := 1 / 2 - (w 0 + w 10 + w ch + w ah)
  have hs_pos : 0 ≤ s := by dsimp only [s]; linarith only [hind4]
  have hsal : w al < s := by
    by_contra hle; push Not at hle
    let x : Fin 13 → ℝ := fun i =>
      if i = 0 ∨ i = 10 ∨ i = ch ∨ i = ah then w i
      else if i = al then s else 0
    have hxbd : ∀ i, 0 ≤ x i ∧ x i ≤ w i := by
      intro i; unfold x
      by_cases h1 : i = 0 ∨ i = 10 ∨ i = ch ∨ i = ah
      · simp [h1, hnn i]
      · by_cases h2 : i = al
        · subst h2; simp [h1, hs_pos, hle]
        · simp [h1, h2, hnn i]
    have hxsum : (∑ i, x i) = 1 / 2 := by
      have hsupp : (∑ i, x i) = ∑ i ∈ ({0, 10, ch, ah, al} : Finset (Fin 13)), x i := by
        symm; apply Finset.sum_subset (subset_univ _)
        intro i _ hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        simp [x, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]
      rw [hsupp,
          sum_insert (by simp [h0_10, h0_ch, h0_ah, h0_al]),
          sum_insert (by simp [h10_ch, h10_ah, h10_al]),
          sum_insert (by simp [hch_ah, hch_al]),
          sum_insert (by simp [hah_al]), sum_singleton]
      have x0 : x 0 = w 0 := by simp [x]
      have x10 : x 10 = w 10 := by simp [x]
      have xch : x ch = w ch := by simp [x]
      have xah : x ah = w ah := by simp [x]
      have xal : x al = s := by simp [x, Ne.symm h0_al, Ne.symm h10_al, Ne.symm hch_al, Ne.symm hah_al]
      rw [x0, x10, xch, xah, xal]; dsimp only [s]; ring
    have hxeng : energy x ≤ 2 * w ah * s := by
      unfold energy
      have hterm : ∀ i j : Fin 13, (if adj i j then x i * x j else 0) ≤
          (if i = ah ∧ j = al then w ah * s else 0) + (if i = al ∧ j = ah then s * w ah else 0) := by
        intro i j
        have h0 : 0 ≤ (if i = ah ∧ j = al then w ah * s else 0) + (if i = al ∧ j = ah then s * w ah else 0) :=
          add_nonneg (by split_ifs; exact mul_nonneg (hnn ah) hs_pos; exact le_rfl)
                     (by split_ifs; exact mul_nonneg hs_pos (hnn ah); exact le_rfl)
        by_cases hadj : adj i j = true
        · simp only [if_pos hadj]
          by_cases hi : i = 0 ∨ i = 10 ∨ i = ch ∨ i = ah ∨ i = al
          · by_cases hj : j = 0 ∨ j = 10 ∨ j = ch ∨ j = ah ∨ j = al
            · have hi6 : i = 0 ∨ i = 10 ∨ i = ch ∨ i = cl ∨ i = ah ∨ i = al := by
                rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp
              have hj6 : j = 0 ∨ j = 10 ∨ j = ch ∨ j = cl ∨ j = ah ∨ j = al := by
                rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp
              have he := hedges i j hi6 hj6 hadj
              have xah : x ah = w ah := by simp [x]
              have xal : x al = s := by simp [x, Ne.symm h0_al, Ne.symm h10_al, Ne.symm hch_al, Ne.symm hah_al]
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exfalso; rcases hj with h | h | h | h | h
                · exact h0_cl h.symm
                · exact h10_cl h.symm
                · exact hch_cl h.symm
                · exact hcl_ah h
                · exact hcl_al h
              · exfalso; rcases hi with h | h | h | h | h
                · exact h0_cl h.symm
                · exact h10_cl h.symm
                · exact hch_cl h.symm
                · exact hcl_ah h
                · exact hcl_al h
              · simp [xah, xal, hah_al]
              · simp [xah, xal, Ne.symm hah_al]
            · have xj : x j = 0 := by
                simp only [not_or] at hj; simp [x, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2]
              rw [xj, mul_zero]; exact h0
          · have xi : x i = 0 := by
              simp only [not_or] at hi; simp [x, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]
            rw [xi, zero_mul]; exact h0
        · simp only [if_neg hadj]; exact h0
      calc ∑ i, ∑ j, (if adj i j then x i * x j else 0)
          ≤ ∑ i, ∑ j, ((if i = ah ∧ j = al then w ah * s else 0) + (if i = al ∧ j = ah then s * w ah else 0)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = 2 * w ah * s := by
            simp_rw [Finset.sum_add_distrib, ite_and]
            have h1 : ∀ a b : Fin 13, ∀ c : ℝ,
                (∑ i : Fin 13, ∑ j : Fin 13, if i = a then if j = b then c else 0 else 0) = c := by
              intro a b c; simp
            rw [h1, h1]; ring
    have h3 : 3 * w ah + s ≤ 1 / 2 := by
      have hw0 : w ah ≤ w 0 := hsym0 ah
      have hw10 : 0 ≤ w 10 := hnn 10
      dsimp only [s]; linarith only [hw0, hw10, hah]
    have hsle : s ≤ w ah := le_trans hle hal
    have h16 : 16 * w ah * s ≤ (3 * w ah + s) ^ 2 := by
      have hdiff : (3 * w ah + s) ^ 2 - 16 * w ah * s = (w ah - s) * (9 * w ah - s) := by ring
      have hge0 : 0 ≤ (w ah - s) * (9 * w ah - s) :=
        mul_nonneg (sub_nonneg.mpr hsle) (by linarith only [hsle, hnn ah])
      linarith only [hdiff, hge0]
    have hpay : 25 * energy x ≤ 1 := by
      have hnn3 : 0 ≤ 3 * w ah + s := by linarith only [hnn ah, hs_pos]
      have hsq : (3 * w ah + s) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [h3, hnn3]
      linarith only [hxeng, h16, hsq]
    exact hbad ⟨x, hxbd, hxsum, hpay⟩
  have hcl_ge : s - w al ≤ w cl := by dsimp only [s]; linarith only [hm1241]
  have hE_gt : 1 < 50 * (w ah * w al + w ch * (s - w al)) := by
    by_contra hle; push Not at hle
    let x : Fin 13 → ℝ := fun i =>
      if i = 0 ∨ i = 10 ∨ i = ch ∨ i = ah ∨ i = al then w i
      else if i = cl then s - w al else 0
    have hxbd : ∀ i, 0 ≤ x i ∧ x i ≤ w i := by
      intro i; unfold x
      by_cases h1 : i = 0 ∨ i = 10 ∨ i = ch ∨ i = ah ∨ i = al
      · simp [h1, hnn i]
      · by_cases h2 : i = cl
        · subst h2; simp [h1]; constructor <;> linarith only [hsal, hcl_ge]
        · simp [h1, h2, hnn i]
    have hxsum : (∑ i, x i) = 1 / 2 := by
      have hsupp : (∑ i, x i) = ∑ i ∈ ({0, 10, ch, ah, al, cl} : Finset (Fin 13)), x i := by
        symm; apply Finset.sum_subset (subset_univ _)
        intro i _ hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        simp [x, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2]
      rw [hsupp,
          sum_insert (by simp [h0_10, h0_ch, h0_ah, h0_al, h0_cl]),
          sum_insert (by simp [h10_ch, h10_ah, h10_al, h10_cl]),
          sum_insert (by simp [hch_ah, hch_al, hch_cl]),
          sum_insert (by simp [hah_al, Ne.symm hcl_ah]),
          sum_insert (by simp [Ne.symm hcl_al]), sum_singleton]
      have x0 : x 0 = w 0 := by simp [x]
      have x10 : x 10 = w 10 := by simp [x]
      have xch : x ch = w ch := by simp [x]
      have xah : x ah = w ah := by simp [x]
      have xal : x al = w al := by simp [x]
      have xcl : x cl = s - w al := by simp [x, Ne.symm h0_cl, Ne.symm h10_cl, Ne.symm hch_cl, hcl_ah, hcl_al]
      rw [x0, x10, xch, xah, xal, xcl]; dsimp only [s]; ring
    have hxeng : energy x ≤ 2 * (w ah * w al + w ch * (s - w al)) := by
      unfold energy
      have hterm : ∀ i j : Fin 13, (if adj i j then x i * x j else 0) ≤
          (if i = ah ∧ j = al then w ah * w al else 0) +
          (if i = al ∧ j = ah then w al * w ah else 0) +
          (if i = ch ∧ j = cl then w ch * (s - w al) else 0) +
          (if i = cl ∧ j = ch then (s - w al) * w ch else 0) := by
        intro i j
        have hp1 : 0 ≤ w ah * w al := mul_nonneg (hnn ah) (hnn al)
        have hp1' : 0 ≤ w al * w ah := mul_nonneg (hnn al) (hnn ah)
        have hp2 : 0 ≤ w ch * (s - w al) := mul_nonneg (hnn ch) (by linarith only [hsal])
        have hp2' : 0 ≤ (s - w al) * w ch := mul_nonneg (by linarith only [hsal]) (hnn ch)
        have h0 : 0 ≤ (if i = ah ∧ j = al then w ah * w al else 0) +
            (if i = al ∧ j = ah then w al * w ah else 0) +
            (if i = ch ∧ j = cl then w ch * (s - w al) else 0) +
            (if i = cl ∧ j = ch then (s - w al) * w ch else 0) :=
          add_nonneg (add_nonneg (add_nonneg (by split_ifs; exact hp1; exact le_rfl)
                                             (by split_ifs; exact hp1'; exact le_rfl))
                                 (by split_ifs; exact hp2; exact le_rfl))
                     (by split_ifs; exact hp2'; exact le_rfl)
        by_cases hadj : adj i j = true
        · simp only [if_pos hadj]
          by_cases hi : i = 0 ∨ i = 10 ∨ i = ch ∨ i = cl ∨ i = ah ∨ i = al
          · by_cases hj : j = 0 ∨ j = 10 ∨ j = ch ∨ j = cl ∨ j = ah ∨ j = al
            · have he := hedges i j hi hj hadj
              have xch : x ch = w ch := by simp [x]
              have xah : x ah = w ah := by simp [x]
              have xal : x al = w al := by simp [x]
              have xcl : x cl = s - w al := by simp [x, Ne.symm h0_cl, Ne.symm h10_cl, Ne.symm hch_cl, hcl_ah, hcl_al]
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [xch, xcl, hch_ah, hch_al, Ne.symm hch_cl]
              · simp [xch, xcl, hcl_ah, hcl_al, hch_cl]
              · simp [xah, xal, Ne.symm hch_ah, Ne.symm hcl_ah, hah_al]
              · simp [xah, xal, Ne.symm hch_al, Ne.symm hcl_al, Ne.symm hah_al]
            · have xj : x j = 0 := by
                simp only [not_or] at hj; simp [x, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2]
              rw [xj, mul_zero]; exact h0
          · have xi : x i = 0 := by
              simp only [not_or] at hi; simp [x, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2]
            rw [xi, zero_mul]; exact h0
        · simp only [if_neg hadj]; exact h0
      calc ∑ i, ∑ j, (if adj i j then x i * x j else 0)
          ≤ ∑ i, ∑ j, ((if i = ah ∧ j = al then w ah * w al else 0) +
              (if i = al ∧ j = ah then w al * w ah else 0) +
              (if i = ch ∧ j = cl then w ch * (s - w al) else 0) +
              (if i = cl ∧ j = ch then (s - w al) * w ch else 0)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = 2 * (w ah * w al + w ch * (s - w al)) := by
            simp_rw [Finset.sum_add_distrib, ite_and]
            have h1 : ∀ a b : Fin 13, ∀ c : ℝ,
                (∑ i : Fin 13, ∑ j : Fin 13, if i = a then if j = b then c else 0 else 0) = c := by
              intro a b c; simp
            rw [h1, h1, h1, h1]; ring
    exact hbad ⟨x, hxbd, hxsum, by linarith only [hxeng, hle]⟩
  have hf4_ineq : 0 ≤ 1 - 10 * (w 0 - w ch + w ah + w 10) := by
    have hsq : 0 ≤ (w ch - 1 / 10) ^ 2 := sq_nonneg _
    have hdiff : 0 ≤ (w ch - w ah) * w al := mul_nonneg (by linarith only [hah]) (hnn al)
    have hch_nn : 0 ≤ w ch := hnn ch
    by_contra hlt; push Not at hlt
    have hs_up : s ≤ 2 / 5 - 2 * w ch := by dsimp only [s]; linarith only [hlt]
    have hprod : w ch * s ≤ w ch * (2 / 5 - 2 * w ch) := mul_le_mul_of_nonneg_left hs_up hch_nn
    have h1 : 50 * (w ah * w al + w ch * (s - w al)) ≤ 1 := by
      have hid : 1 - 50 * (w ch * (2 / 5 - 2 * w ch)) = 100 * (w ch - 1 / 10) ^ 2 := by ring
      have hid2 : w ah * w al + w ch * (s - w al) = w ch * s - (w ch - w ah) * w al := by ring
      linarith only [hprod, hid, hid2, hsq, hdiff]
    linarith only [hE_gt, h1]
  have hf5_ineq : 0 ≤ 11 - 50 * (w 0 + w 10) := by
    by_contra hlt; push Not at hlt
    have hA : 0 ≤ w ah + w al := add_nonneg (hnn ah) (hnn al)
    have hB : 0 ≤ w ch + (s - w al) := by linarith only [hnn ch, hsal]
    have hsq1 : 4 * (w ah * w al) ≤ (w ah + w al) ^ 2 := by
      have h := sq_nonneg (w ah - w al); linarith only [h]
    have hsq2 : 4 * (w ch * (s - w al)) ≤ (w ch + (s - w al)) ^ 2 := by
      have h := sq_nonneg (w ch - (s - w al)); linarith only [h]
    have hsumAB : (w ah + w al) + (w ch + (s - w al)) = 1 / 2 - (w 0 + w 10) := by dsimp only [s]; ring
    have hcomb : 4 * (w ah * w al + w ch * (s - w al)) ≤ (1 / 2 - (w 0 + w 10)) ^ 2 := by
      have hAB := mul_nonneg hA hB
      have hid : (1 / 2 - (w 0 + w 10)) ^ 2 = (w ah + w al) ^ 2 + 2 * ((w ah + w al) * (w ch + (s - w al))) + (w ch + (s - w al)) ^ 2 := by
        rw [← hsumAB]; ring
      linarith only [hAB, hsq1, hsq2, hid]
    have hup : (1 / 2 - (w 0 + w 10)) ^ 2 ≤ (7 / 25 : ℝ) ^ 2 := by
      have h0 : 0 ≤ 1 / 2 - (w 0 + w 10) := by linarith only [hA, hB, hsumAB]
      have h1 : 1 / 2 - (w 0 + w 10) ≤ 7 / 25 := by linarith only [hlt]
      nlinarith only [h0, h1]
    linarith only [hcomb, hup, hE_gt]
  have hwah_lt : w ah ≤ 1 / 10 := by linarith only [hsym0 ch, hnn 10, hf4_ineq]
  have hwch_le : w ch ≤ 1 / 5 := by linarith only [hatom ch]
  have hf6_ineq : 0 ≤ 5 * (2 * w cl + w al) - 1 := by
    have h1 : w ah * w al ≤ (1 / 10) * w al := mul_le_mul_of_nonneg_right hwah_lt (hnn al)
    have h2 : w ch * (s - w al) ≤ (1 / 5) * w cl :=
      le_trans (mul_le_mul_of_nonneg_right hwch_le (by linarith only [hsal]))
               (mul_le_mul_of_nonneg_left hcl_ge (by norm_num))
    linarith only [hE_gt, h1, h2]
  have hf7_ineq : 0 ≤ 4 - 5 * (2 * w 0 + 2 * w 10 + 2 * w ch + 2 * w ah + w al) := by
    have h1 : w ah * w al ≤ (1 / 10) * w al := mul_le_mul_of_nonneg_right hwah_lt (hnn al)
    have h2 : w ch * (s - w al) ≤ (1 / 5) * (s - w al) :=
      mul_le_mul_of_nonneg_right hwch_le (by linarith only [hsal])
    have h3 : 1 < 50 * ((1 / 10) * w al + (1 / 5) * (s - w al)) := by linarith only [hE_gt, h1, h2]
    dsimp only [s] at h3
    linarith only [h3]
  intro f hf
  simp only [caseForms, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval_diffForm ch cl hch_cl]; linarith only [hcl]
  · rw [eval_diffForm ah al hah_al]; linarith only [hal]
  · rw [eval_diffForm ch ah hch_ah]; linarith only [hah]
  · rw [maskForm, evalV_lowTarget _ w hsum]
    have hm5 : mass ((1 <<< 0) ||| (1 <<< 10) ||| (1 <<< ah.val) ||| (1 <<< al.val) ||| (1 <<< ch.val)) w =
        w 0 + w 10 + w ah + w al + w ch := by
      have hset : univ.filter (fun i : Fin 13 =>
          (((1 <<< 0) ||| (1 <<< 10) ||| (1 <<< ah.val) ||| (1 <<< al.val) ||| (1 <<< ch.val)) : ℕ).testBit i.val = true) =
          {0, 10, ah, al, ch} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        have h0 : (1 <<< 0).testBit i.val = decide (i = (0 : Fin 13)) := testBit_shiftLeft_one 0 i
        have h10 : (1 <<< 10).testBit i.val = decide (i = (10 : Fin 13)) := testBit_shiftLeft_one 10 i
        simp only [Nat.testBit_or, Bool.or_eq_true, h0, h10, testBit_shiftLeft_one, decide_eq_true_eq]
        constructor
        · rintro ((((rfl | rfl) | rfl) | rfl) | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
      unfold mass; rw [hset,
          sum_insert (by simp [h0_10, h0_ah, h0_al, h0_ch]),
          sum_insert (by simp [h10_ah, h10_al, h10_ch]),
          sum_insert (by simp [hah_al, Ne.symm hch_ah]),
          sum_insert (by simp [Ne.symm hch_al]), sum_singleton]
      ring
    rw [hm5]; dsimp only [s] at hsal; linarith only [hsal]
  · have h := eval_linear_sum 1 [(0, -10), (ch, 10), (ah, -10), (10, -10)] w hsum
    have hEq : (mkV fun j => (1 : ℤ) + (if j = 0 then -10 else 0) + (if j = ch.val then 10 else 0) +
        (if j = ah.val then -10 else 0) + (if j = 10 then -10 else 0)) =
        (mkV fun j => (1 : ℤ) + (([(0, -10), (ch, 10), (ah, -10), (10, -10)] : List (Fin 13 × ℤ)).map fun t => if j = t.1.val then t.2 else 0).sum) := by
      congr 1; funext j; simp; ring
    rw [hEq, h]; simp; linarith only [hf4_ineq]
  · have h := eval_linear_sum 11 [(0, -50), (10, -50)] w hsum
    have hEq : (mkV fun j => (11 : ℤ) + (if j = 0 then -50 else 0) + (if j = 10 then -50 else 0)) =
        (mkV fun j => (11 : ℤ) + (([(0, -50), (10, -50)] : List (Fin 13 × ℤ)).map fun t => if j = t.1.val then t.2 else 0).sum) := by
      congr 1; funext j; simp; ring
    rw [hEq, h]; simp; linarith only [hf5_ineq]
  · have h := eval_linear_sum (-1) [(cl, 10), (al, 5)] w hsum
    have hEq : (mkV fun j => (-1 : ℤ) + (if j = cl.val then 10 else 0) + (if j = al.val then 5 else 0)) =
        (mkV fun j => (-1 : ℤ) + (([(cl, 10), (al, 5)] : List (Fin 13 × ℤ)).map fun t => if j = t.1.val then t.2 else 0).sum) := by
      congr 1; funext j; simp; ring
    rw [hEq, h]; simp; linarith only [hf6_ineq]
  · have h := eval_linear_sum 4 [(0, -10), (10, -10), (ch, -10), (ah, -10), (al, -5)] w hsum
    have hEq : (mkV fun j => (4 : ℤ) + (if j = 0 then -10 else 0) + (if j = 10 then -10 else 0) +
        (if j = ch.val then -10 else 0) + (if j = ah.val then -10 else 0) + (if j = al.val then -5 else 0)) =
        (mkV fun j => (4 : ℤ) + (([(0, -10), (10, -10), (ch, -10), (ah, -10), (al, -5)] : List (Fin 13 × ℤ)).map fun t => if j = t.1.val then t.2 else 0).sum) := by
      congr 1; funext j; simp; ring
    rw [hEq, h]; simp; linarith only [hf7_ineq]

theorem split_lin (ctx : List Vec13) (sp : Vec13) (w : Fin 13 → ℝ)
    (hctx : ∀ v ∈ ctx, 0 ≤ evalV v w)
    (hL : (∀ v ∈ ctx ++ [sp], 0 ≤ evalV v w) → Sol w)
    (hR : (∀ v ∈ ctx ++ [negV sp], 0 ≤ evalV v w) → Sol w) : Sol w := by
  by_cases h : 0 ≤ evalV sp w
  · apply hL; intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact hctx v h1
    · rw [List.mem_singleton.mp h2]; exact h
  · apply hR; intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact hctx v h1
    · rw [List.mem_singleton.mp h2, evalV_negV]; linarith only [h]

theorem split_lin_pos (ctx : List Vec13) (sp nsp : Vec13) (hneg : nsp = negV sp) (w : Fin 13 → ℝ)
    (hctx : ∀ v ∈ ctx, 0 ≤ evalV v w)
    (hL : (∀ v ∈ ctx ++ [sp], 0 ≤ evalV v w) → Sol w)
    (hR : (∀ v ∈ ctx ++ [nsp], 0 ≤ evalV v w) → Sol w) : Sol w := by
  subst hneg; exact split_lin ctx sp w hctx hL hR

theorem ctx_append_assoc {α : Type*} (p : α → Prop) (a b c : List α)
    (h : ∀ x ∈ (a ++ b) ++ c, p x) : ∀ x ∈ a ++ (b ++ c), p x := by
  intro x hx; exact h x (by rwa [List.append_assoc])

theorem valid_c0 : ValidOrder1241 6 7 3 4 := valid_base.swap_ca
def extra_c0 : List Vec13 := [⟨0,0,0,0,0,0,1,-1,0,0,0,0,0⟩,⟨0,0,0,1,-1,0,0,0,0,0,0,0,0⟩,⟨0,0,0,-1,0,0,1,0,0,0,0,0,0⟩,⟨-1,1,1,-1,-1,1,-1,1,1,1,-1,1,1⟩,⟨-9,1,1,-9,1,1,11,1,1,1,-9,1,1⟩,⟨-39,11,11,11,11,11,11,11,11,11,-39,11,11⟩,⟨-1,-1,-1,-1,4,-1,-1,9,-1,-1,-1,-1,-1⟩,⟨-6,4,4,-6,-1,4,-6,4,4,4,-6,4,4⟩]
theorem extra_c0_eq : extra_c0 = caseForms 6 7 3 4 := by rfl
private def cert_0 : LeafCert := ⟨[⟨1625,7,891113150293120,5,[(17,2),(86,1),(70,10),(83,10)],1,[(81,1)]⟩,⟨1613,12,1887548593186320,5,[(86,1),(16,2),(70,10)],1,[(80,1)]⟩,⟨1113,7,26464629323548344,1,[(85,1)],1,[(81,1)]⟩,⟨3225,1,572344368914000,5,[(86,1),(70,10),(29,2)],10,[(77,10),(14,2),(92,10),(86,1),(70,20),(83,10),(81,5)]⟩,⟨2218,0,6263512400983048,5,[(70,10),(86,1),(31,2)],4,[(81,1),(71,2),(92,4),(70,12),(83,8),(68,2),(86,1)]⟩],[(9,[(83,2111003556264200),(81,4420640282633450)]),(13,[(83,15920421276833960),(81,6869783391452730),(92,280191043176760),(91,193245479040440),(87,185302509737840)]),(16,[(79,3393964436142520)]),(20,[(79,618215936245400)]),(21,[(80,946873044434400)]),(26,[(84,294293380828480)]),(28,[(80,57303526435840)]),(29,[(83,80296539763012980),(92,31317562004915240)]),(30,[(86,715430461142500)]),(31,[(81,14820175105821670),(79,1162960509165040),(84,107828054196683320),(83,25101663108018220),(80,4748144200305400)]),(32,[(81,3755629854365800)]),(34,[(83,9868123107482800)]),(35,[(79,1054916776799720)]),(37,[(84,352149786931040),(82,60403174194280)]),(38,[(79,1054916776799720)]),(40,[(84,10016026455995000)]),(41,[(81,3040199393223300),(83,12792382033529360)]),(43,[(82,4898286217638560)]),(48,[(84,1521402023318400)]),(50,[(79,3164750330399160),(86,1161615363251976)]),(51,[(83,5285513355075080)]),(61,[(86,26587470391600)]),(65,[(91,28761603855878200)]),(67,[(92,324936007230812200),(81,40791558551987050),(87,1500724643024160),(82,15857367798938800)]),(68,[(81,158678104207554300),(83,201454951813513700),(82,335505229685466350)]),(70,[(79,110312050201340800),(90,83080103603439800),(82,92116765843183100),(80,130578045992197600),(85,381288186065241800)]),(71,[(91,8958476749892200),(82,179956487027873950)]),(74,[(82,748691545186800)]),(75,[(82,7154304611425000)]),(76,[(79,6420654412715400),(80,859552896537600)]),(77,[(80,286517632179200),(83,17190863986840700),(79,5274583883998600)]),(78,[(81,11427407988096350),(92,26394421244792200),(86,16772259139673960),(82,22990325672886200)]),(79,[(81,16359620113662150)]),(80,[(80,143258816089600)]),(81,[(92,14710341572402575),(81,32911041037810200),(82,170850314620188175),(91,23511491159661925)]),(82,[(86,22191995920752895)]),(83,[(92,244904780984214400)]),(86,[(92,20892798618268100)]),(92,[(92,65096694389892000)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_0 : checkLeaf (((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) cert_0 = true := by decide +kernel
private def cert_1 : LeafCert := ⟨[⟨4394,6,95802740426850,100,[(17,27),(40,13),(41,27),(50,13),(79,67),(95,67)],1,[(93,1)]⟩,⟨5460,1,36877999158976,1000,[(43,400),(48,57),(65,571),(79,857),(83,1429),(87,11),(89,114),(95,571)],5,[(79,10),(95,5),(17,2),(0,2),(31,2)]⟩,⟨5418,6,619974498456,100,[(20,27),(40,13),(41,27),(50,13),(79,67),(95,67)],1,[(93,1)]⟩,⟨2730,12,13175435917958,1,[(95,1)],5,[(95,5),(51,2),(13,2),(0,2)]⟩,⟨3225,1,172544850091396,1,[(93,1)],95,[(17,4),(77,40),(41,32),(83,10),(79,110),(38,2),(51,2),(95,55),(70,80),(43,6),(16,34)]⟩,⟨4390,6,32498061225306,1,[(81,1)],1,[(93,1)]⟩,⟨2466,12,29556086907882,1,[(80,1)],1,[(94,1)]⟩,⟨2226,0,71854177613044,1,[(80,1)],10,[(46,2),(50,2),(43,2),(79,10),(89,1),(17,2),(95,10)]⟩,⟨1613,12,254380619922906,1,[(94,1)],1,[(80,1)]⟩,⟨2709,6,57526188102972,1,[(93,1)],100,[(20,27),(40,13),(41,27),(50,13),(79,67),(95,67)]⟩,⟨2729,1,33963888913892,5,[(79,10),(95,5),(17,2),(0,2),(31,2)],1000,[(43,400),(48,57),(65,571),(79,857),(83,1429),(87,11),(89,114),(95,571)]⟩,⟨5418,7,69676857664718,100,[(20,27),(40,13),(41,27),(50,13),(79,67),(95,67)],1,[(94,1)]⟩,⟨4898,6,4258121862390,1,[(81,1)],1,[(93,1)]⟩,⟨4932,0,21272892995176,1,[(90,1)],1,[(92,1)]⟩,⟨4394,7,76304806171130,100,[(17,27),(40,13),(41,27),(50,13),(79,67),(95,67)],1,[(94,1)]⟩],[(0,[(87,24769129305490),(89,23577523420476)]),(1,[(89,18499206744820)]),(6,[(79,188993854689340)]),(12,[(41,108468149880800)]),(13,[(29,2604114535068),(94,219263666222580),(87,902525561340)]),(16,[(93,223071091210840),(83,1414527666734240),(77,256987233471200),(87,627012004750),(94,187773565067350),(95,258249655270505)]),(17,[(82,136734548584560)]),(20,[(82,438527332445160)]),(29,[(95,274285838552580),(83,1245094366854940)]),(31,[(83,1851864336875580),(95,473428291875235),(90,132119739812960),(92,146675177980420),(81,89604830860670),(76,141833671139280),(46,19905949476168),(94,29801459914400)]),(32,[(83,272560687969900)]),(36,[(83,306067812930900)]),(38,[(94,389171625897910),(93,294757149040960),(95,226241178602005),(38,35394965435816),(79,188993854689340),(83,1204252032646840)]),(40,[(82,25795533955980),(89,10656701438948),(41,34644925882716)]),(41,[(83,2330933900297220),(88,80413878575180),(45,37798770937868),(95,966013020608485),(47,102193499433808)]),(43,[(43,33092862684972),(83,2657790101600920),(91,42668944284340),(82,317093844191860),(93,78072097224140),(95,352746582615175),(90,225878817198400),(88,109543709598768)]),(47,[(83,1667196834134680)]),(50,[(82,269765335122840),(89,32898239949420)]),(51,[(51,39919998671388)]),(79,[(82,1348826675614200)]),(83,[(95,6225301109038700),(89,491695647382580)]),(89,[(89,18783094383639)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_1 : checkLeaf ((((((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,-1,-1,-1,-1,-1,1⟩]) cert_1 = true := by decide +kernel
private def cert_2 : LeafCert := ⟨[⟨5418,6,132634207983444640488,5,[(70,10),(86,1),(41,2)],1,[(93,1)]⟩,⟨1625,7,609559439897035298208,1,[(94,1)],1,[(81,1)]⟩,⟨2709,6,156377946734380790304,1,[(93,1)],5,[(70,10),(86,1),(41,2)]⟩,⟨2466,12,46654986087017334104,1,[(80,1)],1,[(94,1)]⟩,⟨4394,7,132855308241153827112,5,[(70,10),(86,1),(41,2)],1,[(94,1)]⟩,⟨1689,6,239804625302468493494,1,[(93,1)],1,[(81,1)]⟩,⟨1613,12,336045859473557668306,1,[(94,1)],1,[(80,1)]⟩,⟨4390,7,14725689719604615254,1,[(81,1)],1,[(94,1)]⟩,⟨2466,0,24272781995825204364,1,[(80,1)],1,[(65,2),(79,2),(94,1)]⟩],[(9,[(96,295387603148072269530)]),(13,[(83,267345990497099867800)]),(14,[(95,14796348681642811210)]),(15,[(31,102937632383048935480)]),(16,[(94,207895490517741638580),(95,97114671774317837490)]),(23,[(87,448468771885641810)]),(29,[(93,211729537578964054620)]),(31,[(84,1711139294081616889060),(95,66841988904849512760),(72,984236433822052749820),(93,840533285869146721670),(91,385105792793737089430),(35,15217408876179972332)]),(32,[(70,543807022714443109960),(71,219355402739949620600)]),(34,[(83,640834174276202580540)]),(38,[(77,38491319634575398820),(93,731256566447337825040)]),(40,[(96,198210562025675587710),(89,5729151439601164436)]),(47,[(94,79526879597090461550)]),(50,[(51,60077436925559288452),(86,10195017246548295368),(93,38491319634575398820),(87,3144215848469348922)]),(51,[(96,646809590727525380400),(92,539990481683082180670)]),(65,[(86,538204493048882184170),(83,1915315938965668596900),(88,109677701369974810300),(96,9339070241642822165850)]),(66,[(96,1845080258730476729000)]),(70,[(94,79441849896431595750),(95,2706566722983187427200),(90,2737867960381386114000),(92,12135176716352588921800),(84,11801114701878595590500)]),(71,[(93,3132528570783955563500),(83,14153826611522578091100),(95,3096599241494527412350),(90,2284797282057789291600)]),(72,[(96,4087549114547581157800)]),(76,[(96,3096496304419203219250),(92,393340493556680590300)]),(77,[(95,95184560203249365100),(92,143221692680862509800),(80,95184560203249365100),(96,4949834541402907270650),(89,33574149142578808080)]),(79,[(85,151709966991661346650),(84,2316287381978833533200),(86,183137621410008638200),(90,667030116720473403950)]),(80,[(93,441603878428520747600),(91,1901513517763412208000),(80,303409774947815054550)]),(81,[(90,63566052142892184675),(92,2929863956367051903525),(83,5545039020704832043750),(96,385882329614905819475),(95,225681938998175823725),(81,1968451246255510760150),(91,113497355736305746975),(84,7475355773658136253950)]),(82,[(84,12615876528064003911400),(93,1532286216167300122100)]),(83,[(83,9609468867305725394500),(92,23882502508429151505000),(93,2197128357408060437100),(94,1323904641990630888750),(96,26723887997074537867250)]),(86,[(92,1633566115538118687800),(96,2024875635132014087715)]),(89,[(94,134958234157580003820)]),(92,[(92,3048946745411531726250)]),(94,[(96,4765217019838436381875),(94,1303300823450282434275)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_2 : checkLeaf (((((((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,1,1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,-1,1,1,1,-1⟩]) cert_2 = true := by decide +kernel
private def cert_3 : LeafCert := ⟨[⟨4390,6,14924851692765457197877045346013487072597862012295718417584,1,[(81,1)],1,[(93,1)]⟩,⟨5460,0,7470958050604690112496280068645046895655170837414811635184,5,[(43,2),(83,10),(70,10),(86,1)],1,[(96,1)]⟩,⟨4436,0,4983003089903552020514416185259045155593357238517613396976,5,[(86,1),(83,10),(43,2),(70,10)],1,[(96,1)]⟩,⟨2730,0,20247988494999263572930519042317453226166092004855601039792,1,[(96,1)],5,[(43,2),(83,10),(70,10),(86,1)]⟩,⟨4394,6,2281554231932584871836024236618759054919629181596541451568,5,[(86,1),(41,2),(70,10)],1,[(93,1)]⟩,⟨4394,7,10538767871647192008748007726880667763528728117369791946128,5,[(86,1),(41,2),(70,10)],1,[(94,1)]⟩,⟨6434,7,3596699403843817512690716764328443867829220707516482179840,1,[(81,1)],1,[(94,1)]⟩,⟨2709,6,11467351764088066218557526945232017934394956055786063803488,1,[(93,1)],5,[(86,1),(41,2),(70,10)]⟩,⟨1625,7,14248398236191996532704287261011638548829223375255196921888,1,[(94,1)],1,[(81,1)]⟩,⟨2466,12,15362293526267128606498854742704234664992797016590756384496,1,[(80,1)],1,[(94,1)]⟩,⟨1613,12,36302262764168476674203389646510258625034230186281191588512,1,[(94,1)],1,[(80,1)]⟩,⟨5418,6,8431139937546302286783226841346519970811954602497068165472,5,[(86,1),(41,2),(70,10)],1,[(93,1)]⟩],[(13,[(79,11453293541856901165867586271629298964283675444192454349440),(38,1689146316019512424245002117159231099237865891821496198720)]),(14,[(83,33796434920371646318286899657249904487533035492695462632000),(79,16489674220475534239806233522837391848067361951018314631200)]),(16,[(79,13084230641281190473974972277680673181888207284375555695360),(29,9584067741807304308420769605102112158713713573749888169440),(38,494423601749788755505508147339246694406835709914121505248),(89,382373753265751862422640083328861077284620979965332695456)]),(17,[(43,8362370025801527408650728609549676768208240591883569849760)]),(29,[(87,3547549962066394161266423020072505047363436686721450888208),(91,36923469405819244510146040135265902629753638520542404007040),(93,86468560844897398219565295648037641371702153054729120081610),(65,66866136031380811983389068054653139160337690810201335329920),(94,20625932382838418709358398401486202429161356239613759272870),(71,205883882090329534557175392057329005686496162900118891197440)]),(30,[(70,32351743406390900071059301470887118573582670591868797062720)]),(31,[(83,10975255995917866010080802547012406913089237555812379156800),(94,15477912640292745136078040769110643643869129925185998572800),(82,56934839934920914419710374167122191615444893364771645950990),(86,679399269186186196404474614792389290750465649194667704144),(65,34755558608305116673644183931348621403267116496350879780800)]),(35,[(82,7265210071760002580759464960553706542837032431244896359550)]),(38,[(78,386439051244963647238748227205064306039957032149490686080),(94,31740322519922752326499340342050187517276951400096614382300),(93,3377641325486172577607231466518451703401838354513179266180)]),(40,[(82,40747314002436944481929652959785292248122964551081648700460),(70,1279181753330080269841998657102132020335308807933857931360),(83,39590039503836263054475759505338787038855369569767415853600)]),(41,[(81,11106308433279801534388822552692889729569117928773541697520),(65,175716062105997445274063139554155913492705332612363314653280),(79,92746690905386062698106586203870446790340236883293155378240),(93,38360201067231758493807649518681262329084808783229153774640),(82,91660208071749863873576524307308566537645943334485588133360)]),(43,[(93,23340563536089061724428529759957580737706568019101009296725),(86,2712165543610590025269106432000850057955176168355048171024),(96,4999446532041754369830173485577812416554711030791952859360),(79,26925241225027730886517194785061746441882427199496192962080),(81,73321991150127372641755119845766886560306175706586785043600),(78,22630599542130175307670889697054831862970002329123608911840),(83,362787251762862705733226441189288431873295852461198828301280),(94,22201675877931070367849934817387347054543893737111779757195)]),(50,[(80,1628493677150745245074958475091249994457365160467445847200),(89,9164482619783410838454604395154571212302166981678768688832),(82,28586720387227191451649373329008034002815413814418211855920)]),(51,[(65,67821725154987488628026034890627807860052184073952367023520)]),(70,[(82,316550308073900615857106156399191471518216497750571638829150)]),(71,[(82,64900601156272641105170031549366259558156656222644413948350)]),(78,[(95,65200259027705977162636733325220939956526356021583380418800)]),(79,[(82,24159180474958273155418374228084678059555097160775004325850),(80,73342727413459703388011525700677189928813181823920609654800)]),(80,[(95,8428807305081788634576741955042657477910148383946678572400),(83,399569222101148977352021072766743980001554272429273541586400)]),(81,[(83,6778837848076290545688416628777498298599588276601030420800),(82,264313686919813300241994397151065114979019335032706830919700)]),(83,[(94,397183421938840117458407976101950649378473667126118804006650),(86,53129295868398880046807168576464126865020770467600915744640),(92,15524424625018428237225849441867169339198335787321599465600),(93,18167817153020778567232014659193455178504772850781551026150)]),(93,[(95,4071234192876863112687396187728124986143412901168614618000)])],[(⟨-1,1,-11,-24,10,1,-16,16,6,0,-2,30,-6⟩,187638409664700791367626172124973168363344483796256793200),(⟨-3,9,-4,-2,19,9,-14,30,-21,7,-6,22,-23⟩,439386685422221292484946267512713160360090021881054867600),(⟨21,2,-17,-3,24,2,-15,-15,5,-30,29,-19,9⟩,30997098344240634842640776190119760797781088198821997200),(⟨-30,-1,-14,5,9,-1,11,11,4,4,1,-2,14⟩,85988890209160530133980780515786537094419251173392133600),(⟨-108,92,13,-128,-23,92,-98,87,66,12,-106,150,-12⟩,13709121416216487237748744102214545798563496990290412800),(⟨-30,27,-15,-18,7,27,3,3,2,1,-10,25,-8⟩,39596879131223832696721082788664605436557295618747485200),(⟨150,-105,-7,-72,-93,-105,-29,-29,114,-23,145,137,-88⟩,559383810480778636330537217324347561894568234738490000),(⟨-1000,-176,-348,-190,887,-176,270,270,819,14,81,438,453⟩,101965903157194087544479527183314033463322969527480000),(⟨4,2,-15,0,0,2,-5,-5,5,-28,30,1,3⟩,191782510717304224948809989412889629485247195603592812000),(⟨-17,5,-11,-16,5,5,-3,-3,25,-30,13,12,11⟩,357795285939768135869451263208388611173878422778364422800),(⟨-30,15,-21,11,16,15,5,6,-6,-28,24,-14,14⟩,128280733479512864751220235175570466973008439662199626800),(⟨-9,-11,1,-9,-3,-11,-4,-5,30,0,-2,-6,28⟩,56434969753270698414442672196677351786889627855166759600),(⟨-5,30,-8,1,-4,30,-14,-7,-1,-7,-13,9,-7⟩,740161618927237189594906713443840517936230214270020520000)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_3 : checkLeaf (((((((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,1,1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) cert_3 = true := by decide +kernel
private def cert_4 : LeafCert := ⟨[⟨2709,6,667540762192120630029177864,1,[(93,1)],5,[(70,10),(86,1),(41,2)]⟩,⟨1177,6,884145778118298209035005457,1,[(93,1)],1,[(81,1)]⟩,⟨1113,7,788928686865988896703687871,1,[(85,1)],1,[(81,1)]⟩,⟨1613,12,1935625450459475338616790672,5,[(86,1),(16,2),(70,10)],1,[(80,1)]⟩,⟨5418,6,559750878359828802851515600,5,[(70,10),(86,1),(41,2)],1,[(93,1)]⟩,⟨6434,6,27548191184210478644295000,1,[(81,1)],1,[(93,1)]⟩],[(2,[(94,631874338817471387287707720)]),(10,[(81,149231400722761968460918040)]),(12,[(85,2936035390921387023505080)]),(13,[(43,87683557143957433020547008),(29,465804066059525327229642720),(81,2814502514383384078044523360)]),(14,[(31,347532750112292465885633536)]),(15,[(31,203909396675282872119691160)]),(16,[(29,105810583112503159204074752),(80,308865518530768325293024760),(43,944125084988472514431760528),(31,55945289775803451055706184)]),(17,[(93,618904094208208635859212280),(70,1023727128679259526310986800),(81,1092932894599260663360985560),(31,187179861784540690913882872)]),(18,[(94,1652407500801513447013260670)]),(20,[(80,744757841083870446937385440)]),(29,[(83,3674865878416621242291628560),(70,11083161910798568714495993520),(93,11391180182496855028718361680),(86,653834170971648785638762632),(79,320084596314417030898009680),(77,857945686389523430143608080)]),(30,[(70,5431301924108380610169517600)]),(31,[(72,1895997083331084587694087480),(80,176413983076029326580888800),(83,502492389095504361561460200),(65,2032422934857497531636634480),(41,1372941912468167938410251056)]),(32,[(81,1571766549458240937085752160),(94,1722144202064935672425281760),(70,1688453796752861177891367720)]),(38,[(43,111996614313439420030349728),(38,107432269510011068438707056),(93,1210327951660702916926095560)]),(40,[(79,104316367344850270187383440),(94,1525253314039732000348060440),(81,1656950248513751674120982760)]),(41,[(79,658980443364234852674262560),(83,342430885879858878720850320)]),(43,[(83,4672288318082971934181602960),(80,1162035533265115425329937920),(94,520391927412106257318706200)]),(45,[(65,3200281584043416830052960)]),(48,[(80,65802319473043794683958480)]),(50,[(94,1641586637670284167936159200)]),(51,[(65,268386011879725193764710400)]),(65,[(83,2469731015960631521016449200),(79,3272665082931387733575182800)]),(68,[(81,4799496924710743580777389000)]),(70,[(86,1959399114546746964447790825),(82,13358099694654610152515622250),(83,18346767167282124430802388050),(79,39277625861676282127206521000),(80,13040651305417019412607658200),(84,18577272670393366738475106050)]),(71,[(81,1210655813567191323577739925)]),(73,[(94,1802614901981532357539518450)]),(78,[(81,540500531978740309676318800)]),(79,[(80,345013005285436057570057200),(94,16822442537933744627794450400),(81,11891806555698942221646815600)]),(80,[(81,6185839032077606569098713300),(94,9151791209597859623557432800),(83,10473807993230839012040143400)]),(81,[(93,14277318067720242231216582125),(81,6221001663659469089005777200)]),(83,[(94,8425223614741204117943352950)]),(86,[(94,671126027938915724018790955)]),(93,[(94,16574443254284248797342298800)])],[(⟨-3,-2,-16,24,-30,-3,0,-2,5,1,10,12,0⟩,10772078380128775575524800),(⟨-10,12,-28,5,12,-3,-10,-14,11,0,30,14,8⟩,408744330437562630798000),(⟨978,40,-55,16,-43,42,-1000,31,-54,35,19,51,-59⟩,15403657517191398070800),(⟨-4,7,8,-6,5,-5,-6,-10,10,-23,30,6,5⟩,22124064746478858921028400)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_4 : checkLeaf (((((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) cert_4 = true := by decide +kernel
private def cert_5 : LeafCert := ⟨[⟨1689,6,1709739158546720,5,[(86,1),(17,2),(71,10),(83,10)],1,[(81,1)]⟩,⟨1613,12,3223646307271792,5,[(70,10),(86,1),(16,2)],1,[(80,1)]⟩,⟨1625,7,2227260934758544,5,[(17,2),(86,1),(83,10),(70,10)],1,[(81,1)]⟩,⟨3250,8,5594224196843792,1,[(92,1)],1,[(94,1)]⟩,⟨4685,10,1296297992832312,1,[(94,1)],1,[(80,1)]⟩,⟨1113,7,2164958724124648,1,[(85,1)],1,[(81,1)]⟩],[(2,[(94,3539420297414340)]),(11,[(70,4257805094247000)]),(13,[(93,4025527932952800),(77,569981036834640),(83,13596330195475120),(87,161096594156928)]),(14,[(81,3304304174815930),(38,809377087243528),(93,1592810575662990)]),(16,[(81,520294431329100),(94,5165858628149180),(83,2728136420495120)]),(23,[(92,595980713429820)]),(26,[(82,997363046053800)]),(28,[(94,104878914189220)]),(29,[(71,2444220630852200),(68,14506230787309320),(78,1203372947805080),(77,243301820720240)]),(31,[(86,637513606652140),(81,4725246566985280),(92,99258364272040),(77,6373723808442840)]),(32,[(70,2452433256968660)]),(34,[(78,11587621745114720)]),(38,[(86,48120769597060),(81,160261151344030),(83,3923880679354040),(92,4733845170508000),(77,4330849645802360),(84,7650819664408240),(78,519155621978240)]),(43,[(91,9842500233263160),(86,2516188460390008),(92,18220644615374720),(81,6685514225968810),(83,42748057566181120)]),(48,[(71,1570461834700740),(82,452826228284700)]),(50,[(76,8051055865905600)]),(65,[(83,111657417905102600),(86,5917156824063900),(76,8399067816268200)]),(69,[(82,79215345198286400)]),(70,[(92,49356055857116050),(93,167065593416713750),(94,40897620897663300),(84,39797471349964000)]),(71,[(93,568171483204900),(82,83887884627098700)]),(73,[(93,608254551800600)]),(77,[(93,13588539378535650),(80,20160389087783000),(94,24862762521078900)]),(78,[(81,3086990463758300),(90,7736015474443800),(91,17724105093646700),(94,43891481069093100)]),(79,[(91,3428594906974600),(84,23125179715827800)]),(80,[(81,54091107615334925),(91,11619296991482400),(93,14945205952842500)]),(81,[(94,71139339014298975),(86,1848585437110275),(82,14886390980138950),(93,8095958337814475),(81,16103724252168625)]),(82,[(87,1765773466966790),(83,147497744158523300),(92,74425574122553900)]),(83,[(93,34273971394145050)]),(85,[(94,371264458218700)]),(86,[(93,12065285380434065),(86,678074207094774)]),(91,[(94,7461213353153150)]),(92,[(93,1714297453487300)]),(93,[(94,10703055809438450)]),(94,[(94,7461213353153150)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_5 : checkLeaf (((((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1⟩]) cert_5 = true := by decide +kernel
private def cert_6 : LeafCert := ⟨[⟨1113,7,9194286618552,1,[(85,1)],1,[(81,1)]⟩,⟨1177,6,11563439847776,10,[(71,10),(82,10),(83,10),(86,1),(89,2)],1,[(81,1)]⟩,⟨589,12,6010464726936,5,[(16,2),(86,1),(70,10)],1,[(94,1)]⟩,⟨3225,1,20808253981448,5,[(86,1),(70,10),(29,2)],1,[(96,1)]⟩,⟨1613,12,22191913945192,5,[(70,10),(86,1),(16,2)],1,[(80,1)]⟩],[(13,[(83,116416900484260),(96,27728833719800),(95,27886883712200),(94,27886883712200)]),(15,[(31,130788039040)]),(16,[(86,8285216779272)]),(18,[(94,3520246442400),(96,26664805324680)]),(29,[(86,10645000881992),(83,52842911080060),(96,27728833719800),(92,2716602965920)]),(30,[(65,17292109082880),(83,65000878999820),(96,8646054541440)]),(31,[(83,16459953975800),(86,165267796304),(92,803643476480),(72,3604555704160)]),(32,[(83,9186972873440)]),(38,[(84,4517689658560),(70,6776534487840)]),(40,[(96,3651137873680)]),(42,[(71,2128056790240)]),(43,[(85,65394019520),(94,4518880818000),(91,1325604473200)]),(44,[(83,1751789105380)]),(65,[(84,419948479282400),(94,565507470564000),(95,413037464271400)]),(66,[(93,5320141975600)]),(67,[(93,11069491704950)]),(68,[(93,358355668989800)]),(70,[(87,11355454775960),(95,158276531523000),(93,376854939679700),(84,236306456498400)]),(71,[(93,25371079519550),(82,81026798388000),(94,197886201638200),(79,126034855115200)]),(76,[(92,6307525026800)]),(77,[(82,28934025749600)]),(78,[(93,5320141975600)]),(79,[(93,5320141975600),(91,121629030239000),(92,103373340870600),(89,7776095524000)]),(80,[(89,22564359417720),(96,85362847830500)]),(81,[(88,10807072901040),(93,49514395514175),(83,183873234885850),(96,136912947306700),(84,214525094431000),(90,75874755189900),(92,73591920303900)]),(82,[(83,623476694321500),(84,867331092451600),(91,776993278400)]),(83,[(91,16807808679350),(94,51146728342250),(96,253601371416900)]),(84,[(94,50353304809600)]),(86,[(89,1083386996840),(96,6648327612880),(93,51851690377755),(95,2186671977540),(87,1607978221508)]),(92,[(93,9451578402600)]),(93,[(96,54874097639700)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_6 : checkLeaf (((((((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩]) cert_6 = true := by decide +kernel
private def cert_7 : LeafCert := ⟨[⟨589,12,10016515680709929437556,5,[(16,2),(70,10),(86,1)],1,[(94,1)]⟩,⟨5708,0,4337631255262714249088,5,[(46,2),(70,10),(86,1)],1,[(80,1)]⟩,⟨1613,12,61277976028916221317380,5,[(70,10),(86,1),(16,2)],1,[(80,1)]⟩,⟨1625,7,1364578861036709137936,5,[(17,2),(86,1),(83,10),(70,10)],1,[(81,1)]⟩,⟨1113,7,27772262145210442472060,1,[(85,1)],1,[(81,1)]⟩],[(4,[(97,21386517310457164968650)]),(11,[(29,920261452507275684804)]),(13,[(93,76185644607073283766070),(96,9404269843222647842880)]),(14,[(94,13622144447692456612680),(38,12781235674979255074156)]),(15,[(38,2131464805503175228)]),(16,[(43,25160392697799561069860),(95,5655005686522894691000),(29,8218830432047150794640),(31,210966883684569970232)]),(18,[(82,10832183529654890639900)]),(28,[(31,4620486561573298325208)]),(29,[(91,38521562826255734057750),(83,125861659445477733151240),(66,102853464107670376135000),(77,108018215196341574511400),(86,28735486726715112840024),(92,3778248581615925122850),(94,29411762206074547636260)]),(31,[(96,46778249380067939418000),(91,19733294698380211368440),(81,6773858998980636931720),(94,18915497835483312130740),(95,839469902746043634480),(32,531210254075807644632),(43,1348757257126808457376)]),(35,[(96,10202752266755486890600)]),(38,[(70,81710218964583266860260),(95,27497148405475810810970),(77,25049104469402713300220),(71,159834028024866772308320)]),(42,[(82,24867596533943481723840)]),(43,[(94,21894337362099860301920),(86,511575973038050658922),(83,60599259761159980005880)]),(44,[(96,19271862773513322278560)]),(45,[(97,3977574564896817481540),(82,79557723306288615622640),(93,20060173764248988165420)]),(51,[(97,2434557925009120509250),(96,9596591006672778636040)]),(70,[(92,168894744803815949992400),(79,3124679887759480371117600),(96,374729316113311843433000),(80,536927811968049246540200),(94,771342116094743286615800),(93,1401910965241485375086750)]),(71,[(97,853707370292255504729750),(82,335278062611648838490300),(79,315458348344439920906400),(96,380248736439161870945700),(93,403090016648096422911100)]),(76,[(94,128796654347335870450800)]),(77,[(81,204964479560734041449950),(96,32451867944022117842700),(93,75545033307766344249100)]),(78,[(94,132686770358241532061600)]),(79,[(93,69525149905213960357100),(86,167844768118424855666560),(81,137879670220498352974300)]),(80,[(81,227322449243801655915100)]),(81,[(84,516561591442609685474250),(93,167751051211727647350725),(97,97793008329197025760075)]),(82,[(83,167934371189357228426300),(90,409426321351905658442900),(97,35609490232372505530200)]),(83,[(93,209353144837058990523650)]),(86,[(86,3108072156230197679842),(93,145121571775026091553180),(96,21385093015116887180150),(94,56304664991955855730080)]),(91,[(93,77337923681161686767825)]),(93,[(93,17492738951516321085475)]),(94,[(97,409447187409807761997350),(96,140613171608147571680300)]),(95,[(95,45733694376926141835550),(97,554649557363936146439250)]),(97,[(97,36244594280833461368100)])],[(⟨-12,0,-8,11,26,8,9,9,-1,26,-30,-11,0⟩,122682717517904433600),(⟨14,-14,26,-25,1,30,8,8,-3,1,0,-18,-14⟩,215238599306627417000)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_7 : checkLeaf ((((((((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩]) ++ [⟨1,-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1⟩]) cert_7 = true := by decide +kernel
private def cert_8 : LeafCert := ⟨[⟨2358,12,7159666678091360,5,[(80,5),(13,2),(81,5),(86,1),(70,10)],1,[(97,1)]⟩,⟨5460,0,17383261340556406,5,[(83,10),(43,2),(70,10),(86,1)],1,[(81,1),(97,1),(92,1)]⟩,⟨2730,0,44998563994711634,1,[(81,1),(97,1),(92,1)],5,[(83,10),(43,2),(70,10),(86,1)]⟩,⟨1689,6,6147197129684924,10,[(86,1),(68,10),(18,2),(83,10),(97,5)],1,[(81,1)]⟩,⟨589,12,20972026726302698,5,[(16,2),(70,10),(86,1)],1,[(94,1)]⟩,⟨1625,7,4131219307609092,5,[(70,10),(83,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨1177,6,48915625028718776,1,[(96,1)],1,[(81,1)]⟩,⟨5708,0,13609648926692144,5,[(46,2),(70,10),(86,1)],1,[(80,1)]⟩,⟨1613,12,67394220577633002,5,[(70,10),(86,1),(16,2)],1,[(80,1)]⟩,⟨6438,4,21269142318777152,1,[(81,1)],1,[(97,1)]⟩,⟨1233,3,25485818503314596,1,[(97,1),(83,2)],1,[(81,1)]⟩],[(13,[(95,152059585140531640),(31,4146508953052328),(38,14157172101600872),(79,221501637718778960),(96,55240516142948570)]),(19,[(96,31213241331123080)]),(28,[(94,103983750505410790)]),(29,[(88,17270976064154780),(95,30864750243110950),(69,14236837709773500),(66,191204174126684700),(91,112000670589859180),(86,27579870533474972),(68,6189703878295500)]),(30,[(86,3648561342139584),(83,165346403890558980),(76,11220373790752300)]),(31,[(96,6528965247602830),(93,23483695080762480),(92,147174551699600040)]),(32,[(70,267540955065386660),(94,1271188587553980),(32,182424233670660)]),(38,[(96,82028383556468890),(70,27069366156210440)]),(40,[(93,6662358270710100),(97,20015926431830700)]),(42,[(82,16443343742189400)]),(43,[(50,41477193064877972),(83,428126605412430880),(43,14157172101600872),(86,3782054931505146),(51,10077040590546560)]),(47,[(93,3434498020953980)]),(50,[(86,20210041390642122)]),(70,[(94,317568720826787500),(93,2356314051706931450),(85,94110366572750),(96,1278128278415497950),(97,35986019391524300),(79,1105920939665925500)]),(71,[(83,19766884502571100),(93,294234434705996500),(82,898412606123043200)]),(76,[(94,234424744344956700),(79,1006539625677254000),(82,316449559301862800)]),(77,[(82,207707609624149200)]),(78,[(94,62759908814980150)]),(79,[(91,680840688510670500),(97,291584452512502600),(92,346526202251558900),(96,685343367007192700)]),(80,[(97,55235478550988800)]),(81,[(84,410581602902055150),(90,159859807633639425),(88,2510572670576780),(93,648658320531405825),(95,607318529950609375),(92,624326624471665900)]),(82,[(84,1012240275295696700)]),(83,[(94,957372011938599500),(92,224314652594932900)]),(84,[(94,111222430835722350),(97,37033464274045050)]),(85,[(96,90421752488418450)]),(86,[(93,193953148026427330),(97,5784567037515870)]),(87,[(96,4359540052724170)]),(89,[(97,6763096719134060)]),(92,[(95,130319014332297525),(93,222630984296899650)]),(93,[(95,155887663924618775),(96,111522111347030900)]),(94,[(96,130983924340445100)]),(96,[(96,419564635370962425),(97,41887205413331800)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_8 : checkLeaf ((((((((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩]) ++ [⟨-1,1,1,-1,1,1,-1,-1,1,-1,-1,1,1⟩]) cert_8 = true := by decide +kernel
private def cert_9 : LeafCert := ⟨[⟨1177,6,31710653158769538,100,[(13,11),(18,11),(76,57),(82,143),(83,57),(86,3),(89,17),(95,29)],1,[(81,1)]⟩,⟨1613,12,116380032300470964,5,[(70,10),(86,1),(16,2)],1,[(80,1)]⟩,⟨1113,7,47056977549288726,1,[(85,1)],1,[(81,1)]⟩,⟨589,12,30069426752403096,5,[(16,2),(70,10),(86,1)],1,[(94,1)]⟩],[(3,[(95,1356533137459380)]),(11,[(79,41959272216289680)]),(13,[(31,6820444268767464),(94,7985125091985480),(83,434599914473007240)]),(14,[(81,65190488722423620),(38,4735394759496)]),(16,[(81,61745984547150090)]),(17,[(29,41934255806728680)]),(18,[(82,221288819827956180),(30,4292835770595480)]),(19,[(79,2299780458318840),(29,4580113395406632),(81,43907996679792390)]),(26,[(82,30355752665501280)]),(29,[(86,31764583807527432),(95,385408694889458550),(66,249326464576348080),(83,245424475871073240),(46,181308708123398232)]),(30,[(36,163215217660440),(92,5321245307779920),(81,72258108384657810),(47,3332172170524200),(70,192696390133278000)]),(31,[(86,25883548653800448),(95,32556047260852620),(83,36777008873994480)]),(33,[(65,12178734622831320),(82,63981604565473980),(95,34610984130006870)]),(37,[(83,2180372102943440),(82,21784389155585160)]),(38,[(95,87413755120734960),(40,2086403949118320),(86,1966932213698376)]),(40,[(82,117419474292089460),(70,155819500242349200)]),(43,[(87,251322790377516),(91,4326921036687660),(86,1824657562146096),(92,4326921036687660),(95,38451745796787390)]),(44,[(83,13421038019232960),(93,16270093804060020)]),(47,[(82,132354507073398780),(81,37606405290942180),(93,24574572291911880)]),(48,[(76,92150374643457360),(79,2299780458318840)]),(50,[(83,31158437403919760),(86,13050366879561096)]),(51,[(65,48978063464362920)]),(65,[(94,359092313438217000)]),(66,[(93,532340113412448000),(81,425235597035717550),(82,1483754170912481700)]),(68,[(93,788309531295108900)]),(70,[(95,232766065984149600),(93,1023442198025911200)]),(71,[(82,774478697941463100),(83,2289840569447962800),(93,159538077560016900)]),(73,[(93,377637751443112500)]),(75,[(76,548931450273357600)]),(76,[(95,1193575729456222350),(79,261558426318144000)]),(77,[(95,177792080909346300)]),(79,[(91,430866892185283800),(92,298831672360400700),(93,42562651039376100)]),(81,[(90,216663080734665825),(83,1516063122122924350),(84,275778311698733700),(81,306106170871172175)]),(82,[(83,938117247623269500)]),(86,[(93,110680006441798080)]),(87,[(95,9309054035497320)]),(92,[(93,14323208379827550)]),(95,[(95,326808103946337750)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_9 : checkLeaf ((((((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) cert_9 = true := by decide +kernel
private def cert_10 : LeafCert := ⟨[⟨1240,0,9426260888819661833130672,100,[(13,4),(18,4),(70,295),(78,19),(79,19),(82,143),(83,76),(86,9),(89,13),(91,29)],1,[(81,1)]⟩,⟨5448,0,1025320962124473350998506,100,[(17,5),(43,15),(47,10),(50,10),(51,20),(70,150),(78,50),(86,12),(91,37)],5,[(81,5),(70,10),(83,10),(91,5),(86,1),(16,2),(71,10)]⟩,⟨5385,6,5890805509689621891993254,100,[(17,15),(43,15),(50,20),(51,10),(78,50),(79,50),(86,12),(91,38)],5,[(81,5),(70,10),(83,10),(91,5),(86,1),(16,2),(71,10)]⟩,⟨1609,7,24354818393130275805618070,100,[(17,30),(70,100),(73,50),(86,5),(87,3)],5,[(81,5),(70,10),(43,2),(86,1),(91,5),(83,10)]⟩,⟨1681,6,3703914998656995847898018,100,[(17,10),(18,20),(71,100),(73,50),(83,200),(86,5),(87,3)],5,[(81,5),(86,1),(70,10),(43,2),(91,5)]⟩,⟨5444,0,2911679764429497973831672,100,[(43,40),(70,150),(71,50),(81,25),(83,50),(86,10),(87,3)],1,[(91,1),(73,2)]⟩,⟨4932,10,17757909373183236656365988,1,[(90,1)],1,[(91,1)]⟩,⟨4932,0,1565784725315541075655084,1,[(90,1)],50,[(70,150),(71,50),(81,25),(83,50),(86,10),(87,1),(91,50)]⟩,⟨589,7,8840353133397254158859008,20,[(91,5),(16,8),(67,20),(86,1),(43,2),(17,2)],5,[(70,10),(51,2),(81,5),(83,10),(91,5),(86,1)]⟩],[(2,[(91,13113588341029974427431640)]),(13,[(83,53022369361221650191099900),(86,1047505977162851730991742)]),(15,[(79,910446785990094381899720),(81,29964654135950872531854310)]),(16,[(90,115188157798472577608603350),(78,18386086404928928248681120),(85,23388939541286923441479280)]),(17,[(81,13455975285525287309713160)]),(19,[(91,42441426082297543058248560),(87,175369904531283481980658)]),(24,[(78,34734825535895117869514340)]),(25,[(87,868366082147833964090310)]),(26,[(91,55362324498862881492654590),(82,48643313962697939592030620)]),(27,[(87,1401297866437824253010170)]),(28,[(78,28226303384548523666959460),(82,8590896538140259894244440),(87,91805860016582776345826)]),(30,[(86,6251192108578830138022082)]),(31,[(88,1960839530407149325151584),(86,161722668105058372920346)]),(32,[(82,12172474661356956502822980)]),(33,[(91,14658596573171502906094120),(83,30602425511585068319622580)]),(35,[(87,312710331365566442410256)]),(36,[(81,14061257509664505340407690)]),(37,[(82,64353794645051576684569760)]),(38,[(83,6205231280932505055582500),(89,1926524925150839819738660),(87,9466932008899174106422),(91,66864261301706531879404240)]),(41,[(78,7707418110661310303805295),(86,6473483446096234732607312),(83,20015774698907225815312820),(85,2593398937703053603494350)]),(43,[(78,31060430305129038183313900),(80,18289825750491841537650070),(86,18935144693563568927292386),(89,453913744260222913363160)]),(44,[(83,13087026468320270983471760)]),(45,[(82,12612688823859047928942320)]),(49,[(91,8421149307184121563869060)]),(50,[(83,22701237635630538968971740),(79,88561254480122557672873260),(84,21856246049611989769790260),(80,78465768005027840247171380)]),(51,[(85,12314129379243215957668450)]),(53,[(81,56255336528846660998524150)]),(65,[(90,192011422922281128170125900)]),(66,[(80,95209555261622426360909650)]),(67,[(87,703798063929253079056740)]),(70,[(81,217564372726753135205810250),(80,379732238327855171256302450),(85,541733224175676624469251650),(90,255788953233937887204006150)]),(71,[(82,394683359250065415422690000),(79,86659759548968581215898900),(90,425935766318860851817918550),(91,22325030361145873241308100)]),(73,[(79,300985902378338281160865400)]),(74,[(87,4144678373827901708912710)]),(76,[(79,55029666305424059038008000)]),(77,[(78,102594426369436066815770825),(91,195407158962902458636249000),(81,49929581609227105531725700)]),(78,[(79,144047426018607120930667025),(78,93569993643133533802157625)]),(79,[(81,56374095575382547346055600),(83,69800538757105473492395300)]),(81,[(81,18871411202220822244079975),(90,94859227933981709013411500),(83,75697617039436540187381900)]),(82,[(83,337563640009510974130643600)]),(83,[(91,292237843019330967589205700),(90,245206585577069022603457500)]),(91,[(91,3460546441424114563452575)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_10 : checkLeaf ((extra_c0 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,-1,1⟩]) cert_10 = true := by decide +kernel
private def cert_11 : LeafCert := ⟨[⟨233,9,11730337611476087756690895568,5,[(16,2),(17,1),(18,3),(43,4),(51,1),(70,15),(78,5),(79,5),(81,8),(83,5),(90,20)],5,[(70,10),(83,10),(43,2),(90,5),(81,5),(86,1)]⟩,⟨601,12,17492000359046302284104051760,20,[(83,20),(68,10),(17,8),(86,1),(90,5),(15,2),(47,2)],25,[(16,18),(43,10),(50,8),(70,100),(78,50),(81,35),(82,60),(83,10),(86,2),(90,75)]⟩,⟨4884,6,27320594702030947750876696344,40,[(73,10),(83,70),(81,25),(47,4),(86,5),(15,12),(18,10),(43,4),(76,40)],1,[(90,1)]⟩,⟨2645,7,6677783338038793845410173520,15,[(78,30),(46,4),(15,2),(83,20),(16,8),(70,10),(47,4),(90,40),(43,2),(81,15)],25,[(17,6),(43,6),(51,6),(70,10),(72,20),(76,20),(81,25),(86,2),(90,40)]⟩,⟨5460,1,608050343890461956187213792,5,[(70,10),(43,2),(83,10),(86,1)],10,[(16,3),(17,4),(18,1),(43,1),(51,1),(71,17),(78,10),(79,10),(81,12),(83,3),(90,20)]⟩,⟨4716,8,6656933067242407547975936232,20,[(46,16),(17,4),(86,1),(78,40),(70,30),(90,60),(43,6),(18,2),(81,25),(15,2),(47,2)],1,[(90,1)]⟩,⟨4418,0,2326833226604874652622985724,5,[(43,4),(51,2),(83,10),(18,2),(81,5),(65,10),(17,2),(90,10)],10,[(78,5),(71,10),(86,1),(16,5),(90,30),(79,15),(73,35),(43,5),(81,5),(15,2)]⟩,⟨4440,1,14290533995718347066849915340,10,[(72,20),(83,20),(47,4),(86,1),(43,6),(17,2),(90,15)],50,[(16,44),(51,14),(70,20),(71,130),(78,50),(79,50),(81,65),(83,30),(86,6),(90,110)]⟩,⟨4684,0,66029277241406390475464200476,30,[(47,10),(66,30),(81,5),(46,2),(86,1),(13,2),(18,2),(90,10),(43,4),(16,2)],100,[(16,27),(17,13),(43,13),(50,13),(51,13),(71,133),(72,133),(78,67),(81,67),(83,133),(90,200)]⟩,⟨1609,12,10666644173761073740417459740,25,[(16,6),(17,6),(51,6),(70,10),(73,20),(86,2),(90,15)],5,[(81,5),(16,1),(71,5),(90,10),(18,1),(43,2),(15,1),(83,5),(72,5)]⟩,⟨1163,8,18273810937154699256341211264,1,[(90,1)],25,[(90,40),(83,30),(86,1),(17,4),(15,6),(16,4),(81,30),(46,6),(79,50),(18,2),(70,50)]⟩,⟨744,0,5445249917053280277444696792,100,[(16,27),(17,7),(18,47),(43,13),(51,7),(70,367),(78,100),(79,100),(81,117),(83,33),(90,200)],5,[(70,10),(83,10),(43,2),(90,5),(81,5),(86,1)]⟩,⟨4708,0,5670568872436418671506882860,2,[(16,1),(70,4),(79,4),(81,2),(90,2)],1,[(72,2),(90,1)]⟩,⟨4417,1,17265864080573369125606469080,5,[(43,4),(18,2),(51,2),(83,10),(81,5),(90,10),(17,2)],10,[(78,5),(71,10),(86,1),(16,5),(90,30),(79,15),(73,35),(43,5),(81,5),(15,2)]⟩,⟨589,8,13036704791737382451642294660,30,[(16,10),(90,10),(81,5),(67,30),(86,1),(43,4),(18,2),(17,4),(13,2)],100,[(16,27),(18,13),(43,13),(51,27),(70,67),(76,200),(81,67),(82,67),(83,133),(90,200)]⟩,⟨589,7,23440648383457537537853934148,30,[(16,10),(90,10),(81,5),(67,30),(86,1),(43,4),(18,2),(17,4),(13,2)],25,[(17,2),(43,6),(47,4),(51,6),(70,10),(72,20),(81,25),(83,50),(86,2),(90,40)]⟩,⟨5189,8,10871780888404750416658579116,25,[(16,10),(43,10),(46,8),(50,2),(51,6),(71,10),(79,10),(81,5),(83,10),(86,2),(90,45)],5,[(90,20),(18,2),(83,10),(73,20),(43,6),(81,5),(17,2)]⟩,⟨2705,6,8089914177390020009071321364,100,[(16,27),(17,7),(18,47),(43,13),(51,7),(70,167),(78,100),(79,100),(81,117),(83,233),(90,200)],5,[(81,5),(43,2),(86,1),(70,10),(90,5)]⟩,⟨6724,8,4388622259225818908424625944,2,[(16,1),(70,4),(79,4),(81,2),(90,2)],1,[(90,1)]⟩,⟨4436,9,9997539707299498626208441148,25,[(81,5),(86,1),(76,10),(90,15),(83,30),(43,10),(47,4),(18,2),(15,6)],1,[(90,1)]⟩],[(0,[(90,145063265231696636214797852800)]),(2,[(81,92847519965762587317748467675)]),(9,[(90,169320670095018934540260535280)]),(10,[(81,108428930734665853398381623340)]),(12,[(81,37329778955962684292770758505)]),(13,[(77,22437243218379956493290931600),(78,169743533730100846566836846640)]),(14,[(87,988003641188456998770497056),(81,38615025741347255818531140655)]),(15,[(87,5927824382946471733247881456),(79,25070222056705400992361762680)]),(16,[(90,61279072429490560585554654920),(83,192476330981530779915673923680)]),(17,[(85,44096976495346924432993236720)]),(18,[(77,85451542075566384026639523960),(87,5639933871509704619903801500),(90,109186378179836095116477601520)]),(19,[(81,3202185966022041267966035815),(79,189806987915390270746707754840)]),(25,[(90,199778627463145471434640012460),(83,136844101235942325612503533600)]),(26,[(80,161192750355125122721193489040)]),(27,[(79,29439086175445053229441773480),(90,70393150983342135487876933000)]),(28,[(82,3543447454075633618986959220),(83,194443580691401926450494635820),(87,147196704054293613598427650)]),(29,[(78,158867171632950385133593057280)]),(33,[(90,144744125880915685913365934760)]),(34,[(81,65080965526477111750526686000),(82,114051595162406208184228191080),(86,27609923827799196973070607888)]),(35,[(82,39421434366218137083299665520),(83,262986346914856538384438939720)]),(36,[(82,165563627750444556293390465880)]),(38,[(84,101842997060746216870679531080),(81,56717087695528786013711381610)]),(39,[(87,199951019843814419634848012)]),(40,[(82,18350095608394377737361912080)]),(41,[(90,102871116278732841542777064740),(84,118157593549272893031449132720),(78,47345609335169939836717666680)]),(43,[(87,4821187164225790295764196040),(83,241011367809040353262212989720),(80,87429599753147779307918626340),(85,53666668618237080946739971720)]),(44,[(81,33150102271965484523903702935),(83,133147542555829939125093960880)]),(47,[(87,19725960449478542736468984)]),(48,[(79,343442368098812841789360558680)]),(49,[(78,12704669165272643624964165120)]),(50,[(84,85470241302332956159311002680)]),(70,[(79,998230794226868549900485953200),(84,529477553146004389011738676800),(80,1542012291627164856782878178800),(81,1207580070172596987235690485200),(85,874233272463409738785869326100)]),(71,[(82,1333666883988393544175146825600)]),(73,[(80,64256504342736366505407737000)]),(74,[(79,191148424452001354208340207000)]),(77,[(78,720154750860920767645996144000),(90,846429457171408439881332928200),(81,569640675197225392610640169375)]),(78,[(80,172286429414165062759298117700)]),(81,[(83,86539474426091908084112025450)]),(83,[(86,46871408995738094309291203220)]),(90,[(90,525832050381193832094962634350)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_11 : checkLeaf (extra_c0 ++ [⟨-1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) cert_11 = true := by decide +kernel
theorem solve_c0 (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hctx : ∀ v ∈ caseForms 6 7 3 4, 0 ≤ evalV v w) : Sol w := by
  rw [← extra_c0_eq] at hctx
  refine split_lin_pos _ ⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩ ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
  ·
    refine split_lin_pos _ ⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
    ·
      refine split_lin_pos _ ⟨-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩ ⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
      ·
        exact leaf_sound _ cert_0 w hnn hsum hbase hctx check_leaf_0
      ·
        refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
        ·
          refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            refine split_lin_pos _ ⟨1,-1,-1,-1,-1,-1,1,-1,-1,-1,-1,-1,1⟩ ⟨-1,1,1,1,1,1,-1,1,1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
            ·
              exact leaf_sound _ cert_1 w hnn hsum hbase hctx check_leaf_1
            ·
              refine split_lin_pos _ ⟨-1,1,-1,1,1,1,-1,1,-1,1,1,1,-1⟩ ⟨1,-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
              ·
                exact leaf_sound _ cert_2 w hnn hsum hbase hctx check_leaf_2
              ·
                exact leaf_sound _ cert_3 w hnn hsum hbase hctx check_leaf_3
          ·
            exact leaf_sound _ cert_4 w hnn hsum hbase hctx check_leaf_4
        ·
          refine split_lin_pos _ ⟨-1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1⟩ ⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_5 w hnn hsum hbase hctx check_leaf_5
          ·
            refine split_lin_pos _ ⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩ ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
            ·
              refine split_lin_pos _ ⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩ ⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
              ·
                exact leaf_sound _ cert_6 w hnn hsum hbase hctx check_leaf_6
              ·
                refine split_lin_pos _ ⟨1,-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1⟩ ⟨-1,1,1,-1,1,1,-1,-1,1,-1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                ·
                  exact leaf_sound _ cert_7 w hnn hsum hbase hctx check_leaf_7
                ·
                  exact leaf_sound _ cert_8 w hnn hsum hbase hctx check_leaf_8
            ·
              exact leaf_sound _ cert_9 w hnn hsum hbase hctx check_leaf_9
    ·
      exact leaf_sound _ cert_10 w hnn hsum hbase hctx check_leaf_10
  ·
    exact leaf_sound _ cert_11 w hnn hsum hbase hctx check_leaf_11

theorem valid_c1 : ValidOrder1241 6 7 4 3 := valid_base.swap_ca.swap_a
def extra_c1 : List Vec13 := [⟨0,0,0,0,0,0,1,-1,0,0,0,0,0⟩,⟨0,0,0,-1,1,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,-1,0,1,0,0,0,0,0,0⟩,⟨-1,1,1,-1,-1,1,-1,1,1,1,-1,1,1⟩,⟨-9,1,1,1,-9,1,11,1,1,1,-9,1,1⟩,⟨-39,11,11,11,11,11,11,11,11,11,-39,11,11⟩,⟨-1,-1,-1,4,-1,-1,-1,9,-1,-1,-1,-1,-1⟩,⟨-6,4,4,-1,-6,4,-6,4,4,4,-6,4,4⟩]
theorem extra_c1_eq : extra_c1 = caseForms 6 7 4 3 := by rfl
private def cert_12 : LeafCert := ⟨[⟨1113,7,197629523210,1,[(85,1)],1,[(81,1)]⟩,⟨3225,1,18088788368,5,[(70,10),(83,10),(86,1),(29,2)],10,[(81,5),(14,2),(70,20),(77,10),(86,1),(91,10)]⟩,⟨1613,12,3008430544,5,[(16,2),(83,10),(86,1),(70,10)],1,[(80,1)]⟩,⟨1625,7,2150487920,5,[(70,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨2218,0,36177576736,1,[(83,2),(80,1)],4,[(81,1),(86,1),(71,2),(67,2),(70,12),(91,4)]⟩],[(1,[(81,31018815130)]),(2,[(81,5066282790)]),(8,[(81,31466267340)]),(9,[(80,1439448640)]),(10,[(65,10946629680)]),(13,[(86,2688109900),(90,12354042820),(80,12296900840),(85,2688109900)]),(14,[(83,471277039100),(86,16058290206),(84,315702725240)]),(15,[(71,4565019480)]),(19,[(79,1376981760)]),(28,[(79,1376981760),(82,6187420120)]),(29,[(86,45296189106),(91,180887883680)]),(31,[(84,744408370300),(83,266993668760),(80,3517487680)]),(32,[(80,492363480),(82,28235042080)]),(33,[(80,1032757040),(81,309937010)]),(36,[(81,22301048450),(82,10799508720)]),(40,[(86,6626913440),(80,1525120520)]),(41,[(83,25985287160)]),(46,[(65,984726960)]),(50,[(79,1376981760),(70,37180836560)]),(51,[(80,3517487680)]),(60,[(70,84699298600)]),(66,[(80,2319167900)]),(67,[(82,1530663856050)]),(70,[(78,66841766600),(82,7792874133100),(89,984849812240),(81,3077336025500),(91,2533183082500),(85,1915205495000),(84,1884073267300)]),(71,[(79,173795564600),(82,1573541997650)]),(74,[(81,934395830850)]),(76,[(90,18015797800)]),(77,[(84,4255356000),(83,896769300)]),(79,[(81,171404252750),(85,12951590400),(87,1130533740)]),(80,[(90,9007898900),(86,18397434370)]),(81,[(81,190400681775),(91,33614416425),(82,1167572362375),(84,1387549464750),(83,301576292800)]),(82,[(91,144109700700),(86,254089478055)]),(83,[(83,1272166530600),(86,122630889150),(91,2976674427300)]),(84,[(91,2878515271450)]),(86,[(86,33672624069),(91,260211878255)]),(91,[(91,452219709200)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_12 : checkLeaf ((extra_c1 ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) cert_12 = true := by decide +kernel
private def cert_13 : LeafCert := ⟨[⟨2466,12,113204340806968,1,[(80,1)],1,[(93,1)]⟩,⟨1625,7,231861256444976,1,[(93,1)],1,[(81,1)]⟩,⟨2226,0,151205600608362,1,[(80,1)],100,[(16,24),(18,16),(43,16),(51,24),(71,93),(82,13),(83,80),(89,8),(94,93)]⟩,⟨2201,6,23830981328782,1,[(92,1)],1,[(94,1)]⟩,⟨1613,12,235947112453904,1,[(93,1)],1,[(80,1)]⟩,⟨2730,0,33699540164222,100,[(14,13),(17,27),(31,27),(38,13),(71,67),(94,67)],100,[(21,13),(24,27),(43,40),(70,67),(94,67)]⟩,⟨601,7,6528350849514,1,[(93,1)],1,[(94,1)]⟩,⟨4390,6,29439137865304,1,[(81,1)],1,[(92,1)]⟩,⟨6434,7,154041123500968,1,[(81,1)],1,[(93,1)]⟩,⟨2709,6,79143839331684,1,[(92,1)],1,[(94,1)]⟩,⟨5460,0,151337239318158,100,[(21,13),(24,27),(43,40),(70,67),(94,67)],100,[(14,13),(17,27),(31,27),(38,13),(71,67),(94,67)]⟩,⟨5418,6,147086702595722,1,[(94,1)],1,[(92,1)]⟩],[(0,[(83,432682536618000)]),(13,[(90,774603699656240),(89,8067500978888),(93,98029888001690)]),(14,[(14,176748955187208)]),(15,[(43,110119210229380)]),(16,[(38,338054297997016),(78,191033892772200)]),(17,[(70,803927398669950)]),(18,[(90,561623621883440)]),(26,[(82,102434418839460)]),(29,[(92,954350029385340),(87,6665023332380),(82,713626812546110),(83,363267793789860),(43,291940355725876),(71,763738735487910)]),(30,[(70,98868636284170)]),(31,[(94,314370916840550),(31,67021869107700),(77,62101937696400)]),(33,[(82,79854864403730)]),(38,[(80,222080245248370),(83,461579081690040),(43,8588486331900)]),(41,[(77,2561776508200),(91,142317944493470),(87,10045321269826),(90,1114147076291310),(50,1024710603280),(82,896781263249380),(94,579133806051720)]),(43,[(78,227561361273640),(94,1174853478868200),(90,125207320201090),(89,19916140772952),(80,171188937011990)]),(47,[(71,251791871546690)]),(50,[(89,12893195507580),(51,20671497176168)]),(51,[(51,239990568687020),(82,684927959024560)]),(70,[(90,5492065029425400),(80,2340442956480350),(79,183833492938850),(82,4372885263304950)]),(71,[(82,5099292449577000)]),(77,[(83,1269724774158100),(82,256086047098650)]),(78,[(90,2175301615105850)]),(79,[(80,2675625806710800),(90,500324191604950),(83,3755151329758900)]),(80,[(80,1757424135966150),(94,2566068014873925)]),(81,[(82,3879335647685500)]),(82,[(94,680035355933775),(90,3699262027522450),(87,76240469597425)]),(83,[(90,208138434899150),(83,1273399855261300),(94,2541544456392550)]),(90,[(90,417877479139700),(94,2566068014873925)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_13 : checkLeaf (((((extra_c1 ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,-1⟩]) cert_13 = true := by decide +kernel
private def cert_14 : LeafCert := ⟨[⟨5460,1,745045864623570561068174976285640524,5,[(70,10),(86,1),(43,2)],1,[(95,1)]⟩,⟨4394,7,1126374868956452098924148776458337372,20,[(89,2),(41,8),(83,30),(86,1),(78,10),(65,30),(79,10),(95,5)],1,[(93,1)]⟩,⟨2645,7,1647541586166668322051618833863850344,1,[(93,1)],5,[(86,1),(41,2),(83,10),(70,10)]⟩,⟨5418,7,540196129006135524905501249020414036,5,[(86,1),(41,2),(83,10),(70,10)],1,[(93,1)]⟩,⟨1613,12,3681576357063391590763665498795277092,1,[(93,1)],1,[(80,1)]⟩,⟨2709,6,4239031549167559085079012616770360080,1,[(92,1)],5,[(86,1),(41,2),(83,10),(70,10)]⟩,⟨4452,1,1123296993842905053074096203002706980,5,[(95,5),(41,2),(6,2),(43,2)],1,[(92,1)]⟩,⟨1113,7,1149239120979504732196751998395263872,1,[(85,1)],1,[(81,1)]⟩,⟨1625,7,1174027996900335392204937895701248496,1,[(93,1)],1,[(81,1)]⟩,⟨5418,6,5284756809689468643119345194669644300,5,[(86,1),(41,2),(83,10),(70,10)],1,[(92,1)]⟩,⟨6434,7,997118562284611325370699132516689964,1,[(81,1)],1,[(93,1)]⟩,⟨5460,0,1063715360453719949546461459042946364,5,[(70,10),(86,1),(43,2)],1,[(65,2),(83,1),(95,1)]⟩,⟨5708,0,1876892376061481025554589133783863692,5,[(51,1),(65,5),(76,5),(83,5),(90,2),(93,3),(95,2)],1,[(80,1)]⟩,⟨2466,12,3085102608658388858116310418463101540,1,[(80,1)],1,[(93,1)]⟩,⟨2450,0,239740451837683036523002420194650292,1,[(80,1)],100,[(41,40),(50,17),(70,217),(76,50),(83,117),(89,7),(90,75),(93,25),(95,142)]⟩,⟨2730,0,1519513575927958153316600773452049008,1,[(65,2),(83,1),(95,1)],5,[(70,10),(86,1),(43,2)]⟩],[(10,[(90,112102968763825255086434856923538240)]),(13,[(43,2820569515113057791530375876899042808),(93,1900841085251560157080392617253351260),(13,1584542686692947537385265641967194376)]),(14,[(65,10335820440949834995876605650926891900)]),(16,[(29,3914169863522412286890428191074396080)]),(17,[(70,12793923802761145220532546199457217600),(94,2349246721269524840958341920589254780)]),(29,[(38,1370028763715516194756148385210025880),(83,7375459129915696508905957354914948040),(92,11963227093209031061962899737746047005),(93,7164755319747310307828400516639383655),(80,827065961347312454730370882332757300),(65,5383266509861166051878704321190701260),(95,10366396505730581707974577959476200900),(71,32472153935492904065385000845107424590)]),(31,[(92,5492106685904452093415434863014949820),(80,13720877932919720034196896086091248960),(82,7798631655846689916894859195358147080),(65,2676641676319864225528210763141638700),(76,202674078723206830673018537313861640),(72,8322159149314291567655538444877440240)]),(32,[(70,5302759786262794636272681477833022370)]),(38,[(82,28178229339183628511457867991592266040),(71,4083263891938068133391626352339794080),(90,7427559313499719812628758895589308960)]),(41,[(65,13518282850603426446279457305194882480),(41,502737941224224238863813097065336928),(80,170850529874369074294975823088887140),(83,7850298955449850128202729323278349000),(82,20331418817742627169256685635355638280)]),(43,[(86,2186884942037816567440991755147388404),(95,4232542832960838735792873655114195620),(79,17104273311909991319751154023758472800),(80,27714155155849488624718988136330747920),(90,27823250559760732578254945748190152640),(70,25443136771129300176879643769844307200),(65,6333882321356176319209672900770097200)]),(51,[(71,358654511678144066012179864032855360)]),(65,[(94,24769533491297275938952199747939275200),(83,80102195699063622520787904298854830100),(79,51942079768197810626717346019617741400)]),(70,[(71,73517008596062103787019879671243209250),(94,6580301580031627374809425218580583900),(90,42851889169310434578588632032500056200),(93,51310439307641604509356561342678534900),(78,3807596146193086705168320403425589950),(82,109621098608730642210791592305498245200)]),(76,[(82,50507808063097776536608129843058519300)]),(78,[(90,8498406658642187280881530910762852600)]),(79,[(82,18835046091640712648626071151814768300),(80,19942613525060382332888424986597633400)]),(80,[(95,42480533206690435559375507777635691150),(80,6922023588931553522527283420052527550)]),(82,[(93,24275732488375482848110177368183035700),(89,3958709128312037914017846599279300560),(83,25932985129641096055369868076420157400)]),(83,[(95,66403843603844067892066138773600007000),(90,98180180706742439640479926848423629700)]),(86,[(94,2054478062004683403100795432739674340)]),(89,[(94,1923821787007816459777755205823166120)]),(90,[(95,46201838142012844453968988411988917900),(93,275835895560278968287433852650038550)]),(93,[(94,10015877708011241039718228511176012550)])],[(⟨-2,-6,3,-20,-11,-7,-2,-1,2,11,2,30,12⟩,7190661747368680834632768150185400),(⟨0,-1,-13,2,8,-13,0,0,-4,-27,30,-9,10⟩,71212871946359322978331833113324600),(⟨-8,9,30,7,20,7,-8,-8,-10,-7,0,-1,10⟩,72564858393597555191055678973830600),(⟨-6,1,30,-10,23,4,-5,-9,14,-16,-4,3,4⟩,11472620729333417594665778288784200),(⟨-2,-24,15,-17,-14,13,-2,-2,26,4,4,-30,30⟩,6136754927991286863895903425970200),(⟨-1,1,8,17,-5,30,-7,-5,0,15,-16,10,1⟩,11973881789557362782504246525176800),(⟨-1,-3,22,-30,5,-26,0,-1,27,-6,9,30,-10⟩,65789211789192148331336998968922600)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_14 : checkLeaf ((((((extra_c1 ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) cert_14 = true := by decide +kernel
private def cert_15 : LeafCert := ⟨[⟨1613,12,506618605103244661091917384839576960066730220037189666383583270397520558,1,[(93,1)],1,[(80,1)]⟩,⟨5418,7,50480674232983331215973561569094610545169902161138097754249376305817428,5,[(41,2),(83,10),(86,1),(70,10)],1,[(93,1)]⟩,⟨5418,6,273516752637186133704105356756122805851300562518686577706653978263884780,5,[(41,2),(83,10),(86,1),(70,10)],1,[(92,1)]⟩,⟨2709,6,339239222223071653161737280839499652604557678248804955498687376935682050,1,[(92,1)],5,[(41,2),(83,10),(86,1),(70,10)]⟩,⟨5708,0,5286498197702160117240805458310295013345891242445086157750447747386480,5,[(70,15),(76,2),(81,1),(83,10),(86,1),(90,4),(92,1)],1,[(80,1)]⟩,⟨2645,7,48104493202515838628645050449417666511551543889749328193120862999285096,1,[(93,1)],5,[(41,2),(83,10),(86,1),(70,10)]⟩,⟨4390,6,189243983148373106433665033266360010823452594196364130823037813178869512,1,[(81,1)],1,[(92,1)]⟩,⟨1177,6,166278730642209323733461304438933340691483919399116456737841333915667656,1,[(92,1)],1,[(81,1)]⟩,⟨2466,12,324187791357187032234706076034384922391998751776081237222327620936650662,1,[(80,1)],1,[(93,1)]⟩],[(13,[(90,18667387761199227278330718060857446468951258900580718786126145338515040),(94,18364639082094701410046069747068219385945560604011936300853377385410790),(70,1569037621623526424481995654669834294936123882698315910820204290975612940),(79,586962139747543318188968545151868205149504396640305150239709346095715620)]),(16,[(95,16270035955759547676346097717562209967916423426308953413369141606877350)]),(17,[(70,888067988081266670112402694382300147384334762524404530849061506299778160)]),(21,[(82,686637539511142372734809783527354314096723095076427465203114846788949260)]),(29,[(83,1546987310984402690472217405848406330845175431081889239379470065546694080),(92,2092083747851065884898469203630054520223351321274474504982735245970291820),(87,753524712023646380981087638336757059742807269579415519745374607706748),(71,2337783487768126976574266920373190289121475405869250337475951675063253740),(78,31274336040856839989706343886401780335406278576439064710934204117979500)]),(31,[(43,243815866516427539857428228432704774657349100736801833796083012526957172),(82,684524028761052486525289496766624218996899510479270638406162530934424970),(83,261151887067780876469480246049193105987078423611789249359001648797992580),(92,279819984905128705449067948226736443011286528728391163753384540434131100),(65,259580158548885003532245098859090978026047481023329507797641414389635800),(80,441174197337555643654680711274357856018206957426229658565831516164509800)]),(35,[(70,102596913724259870659172986259499840580452914233836118996285625081010500)]),(37,[(71,31463211277179713873464370710675503626296267005766292769933506478880720)]),(38,[(43,33182929051390715101179805258875225308287051951710169626262777312139084),(82,2225198121389295090706347718640451002790109247095052677350147170688907920)]),(41,[(82,1831519681804180993771938560306148877510796967488510730445263274930078060),(65,610341299200874093383739796930336606824900598819895687226540955721081900)]),(43,[(86,177194139880882504771846931901146141340235366119424499116970406457156386),(65,83380872209222905684857078877156100832984525995044003317031912061920080),(90,145722749681892304263034676251520222392426893326121386879987335394024820),(93,445581844560027244746450033954267964370204006480978200580463126160521460),(81,173149583191697669198923844006666331926805604344946632314239450635459910),(80,116142808324872722382363083801895753506389668136907822389468965085116370)]),(44,[(82,155975002143761401610714413213243896689032428145276279556642886448775370)]),(50,[(82,136621798450676985495640758419612971930970758239569447280595870664344920)]),(65,[(79,3165978418195088327499883710227288215077606819367315104185363957737577800)]),(70,[(82,18607814583662361968365073442631939744343733967292020917898024465007924400),(71,5546876066653210741365421263243482797303052537799324848294605781961801100),(79,10915939743298086388876301996804936299276114378635686653066492662010526800),(83,3560198904452781935811346899519110384916296762581054525741222584070599400),(93,2916779897654833386771394173981760179734522939965890290041922987552621575),(95,7532534160588295058257771823482088659132295920997957978320779985783421700),(80,3832554016826980151997536012483714499983174869070153441671487067234780500),(81,3166969483329253307071673196535765429578541113213276963040069287100633725)]),(71,[(81,58259586890208508155243336706222120031738607895646813477874816635330425),(80,1595697606880921622762320421945135248768033126457744626321336998361074900),(93,482538673208377287929477338896694360016163146607244937961526069215628025),(91,1463140413767529653111592453753838926846263595127597172531150375864174750)]),(77,[(95,659701806176109619460688452864660659395972136072520894790813074072682500)]),(78,[(90,1391612697612390565585755028035473267700617631571483270601849158015634350),(95,29749205707355910877957464855471920700149650961187902460745461855082650)]),(79,[(80,1774639954203327446040240937479284676717108204215646191295141417090098750),(82,3516319862834278708148300061145230503085640697230344683865243546266108350),(92,492709374633006949157441681733679281348680963562640308494846392166195500)]),(80,[(95,74252909033614780441627474510005089899546430187979589509890353761092775),(81,174230062560762744154491511599903970401411978083289893554027938340458550)]),(83,[(90,1738556655091537046718751601118292740224904936132050989870188823892134500)]),(86,[(95,160561714490759624190806198629294112884860369512876656686062641214745025)]),(89,[(95,49987771875190778437468776529502695981525938274278851586083399544594810)]),(93,[(94,1491467843792355377013246541395941657220524324703601804986174700688156875),(95,255304067918809121694120027398912843513919851992026449295128134870691275)])],[(⟨-8,26,-7,30,4,13,-8,-8,-19,-18,-3,-18,8⟩,443300474061208660494658780871297439274970330062209850134834990048800),(⟨-5,5,-23,30,-8,5,-5,5,-9,-3,15,-24,14⟩,2404486680916481439312692913918346953985545229392766136781697264964550),(⟨-6,12,21,-4,-1,12,-6,-9,3,1,-30,10,-1⟩,4347422223061173308238870311321172582656779528711082397437694479811500),(⟨-23,29,-16,-8,22,15,-23,14,8,-30,14,21,-9⟩,2525783921229589929527512678410645692399476407149084896750233151176500),(⟨-6,10,-1,10,-8,22,-6,-6,8,4,-30,0,2⟩,1978987215671348815671471471199867840330963784028347707214964900114250),(⟨-1,18,-30,17,-2,9,-1,-1,-4,-5,17,24,-18⟩,2302514257619628571998352618878601617178064486589976023273050072033400),(⟨-9,-4,30,26,-5,24,-9,-9,-8,17,-28,-5,20⟩,517629909743061565255064694547483455027395531005371095723259909459300),(⟨-9,5,22,11,19,30,-9,-11,10,-21,-20,-3,0⟩,507292400706639704427937318042503574351116093980443825720885142758700),(⟨3,0,-15,-13,-9,-30,3,3,20,9,13,22,-11⟩,67051805768095031986439031517734919137878015685237185711011491362700),(⟨10,4,-30,10,-10,-8,10,10,-8,-10,20,-24,-17⟩,152614740690137231722384821743427529886679474730902006389471001637350),(⟨-15,15,27,-18,21,23,-15,-15,21,-30,8,29,0⟩,204688159158294369114067051767644534564711920644046593961560039781200),(⟨-2,-7,11,-13,9,2,-2,-2,11,-5,-4,30,-3⟩,6413859730857304885615414230114806658743666818951910710506127671587450),(⟨-14,17,13,-6,30,12,-14,-14,4,-19,16,-12,15⟩,383647575771207871974801420884646043920610396945960955364959430980900),(⟨2,-1,-3,30,2,15,2,-6,-12,-13,-9,-24,8⟩,2970489453594609902316068608669063110526066282678772567765855988845300),(⟨-20,21,-6,30,-30,12,-20,10,5,25,-5,-3,13⟩,1916163975789515800786359875181589741525735718798711599013296770917750),(⟨-9,-8,9,22,-5,30,-9,-9,6,2,-23,20,17⟩,1553398388127812899470325294305767345550822053989675469679571031563750),(⟨-2,7,-21,1,-30,-7,-2,18,1,22,-5,22,-13⟩,1115313813941983392966074551975807583472454234801017943017278925362050),(⟨16,-30,9,-14,-8,-24,16,16,-12,23,-24,7,-11⟩,2712639911165677679414568280305729670337741351830295168783719813017150),(⟨-4,13,-6,1,23,12,-4,-2,-5,-30,13,21,-14⟩,399795451976605586201703041058149381449420743802858485921722110515900)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_15 : checkLeaf ((((((extra_c1 ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩]) cert_15 = true := by decide +kernel
private def cert_16 : LeafCert := ⟨[⟨1113,7,66382660242314128933771674828920,1,[(85,1)],1,[(81,1)]⟩,⟨1613,12,68225445089756450455452660533520,5,[(16,2),(83,10),(86,1),(70,10)],1,[(80,1)]⟩,⟨2709,6,39967045940742142657816455643040,1,[(92,1)],5,[(83,10),(41,2),(86,1),(70,10)]⟩,⟨6434,6,2177604313756264484780547937120,1,[(81,1)],1,[(92,1)]⟩,⟨5418,6,12134319785828220506952955971880,5,[(83,10),(41,2),(86,1),(70,10)],1,[(92,1)]⟩],[(10,[(93,7221221486113045237414770108300),(81,4641205393102505119716845977432)]),(13,[(81,62004639889015240830002519052156),(70,164536727161184398493075542746400),(43,3115375455330857870583146950400),(29,6655296645274028114005374672240),(13,6967264089669619588052549677000),(88,1053192348818567706241743885600)]),(14,[(81,39592793730308506561924599567088)]),(15,[(79,5915412716921561858533593066800)]),(16,[(90,27965482167936854917600661611600),(29,8251234412636328424376911587200)]),(17,[(31,1941594013069301140501866436320),(79,14552834853491551543488467890800),(83,243290931238093125947734813340400)]),(18,[(81,77595332235341704419267070496010)]),(19,[(70,103071545848541375303658719986000),(79,1457242143913326541350654513200)]),(21,[(43,7358085754066090608510331812400)]),(29,[(77,60392596538252921550568891549600),(71,208628103814449040550780344546800),(43,5402090332655865131139195205360),(92,380519361597289926625638049099600),(78,27512087644614463710466906363200)]),(30,[(51,479354540161690367337105637440),(87,19482317354205749591926502880)]),(31,[(72,39875920409363103848496404542800),(41,31205061547365061455360001312640),(76,69247678659182129029565758150000),(84,60625712359416893608600887604800),(65,97987763331163192754216211979600),(80,26752014342260122894478003909600)]),(32,[(70,324616290158734186898078756409600),(81,16594437382946008743960359915326),(93,62110136635256775377178681314850)]),(37,[(93,28333638101125632483786735077400)]),(38,[(83,31295865445805770523081033599600)]),(40,[(79,264096886096205051976984427200)]),(41,[(82,40750469679011971003928225389200)]),(43,[(86,3911015250614543475301326544240),(80,12123865521993934051473840649600),(81,78315414859260826538938882210754)]),(50,[(79,26182658105001625333018783074400)]),(51,[(92,6513369770660488416937902489000),(86,6360124479385416847957719519920),(65,60308448239577189503657639030800)]),(65,[(80,111052429459592029051906444969000),(79,73017186908840409441329681524000)]),(66,[(93,128217017756931296990279342472750)]),(67,[(81,100933767016743417345730096624670)]),(70,[(91,180416012385887786942711884636000),(79,1581497560788729100285980187530000),(80,79956177982740209006893545728000),(82,918147704537771233123501725988000)]),(73,[(93,174960410546709768510477904203250)]),(77,[(90,10418057948589842671680525896000),(83,82995783028044325170303291088000)]),(78,[(93,67287859215273658111386025701750),(81,4652759447584420281540258690040)]),(79,[(83,56237592294346938001897912544000),(93,318323724091068747096812480376500),(81,239938736404624228777043598214590)]),(80,[(87,5674546976423864108155290430700),(90,26852680121821883431552546719000),(81,139348295832587372067822717060960)]),(81,[(92,629896043027943589205059395109280),(84,376104571359617917718542486444830),(81,331767743469739261943635550462555)]),(83,[(90,97121532920694170822144451833000),(91,157662435583152367263814268649000),(92,288165452675997620246167107536000),(93,540111392734503252501389008880500),(83,120857126765018998982936287004000)]),(84,[(93,671429367981495453733181980007750)]),(90,[(92,15318345069734761261727138340500),(93,45916516981975138133045680839750)]),(92,[(93,225982130525998126863299035318125)]),(93,[(93,125604280507351753121021215813500)])],[(⟨-12,16,4,-1,6,-19,-12,-5,-3,-17,30,8,17⟩,75951469175784523896796903000),(⟨-2,3,0,-2,-9,-30,-2,18,0,22,-7,-3,5⟩,76021823788580570155313911000),(⟨0,4,-3,24,-5,22,0,-1,-30,2,-16,1,7⟩,30593008563611199054876325000),(⟨-7,3,-4,5,9,11,-7,-17,-2,-25,30,12,17⟩,170372126462056128643395934000)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_16 : checkLeaf ((((extra_c1 ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) cert_16 = true := by decide +kernel
private def cert_17 : LeafCert := ⟨[⟨1113,7,471357627848608,1,[(85,1)],1,[(81,1)]⟩,⟨1613,12,304189276118844,5,[(83,10),(86,1),(70,10),(16,2)],1,[(80,1)]⟩,⟨1625,7,5940499830248,5,[(70,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨1689,6,151789668405900,5,[(71,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨3225,1,425209064190212,5,[(83,10),(86,1),(29,2),(70,10)],1,[(94,1)]⟩,⟨4684,0,143233584549088,25,[(83,20),(86,1),(13,2),(46,4),(66,20),(47,6)],1,[(93,1)]⟩],[(8,[(94,70100585731940),(81,326838907938740)]),(13,[(90,242217138579220),(87,15332615823044),(94,560046652618180),(93,127915636236450),(86,57203494406316),(81,589155964457920)]),(18,[(83,2478778234095640)]),(19,[(81,177391825044680)]),(23,[(93,87429286966520)]),(25,[(81,652625601462730)]),(29,[(86,83100404189820),(81,443813610134030)]),(30,[(94,315073619175060)]),(31,[(91,51108179935500),(86,56898060033580),(83,270801572703600)]),(35,[(83,367271871580100)]),(38,[(83,1018010834713720),(84,312078359244880)]),(39,[(94,70100585731940)]),(40,[(82,254291663260840)]),(43,[(84,135043217273840),(83,608549581744540),(93,63193322407270),(91,51108179935500),(92,268272351389875),(89,46475467738360)]),(44,[(83,503608520636420)]),(65,[(85,2626876881854400),(82,2952614613194600)]),(66,[(82,1427618642699800),(92,1108368577481825)]),(67,[(81,4354839897525150),(92,3261399443141050)]),(68,[(83,382316439568400),(94,750536251958400)]),(70,[(91,752259322173300),(93,14492767874506200),(85,1656699413062500),(90,16421532002650700),(92,13236849526668125),(82,10221203106570800)]),(71,[(84,9936590681259400),(82,6416922010521000)]),(72,[(82,2765929145244800)]),(76,[(90,3510978066352700)]),(77,[(93,641369059088350)]),(78,[(92,466999518393475)]),(79,[(81,899861575492950),(83,3547203715613400),(92,1108368577481825),(94,1224865167215600)]),(80,[(94,14385277605900),(90,913317313895125)]),(81,[(81,4066893902146400),(92,1771603089737075),(82,3397419966868750)]),(82,[(86,1339084801967040)]),(83,[(92,9931931164047950)]),(86,[(90,1034507251270720),(93,749212438581675),(87,19516757649980),(92,1213936053986450),(94,190110582721550)]),(88,[(93,129564056844625)]),(89,[(93,119875343901345)]),(90,[(91,162701223526000)]),(91,[(92,904180637671425)]),(93,[(93,948248087582375)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_17 : checkLeaf (((((extra_c1 ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩]) cert_17 = true := by decide +kernel
private def cert_18 : LeafCert := ⟨[⟨4932,0,18797525865392221420,2,[(81,1),(78,2),(90,1),(70,2)],1,[(91,1)]⟩,⟨5708,0,50290463047101114278,5,[(70,10),(83,10),(46,2),(86,1)],1,[(80,1)]⟩,⟨589,12,90643645280005964770,40,[(17,10),(13,6),(66,30),(86,1),(81,5),(83,30),(16,4),(18,2)],1,[(93,1)]⟩,⟨1613,12,262612956163238457920,5,[(16,2),(86,1),(83,10),(70,10)],1,[(80,1)]⟩,⟨1113,7,62264428120556957536,1,[(85,1)],1,[(81,1)]⟩,⟨1625,7,149860900786126371848,5,[(70,10),(17,2),(86,1)],1,[(81,1)]⟩],[(2,[(95,108232161872882471540)]),(9,[(95,450455212906880312220)]),(10,[(93,427068769907782892250)]),(13,[(93,800086809778802159080),(90,1085061174702593280690)]),(14,[(82,393864087632214086100),(38,27412031585695876588)]),(15,[(38,40424039046601052004)]),(16,[(31,11823283550691062456),(29,51499136492797684576)]),(20,[(93,179889962595072334830),(95,170239445260781274710)]),(27,[(29,1744038985290675356)]),(28,[(95,71697767142761406230)]),(29,[(86,111484005971654227178),(93,256137051504062672050),(71,763436369438545514500),(37,18058847560910327688),(77,12046812859684498560),(46,142592901793774699732)]),(30,[(70,864993163648541553320)]),(31,[(86,106740326268944832518),(91,43459029057867304080)]),(32,[(43,1007703884768183388),(82,424292192036054976160)]),(35,[(83,161239313391166802300)]),(37,[(38,11376210493392983804)]),(38,[(73,1018423282198870455140),(95,137626259591696163110),(83,1939865785374251036640)]),(43,[(86,74431366956841197830)]),(45,[(82,50004187877822718540),(94,55466847661653126910)]),(47,[(71,132590481505779315220)]),(48,[(93,72851827572995275190),(94,256955319601863112480),(79,240449182472476119860),(95,207278762981924831500),(70,328833899517248909740)]),(50,[(79,76788551957010642520),(89,8309651283470000504)]),(51,[(83,571986955441126382800),(51,19203736222869337820)]),(66,[(82,5075236501476400270100),(92,2108054213556317211400)]),(68,[(83,20541887919605781000)]),(70,[(95,2449630953043478855050),(93,1315873569670395915450),(91,505750454205232857250)]),(71,[(82,3080716290738277578100),(92,205877200365093896650)]),(73,[(92,2892301502637647427650)]),(74,[(95,384002067520413240450),(92,1185244154210385049400),(79,3488586490332003203400)]),(76,[(91,148909304522140583950),(79,1713208616064203351900)]),(77,[(95,145356398719755824850),(92,372767426970409703750),(90,35658409160874510950)]),(78,[(95,623145708888861463150),(92,279342236322282623300),(90,5192632350090780950),(94,456709319641189948500),(82,719901472161476375800)]),(79,[(89,59961646199697580880),(92,218308866664631906750),(87,33181962444397088270)]),(81,[(95,1636511079229198460300),(92,43895859107164845425),(82,3849470576724432198200),(83,2178323204098040251000),(94,744344798910582622025),(90,1264360567370596352900)]),(83,[(90,1209759209113072210900),(92,2287973118339408616700),(85,199598666533951529650),(91,1653727324790298372400),(89,588656405014360089060)]),(87,[(94,46436479551793932270)]),(91,[(92,53791594021412566300)]),(92,[(94,268839714321127208275)]),(93,[(93,84493041089651519125),(95,1400381133398717347800)]),(94,[(94,121180648006928463300)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_18 : checkLeaf ((((((extra_c1 ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩]) ++ [⟨1,-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1⟩]) cert_18 = true := by decide +kernel
private def cert_19 : LeafCert := ⟨[⟨589,12,318693237239940,40,[(17,10),(13,6),(66,30),(86,1),(81,5),(83,30),(16,4),(18,2)],1,[(93,1)]⟩,⟨2730,0,159637995323532,1,[(91,1),(95,1),(81,1)],5,[(70,10),(86,1),(43,2)]⟩,⟨6438,4,142248349089192,1,[(81,1)],1,[(95,1)]⟩,⟨1625,7,118547989713888,5,[(70,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨5708,0,88911145383504,5,[(46,2),(70,10),(83,10),(86,1)],1,[(80,1)]⟩,⟨1177,6,314921188363692,1,[(94,1)],1,[(81,1)]⟩,⟨1613,12,198271017213636,5,[(16,2),(83,10),(86,1),(70,10)],1,[(80,1)]⟩,⟨5460,0,95984203720836,5,[(70,10),(86,1),(43,2)],1,[(91,1),(95,1),(81,1)]⟩],[(13,[(93,524601948294780),(82,1342066032681960),(90,1092911755221780),(92,654238586219820)]),(15,[(29,188167210296360)]),(24,[(94,364977581280890)]),(27,[(94,86526321390570)]),(29,[(91,221048108418120),(66,1560300924126240),(89,7331682022824),(69,156406375348320),(95,667467818107140),(94,146864680175010),(88,121392214091520),(84,455381379455520)]),(30,[(88,52204151280744)]),(31,[(86,88576409967540),(91,797953065685320),(84,3159253590960),(83,162219703066920)]),(32,[(93,109334507677500)]),(38,[(83,672488696700120)]),(40,[(82,538731746037360),(95,158086147694640)]),(42,[(94,3096002064960)]),(43,[(90,71687666148840),(86,120800183342916),(51,30685295679816),(50,132827945152680),(93,599008583377920),(82,375886365583320),(76,656250774557640)]),(44,[(94,26299515902210),(92,6828360218880)]),(45,[(94,125068924431410)]),(48,[(79,637737962548680)]),(49,[(94,18232841275040)]),(50,[(94,510993274726680),(79,454572242605200),(70,313441631993280)]),(65,[(84,1309197914806200)]),(67,[(93,65572109757000)]),(68,[(92,4558968120498000)]),(70,[(93,6258882976047750),(76,4170280520678400),(92,1450760324154000)]),(71,[(94,370290381802600),(82,5681034757729200)]),(74,[(92,645911217806700),(79,6178801842328200)]),(76,[(93,923371679387550)]),(79,[(82,8941953284964600),(89,464213666621340),(92,540417418214400),(90,1005132869215950),(95,209490819175500)]),(80,[(82,3897094055201100),(95,1355279449997400)]),(81,[(84,6491430291216000),(91,2995709949643200),(82,1438939555778100),(83,5403077149540500),(92,3796665215029050),(95,348213354646050),(90,4756001595913800),(93,3193102253801475)]),(82,[(84,564566249394600)]),(83,[(95,2557354413187200),(86,324977240380260),(92,8312852288630700),(90,455631003448800)]),(86,[(93,439616757417960)]),(88,[(93,195367673471820)]),(89,[(92,162418538744640)]),(90,[(92,41443420414500)]),(91,[(93,203109790812900),(92,1193613079599000),(94,1734211380683225)]),(92,[(94,429646372186475)]),(94,[(95,2190721546561525),(94,295628606983900)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_19 : checkLeaf ((((((extra_c1 ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩]) ++ [⟨-1,1,1,-1,1,1,-1,-1,1,-1,-1,1,1⟩]) cert_19 = true := by decide +kernel
private def cert_20 : LeafCert := ⟨[⟨4932,0,3175900044358272,2,[(81,1),(78,2),(90,1),(70,2)],1,[(91,1)]⟩,⟨1613,12,67946276249608848,5,[(16,2),(70,10),(86,1),(83,10)],1,[(80,1)]⟩,⟨1113,7,102544850847959184,1,[(85,1)],1,[(81,1)]⟩,⟨1689,6,44447255388940516,5,[(71,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨3250,8,124758281249993664,1,[(91,1)],1,[(93,1)]⟩],[(0,[(81,17298115786611860)]),(13,[(81,48764744553075260),(90,56186449045520360),(87,2553097793006558),(80,31232809650848960)]),(16,[(80,147150954610148860),(83,16456690513288900),(86,3335955128815764),(93,130880683999645650)]),(17,[(83,368243368389290380)]),(20,[(93,22937836340450500)]),(21,[(82,186727487807613480)]),(27,[(79,93668267596099280),(43,15553936564845112)]),(30,[(91,30954633576258280)]),(31,[(93,14972415161905320),(86,1222376269942128),(82,188351723049298620)]),(32,[(81,24427612994738040)]),(33,[(92,1183301264691350)]),(35,[(82,11173425658454220)]),(37,[(82,53618699996547420)]),(38,[(80,120997732778051920),(91,77788767374307920),(84,362304391200164280),(93,122657978786251650)]),(40,[(81,48861686153469080)]),(43,[(84,394832271120994560),(74,93586512405386840),(89,42157760230291832),(91,100794108564629340),(81,179058245220854430)]),(48,[(92,968385119947770)]),(49,[(71,128121426874950040)]),(50,[(84,14573063408367520),(91,14065946155800280),(72,183709427060216400)]),(51,[(93,146618747137121840),(84,80364602097383520)]),(66,[(92,9683851199477700)]),(70,[(85,379408697762920000),(90,1017988789611613400),(91,306760914633379500),(79,1131409578464578000),(80,2930268012936534200),(93,563826716257871850)]),(71,[(87,9633339386721610),(82,3231859308706128800)]),(73,[(92,15600357522934450),(93,1440260980751250)]),(74,[(92,482764956851164050)]),(77,[(90,1125276449856132700),(80,1610328563114216400),(83,2898540983347443000),(93,489585998423061400),(82,256173744234223900)]),(78,[(81,388370084620973050),(90,4731126603156800),(80,238901795593405000),(87,20983411198139040)]),(79,[(81,151922038724445150),(92,4841925599738850)]),(80,[(86,54929525039930240),(81,1170132849765085650)]),(81,[(93,1373456691337141775),(81,404665377724044025),(83,513311769565826050),(86,17791149544451195),(82,1274236775913825650)]),(82,[(91,1224453156586524550),(86,216797439468853180)]),(83,[(83,800634679271905100),(90,21942331596107300),(92,922670822981205550)]),(86,[(93,58783202492356930),(92,64581988889016585)]),(91,[(92,274816755538143875)]),(92,[(92,2958253161728375)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_20 : checkLeaf ((((extra_c1 ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1⟩]) cert_20 = true := by decide +kernel
private def cert_21 : LeafCert := ⟨[⟨2645,7,2904969891826,5,[(92,5),(29,2),(16,2),(1,2)],250,[(41,100),(65,250),(82,250),(83,350),(86,5),(87,3),(89,30),(92,125)]⟩,⟨4390,6,90294800470212,1,[(81,1)],1,[(91,1)]⟩,⟨5418,7,192436910236948,250,[(41,100),(65,250),(82,250),(83,350),(86,5),(87,3),(89,30),(92,125)],5,[(92,5),(29,2),(16,2),(1,2)]⟩,⟨2226,0,116661202876295,1,[(80,1)],1,[(92,1)]⟩,⟨5418,6,20617496035695,250,[(41,100),(65,250),(82,250),(83,350),(86,5),(87,3),(89,30),(92,125)],1,[(91,1)]⟩,⟨5460,1,62985106146642,1,[(92,1)],5,[(31,2),(92,5),(0,2),(18,2)]⟩,⟨4932,0,47166884920625,1,[(92,1)],1,[(90,1)]⟩,⟨6434,7,84726419641326,1,[(81,1)],20,[(92,10),(16,4),(13,2),(86,1),(65,20),(89,2),(83,10),(18,2),(91,5)]⟩,⟨589,12,59739108330006,100,[(13,17),(16,23),(17,6),(18,11),(65,57),(83,114),(86,3),(92,29)],1,[(90,1)]⟩,⟨597,12,153895836497186,20,[(16,8),(21,2),(25,4),(86,1),(92,10)],1,[(90,1)]⟩,⟨2709,6,113542235287943,1,[(91,1)],250,[(41,100),(65,250),(82,250),(83,350),(86,5),(87,3),(89,30),(92,125)]⟩,⟨3225,1,221391325383816,1,[(91,1)],1,[(92,1)]⟩,⟨1613,12,148119021422098,250,[(16,100),(65,250),(82,250),(83,350),(86,5),(87,3),(89,30),(92,125)],1,[(80,1)]⟩],[(0,[(89,74073568773752)]),(13,[(89,64795785372310),(87,8042200748051),(38,21039895174756),(92,21492695534695)]),(14,[(76,184621262010600),(40,35136589145254)]),(16,[(91,507965492659195),(16,467803833216),(79,407058006089050),(89,1735160992378),(83,469410702016040),(29,10814123217010),(80,108331785198025)]),(17,[(83,606122206306900),(79,15291139470140)]),(18,[(83,764444353386070)]),(23,[(89,7232711508804)]),(29,[(88,3131216776),(87,18079492117996),(91,793549337838940),(92,227815899745870)]),(31,[(92,206742852981815),(43,8191275077436),(82,135241653807230),(80,556623735228185),(81,46596439844565),(65,446768359896180)]),(38,[(80,148282776491695),(83,967927063766130),(92,181832848760945),(87,2904655475623),(91,240881848267175)]),(40,[(83,275886356160240),(82,15291139470140)]),(41,[(86,44094592732696),(92,447981358120055),(84,819120710801750),(48,26705965491948),(83,1862941770441910),(81,248459735918390),(82,382579293699090),(79,56864608233260)]),(43,[(81,362907366556200),(89,82666597617762),(92,619459725312380),(43,23952828135773),(90,162282460527810),(80,214189170831940)]),(47,[(71,17752259636320)]),(48,[(71,13813257048420)]),(50,[(83,109626271177720),(82,426290075473090),(51,254440420911462)]),(51,[(51,22317612478787),(82,510717065201690)]),(70,[(82,1080786969267900)]),(71,[(79,2200516662607550)]),(79,[(83,4582567661663400)]),(83,[(86,32459978166360)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_21 : checkLeaf (((extra_c1 ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,1,-1,-1,-1,-1,-1,1,-1,-1,-1,-1,-1⟩]) cert_21 = true := by decide +kernel
private def cert_22 : LeafCert := ⟨[⟨665,1,134991231981822061438281382,1,[(91,1)],50,[(17,6),(41,30),(43,4),(51,12),(70,50),(79,20),(81,30),(83,40),(90,10),(94,20),(95,40),(96,55)]⟩,⟨1609,12,276611064081046710206446410,1,[(94,1)],1,[(90,1),(81,1),(96,1)]⟩,⟨6406,6,41220860333599875655576684,1,[(81,1)],1,[(95,1)]⟩,⟨6728,0,2691827393378561044381618,10,[(47,2),(65,10),(79,10),(81,5),(83,10),(94,5),(96,5)],1,[(90,1),(81,1),(96,1)]⟩,⟨6434,6,240965638145687237217645992,1,[(81,1)],1,[(91,1)]⟩,⟨581,12,1161386461415808170142885642,1,[(94,1)],1,[(90,1)]⟩,⟨4898,6,829942608498237577306088168,1,[(81,1)],1,[(91,1)]⟩,⟨4258,0,695689533580377650422258,5,[(93,5),(41,6),(47,2),(96,10),(18,2)],2,[(70,2),(94,2),(78,2),(90,1),(81,1)]⟩,⟨2729,1,189355088312667355130463470,1,[(95,1)],5,[(70,10),(86,1),(43,2)]⟩,⟨2709,6,116627750348106982928259590,1,[(91,1)],1000,[(41,400),(50,133),(51,33),(79,500),(83,1167),(89,67),(90,250),(93,333),(94,250),(95,83)]⟩,⟨2645,7,211285052460824788641209394,1,[(94,1)],1000,[(41,400),(50,133),(51,33),(79,500),(83,1167),(89,67),(90,250),(93,333),(94,250),(95,83)]⟩,⟨4390,7,335720734133201214386033462,1,[(81,1)],1,[(94,1)]⟩,⟨1625,7,729875059797322867018306688,1,[(94,1)],1,[(81,1)]⟩,⟨4394,6,1016424145811668994578351266,100,[(41,40),(76,62),(83,123),(86,3),(89,3),(90,31),(94,31)],1,[(91,1)]⟩,⟨1426,0,52912478408871416768118684,1,[(90,1)],10,[(47,4),(95,10),(81,5),(41,6),(83,10),(96,10),(94,5),(70,10)]⟩,⟨593,12,118601440005099104846089340,1,[(94,1)],1,[(96,1),(81,1),(83,2),(90,1)]⟩,⟨5444,1,909690742641360420322915274,25,[(41,2),(43,6),(50,2),(51,6),(81,5),(83,10),(93,5),(94,5),(95,5),(96,10)],1,[(95,1)]⟩,⟨4432,1,295864937783144441930367464,5,[(70,10),(43,2),(86,1)],1,[(95,1)]⟩,⟨4712,0,178137761325282098866473324,5,[(17,1),(41,3),(47,2),(70,5),(95,5),(96,3)],1,[(96,1),(90,1),(81,1)]⟩],[(13,[(88,70066506219024787407281176),(90,1383397264754070128909964130),(86,247484459797000265571943368)]),(14,[(86,564964222612809819330612070)]),(15,[(93,379491499496228273546725070),(96,2993264126170623956196979440)]),(17,[(92,4502778342414506492970187700),(86,130051501038318635362090248),(94,2113974344741040687407167030),(95,4002178784845888418170477320)]),(18,[(91,355043696235589785602345030),(96,2480637116980277902343408560)]),(19,[(93,9083352516138014541333340)]),(25,[(91,596748718108436376141304660)]),(27,[(96,2279342358053940978214898130)]),(29,[(93,2699024157970517889718358160),(87,1054000196273974589178338)]),(30,[(87,24004166926888790420905410),(92,1253178587964663545236310830)]),(32,[(90,89010477391048317170827340),(96,1861018489423699611997805160)]),(36,[(96,401106574409757091062812100)]),(37,[(90,825106443611451722030757600)]),(38,[(91,1964262616293030994000799100),(95,2057203445880094192841916250)]),(40,[(93,1535904320186658152077990410),(92,584334734575900319745619490),(90,449952190539381149982118670),(87,34591271851854603019852944)]),(46,[(83,2822090552587213422394150700),(96,812763834946822525606253020)]),(47,[(91,110255007197027894828390890)]),(49,[(83,215145928088355790270886860)]),(50,[(90,1948849483699243675958691640),(83,2223776828120773508694193940),(96,3541348659650774318173624760)]),(51,[(91,475774849778683019934756340),(93,1713389192935116420518005770)]),(65,[(85,2450201881894982597898002500)]),(70,[(85,8597334731448900221441111300)]),(71,[(92,792125275055171858076190350),(91,712888254876740026676840600)]),(76,[(93,20050458202828851133302091000)]),(77,[(93,6874664999709917962370436150)]),(79,[(96,13251987086855104818143391450),(85,746950108300644368368604050)]),(80,[(92,1147034998169857424083553475)]),(81,[(88,1522776985133361017190772380),(92,7724068854061896544229668425),(84,9270040143895549217613308950),(93,635087089387926352955150725),(95,4140039859486354651439987450),(90,3986411128141576026029217850)]),(83,[(93,8061165411478257107989254150),(94,2461739863208136328446677250)]),(85,[(96,1427364373295986489787453050)]),(86,[(86,87483626709281233163823497)]),(87,[(90,78143586722400138463183050)]),(89,[(89,86913413996349470749165944)]),(90,[(90,3832826241134737761145676875),(92,3058174037926630588398392000),(93,9029616238795800733645458975)]),(91,[(96,10884902705645152084599371125)]),(92,[(92,244686243285020394327521575),(95,803468127662847869782167975)]),(94,[(94,805378740674242633001446675)]),(95,[(95,537689966227759291131392100)]),(96,[(96,2548937814510676751876670000)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_22 : checkLeaf (((((((extra_c1 ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,1,1,1,1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,-1,1,-1,-1,1,1,-1,-1,1⟩]) cert_22 = true := by decide +kernel
private def cert_23 : LeafCert := ⟨[⟨6434,7,949945721547733358,1,[(81,1)],1,[(94,1)]⟩,⟨597,12,1614394112905297944,1,[(94,1)],1,[(90,1)]⟩,⟨3225,1,5007223812140376978,1,[(91,1)],10,[(97,5),(41,4),(95,5),(79,10),(43,2),(70,10),(16,4)]⟩,⟨1613,12,2379137154032743972,1,[(94,1)],1,[(80,1)]⟩,⟨5418,7,1843024910510051878,1000,[(41,400),(43,92),(50,123),(76,462),(83,1385),(86,15),(89,123),(93,231),(95,308),(97,231)],1,[(94,1)]⟩,⟨4390,6,1325532079396339428,1,[(81,1)],1,[(91,1)]⟩,⟨5444,1,1243014220138608234,50,[(43,20),(51,10),(87,1),(93,25)],1,[(95,1)]⟩,⟨589,12,704189977547861418,1,[(94,1)],1,[(90,1)]⟩,⟨1625,7,919662321415582826,1,[(94,1)],1,[(81,1)]⟩,⟨3226,0,140940994443019450,1,[(90,1)],10,[(97,5),(41,4),(95,5),(79,10),(43,2),(70,10),(16,4)]⟩,⟨2709,6,565605212682081774,1,[(91,1)],1000,[(41,400),(43,92),(50,123),(76,462),(83,1385),(86,15),(89,123),(93,231),(95,308),(97,231)]⟩,⟨2730,0,943138819218943158,1,[(93,1)],10,[(21,2),(13,2),(93,5),(79,10),(43,4),(97,5),(50,2)]⟩,⟨5418,6,1314323214241718882,1000,[(41,400),(43,92),(50,123),(76,462),(83,1385),(86,15),(89,123),(93,231),(95,308),(97,231)],1,[(91,1)]⟩,⟨4932,0,1033213274973637110,100,[(16,27),(41,13),(43,27),(46,13),(79,67),(97,67)],1,[(90,1)]⟩,⟨2466,12,1202876613541884142,1,[(80,1)],1,[(94,1)]⟩,⟨2645,7,1745386073480980214,1,[(94,1)],1000,[(41,400),(43,92),(50,123),(76,462),(83,1385),(86,15),(89,123),(93,231),(95,308),(97,231)]⟩],[(13,[(96,271823681400082000),(95,673653260356206880),(94,4416553135732374220),(90,1547704021315816250),(13,1049679518496701564)]),(14,[(70,3423597191535564520)]),(15,[(70,1802225391474315440)]),(16,[(29,416480359896953532),(95,8476045291700578400),(97,5392138076955176650),(94,6445999111177748440),(30,943616531251794532)]),(17,[(83,10395683784813719280),(79,3471246627925938400)]),(22,[(79,748530251243354660)]),(29,[(90,9414625295581290870),(94,1432754631189404510),(91,4934880439138470370)]),(30,[(95,1893520457308972250),(97,420011688476930020)]),(31,[(91,2992057398481710080),(81,2625350112999214650),(97,9244367236324025060),(95,1046396344841510530),(93,3782760389741473010)]),(35,[(79,1786822585873935580)]),(38,[(91,39463036711085500),(38,865399344958412936),(81,3576951479512678440)]),(40,[(79,1786822585873935580)]),(41,[(93,13585423867525430280),(88,941198371995636716),(49,2470934747590732732),(90,7542373356387135350),(96,7456706062165707700)]),(42,[(70,357538047886444860)]),(43,[(79,3961619607698021560),(90,2996360507930044180),(97,359499742582132150),(88,774606905532420840),(43,823478946414987628),(81,7334482178227189740)]),(46,[(70,9932907640186644600)]),(48,[(92,2049520286547518470),(82,3785014804070241500)]),(51,[(97,2859437790786378800),(51,1197562548136979492)]),(70,[(71,25249562396900266200),(93,8307742557546471550)]),(79,[(92,22305869279489648400),(95,20582338529687564600),(87,299537677179670790),(96,7005499429316011700)]),(80,[(81,5969735917472823200)]),(81,[(97,3932413465969293000)]),(83,[(95,2597970396786237150),(92,57948046927094637550),(96,13320120750700663450),(85,1741839455508755250)]),(87,[(92,197198482500450740)]),(89,[(92,4901930464319704320),(89,344472277218798214)]),(91,[(92,759285626809748425)]),(92,[(97,2702008637735093550),(93,5454862706395020525)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_23 : checkLeaf ((((((((extra_c1 ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,1,1,1,1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,1,-1,1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,-1,-1,-1,1⟩]) cert_23 = true := by decide +kernel
private def cert_24 : LeafCert := ⟨[⟨589,12,591665654744599650293563275373486,1,[(94,1)],1,[(90,1)]⟩,⟨2466,12,3813819885475366608928979269110846,1,[(80,1)],1,[(94,1)]⟩,⟨4390,6,1684544101914889772676988451359884,1,[(81,1)],1,[(91,1)]⟩,⟨2730,0,1152622482872384951364067676939112,1,[(93,1)],5,[(70,10),(86,1),(43,2)]⟩,⟨1625,7,3099174395221799848894311963615592,1,[(94,1)],1,[(81,1)]⟩,⟨1613,12,4390376236284558783652954901384548,1,[(94,1)],1,[(80,1)]⟩,⟨2645,7,456373075705725879429041854033752,1,[(94,1)],1000,[(41,400),(50,133),(51,33),(79,500),(83,1167),(89,67),(90,250),(93,333),(94,250),(95,83)]⟩,⟨5418,7,759353120039398398452012285078070,1000,[(41,400),(50,133),(51,33),(79,500),(83,1167),(89,67),(90,250),(93,333),(94,250),(95,83)],1,[(94,1)]⟩,⟨5460,0,199703174109328303702730433404640,5,[(70,10),(86,1),(43,2)],1,[(93,1)]⟩,⟨5418,6,2115521927811526698795908021214718,1000,[(41,400),(50,133),(51,33),(79,500),(83,1167),(89,67),(90,250),(93,333),(94,250),(95,83)],1,[(91,1)]⟩,⟨6402,6,932194926715061657617833697978,1,[(81,1)],1,[(95,1)]⟩,⟨2709,6,3227928657016237662333041423156342,1,[(91,1)],1000,[(41,400),(50,133),(51,33),(79,500),(83,1167),(89,67),(90,250),(93,333),(94,250),(95,83)]⟩,⟨597,12,473147059049676820972723418722916,1,[(94,1)],1,[(90,1)]⟩,⟨5460,1,2410947048004997284686439436750108,5,[(70,10),(86,1),(43,2)],1,[(95,1)]⟩],[(11,[(92,26783438163336791603067696477130)]),(13,[(43,1908736141521548655476694927734120),(70,20356978026423659262294521668274060),(65,6480764216795771298032196233865540)]),(15,[(71,124960739569408398044401581880360)]),(16,[(29,942028945089882898957015371126960)]),(17,[(83,1166940115598856759178115229713300)]),(19,[(79,240691435467634405238361154599400)]),(21,[(90,15008250052781833403085383066940280)]),(24,[(70,2918831031603275015149152528936540)]),(29,[(43,7385751505920511310692467672991000),(81,516361151547038475116556474692230),(38,8162053332763426887251615780280780),(95,4505459208903259708918639760161290),(90,6744235009269840284312274482546200),(93,18246870415187600671804715605217980),(51,223243270903022868568151073818192),(70,8674673545781605153838540634762140),(94,1455401570097887078977790655303160)]),(30,[(43,4093912719409265770449357886417716),(90,8212546803360692603645801059328100)]),(31,[(91,3863079368769152982465949747245380),(81,2726818492724487634258001287650410),(65,26251966216625290178380748053497540),(82,30674933115498815984700542282654780),(76,1967007609115385196911387336863760)]),(38,[(71,8284076737743574183461951717718000),(38,585668979143845150385976983314144),(82,1706016756372985303028764809036420),(95,819100141755846514285013211308450)]),(40,[(41,1100246836112890795770568995127036)]),(41,[(82,8674854919949519763103585537378940),(83,8911024181043938067625684298612280),(79,5076383790141436766703373364698080),(70,1163176781019856268587520009864640),(95,2815052605652779355540425308465650),(93,12767588447700195346497402197239560),(90,4897371436008201836380669809313000),(41,1810945759454745703538685638792320)]),(43,[(81,12031940714941770091147636481728250),(76,4035523312698709188877123935222180),(95,4966004590157958624677106711476850)]),(47,[(71,8961305882323675238887092929788700),(97,947815198844585280341200896177040)]),(50,[(70,9118820246293141995055584963034340)]),(51,[(70,9776893786778533494437024703594160)]),(65,[(92,357199080203594638505671764176650)]),(70,[(81,13795379425573133600406454820773100),(79,79695958982023023961711596871484400),(97,27820429687236261352029321110773100),(95,8126867550801390496997263485852750)]),(71,[(95,23770269688966901324701754683404750)]),(76,[(90,66122267303695803903211629918212500),(82,59392827336790571887057993201571100),(97,11114343823345194224424717922948950)]),(79,[(92,29004909570725903578916096248249350),(83,17794135094497205352138716903704400),(97,14745745658400002536611133836222700)]),(82,[(94,42261773705583454549949508433966100)]),(86,[(97,8396750892408576309276423578183720)]),(89,[(92,1088736432084409005194277568635080),(97,4657461861046669202578296483866740)]),(90,[(95,7959038666368899694979822614677525)]),(94,[(97,3381171995088148594724887071341575)])],[(⟨-1,8,-10,25,1,4,-1,-1,-11,-6,-2,-30,5⟩,32938709886421139268991842835300),(⟨-3,-6,30,1,12,23,-4,-4,5,2,-29,21,0⟩,64098550844880171763789397632900),(⟨18,-20,26,-21,-22,-26,18,-20,-8,9,-23,-30,22⟩,27828580789467353221255713754200),(⟨120,-14,-15,102,150,-18,11,9,-105,-54,28,36,-143⟩,1961691970691385470266070057700),(⟨10,8,-9,-3,0,6,-30,7,12,-5,4,8,0⟩,118083271240115178589770553382900),(⟨-5,-10,20,-22,30,-12,1,1,23,-26,18,-15,5⟩,49780966600722164502659238951900)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_24 : checkLeaf ((((((((extra_c1 ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,1,1,1,1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,1,-1,1,1,-1,-1,1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,1,1,1,-1⟩]) cert_24 = true := by decide +kernel
private def cert_25 : LeafCert := ⟨[⟨2709,6,15033295652006409742512829817310120246,1,[(91,1)],1000,[(41,400),(50,92),(51,62),(79,462),(83,1231),(86,15),(89,62),(90,231),(93,385),(94,231)]⟩,⟨1113,7,7930142017952128169577306282036353404,1,[(85,1)],1,[(81,1)]⟩,⟨4390,6,10499872478072700300370963612964574004,1,[(81,1)],1,[(91,1)]⟩,⟨1613,12,25663047546108370473283818088259896308,1,[(94,1)],1,[(80,1)]⟩,⟨2466,12,17344847599155418337768901619871303256,1,[(80,1)],1,[(94,1)]⟩,⟨2645,7,8180859913140148454871599579359002660,1,[(94,1)],1000,[(41,400),(50,92),(51,62),(79,462),(83,1231),(86,15),(89,62),(90,231),(93,385),(94,231)]⟩,⟨1625,7,1242403452149332755534881212886131346,1,[(94,1)],1,[(81,1)]⟩,⟨5418,6,10476819146647289334183600843952870896,1000,[(41,400),(50,92),(51,62),(79,462),(83,1231),(86,15),(89,62),(90,231),(93,385),(94,231)],1,[(91,1)]⟩,⟨2730,0,5228176721142664766305325956165942506,1,[(93,1)],5,[(70,10),(86,1),(43,2)]⟩,⟨5460,0,6990872938981712760256140350346503798,5,[(70,10),(86,1),(43,2)],1,[(93,1)]⟩],[(3,[(90,1383631363721674702855929647293156130)]),(13,[(81,7094228673092065576561403959050848730),(94,8061303747505365212978977068942433500),(93,11278548123283378218129706917023938760),(43,5177709955764183245577140589768827460),(13,254018339364148322961601015541973876),(30,2232977422977780646825873980609996296),(79,17737024484530279950654404940730248180),(90,728139089675456147385719924823911500)]),(14,[(17,2145992489073189660253167235731590148)]),(16,[(95,16694744169523962230299651778244668370),(79,37414330794084084642288882775599469020)]),(17,[(70,29689805288162789713935280168289023400),(71,24993738031820735096982761542980547240),(83,15579737965732041951884202598530814800)]),(18,[(79,5678242699382395568404498586505778780)]),(21,[(70,15933750242247733006147177926078837240),(83,69271555873937973139994577240933429520)]),(29,[(94,34367138897062220306336980985814047590),(51,21588197454799395526038200381511592124),(43,11635269792404775211756944330072513628),(71,195967551522532888822281997811907729720),(91,27816755060985172360612695063242735250)]),(31,[(86,3319189745950211256574917387247507972),(93,73345228955950079614800631781030208570),(82,52117431450124093042212636463334447940),(90,24225631077130937188110298079159402040)]),(33,[(70,1960502761092281080460308853023213800)]),(35,[(82,3148927628788538341547269840116222620)]),(37,[(79,8650666098162260266497131515316352120)]),(38,[(38,1449742690032634552739338674295309708),(82,120019954544966131793877626568183886260)]),(40,[(82,30463329130176582986306496459314650760)]),(41,[(95,47218425841190080451135720822561580330),(43,11266618238399275914689849786974947348),(41,10175043468385002922117197744207569212),(79,36833731519366262602788541427974738920),(93,58607797700192817038267632631849872100),(82,19663286835720438450821730393201630440),(83,34970770320668025023023499682442127040),(90,12851129275533469076678947103345267200),(70,224444960745051846347436223740980140)]),(43,[(79,81076205493716646676952200688934592080),(81,15763329636866932117929864187687501590),(93,59614228694598669239280879327069620430)]),(50,[(79,32445623327044580532933348058409326780)]),(51,[(95,65757149886558976236485701806803211570),(90,1235372802336060977939014049352760980)]),(70,[(86,3624275378852991003820675996911289690),(93,62403436910736730825003261336936120750),(82,258410807644227813710237668894523693200)]),(71,[(79,154997545031422483513932047124473834800),(95,179087372768643556638294336228722948950)]),(73,[(95,28294382948269161251926976106555690850)]),(77,[(95,37167234279939011322606172117448379150)]),(79,[(87,1409465673218418504451003061732314430),(93,218534398245052153024816113909110610050),(90,188558262156173911926500651034950270900)]),(81,[(82,109593334049852938544642455347930157600),(95,4755870009434269670225293510157029375)]),(82,[(94,124364175369479938932590612180608252600),(93,107760719590168431793486882619376431200)]),(83,[(95,23876098386820775185569346057742598400)]),(90,[(93,178869733513877950924786844627868289375),(95,85672283103512259942249264453654156525),(90,903209879966568393007336819525211875)]),(93,[(95,152737637374782893516914223247621349800)])],[(⟨-18,-6,16,-29,14,-2,8,7,25,11,-13,30,-11⟩,142450456851501560860148271906027700),(⟨-15,6,-26,7,-3,21,-30,25,7,1,10,24,6⟩,171834605624486772402011512641828300),(⟨12,-6,6,-17,3,-19,-3,-3,19,-12,9,30,-6⟩,178003672648165708277984074984064800),(⟨-30,-14,6,17,-11,14,8,6,7,23,5,-8,25⟩,157491166309379831768623484025525500),(⟨-7,3,30,1,21,22,-8,-8,18,-14,-24,-1,3⟩,72934159196635763631871430903395400),(⟨-7,-5,18,-19,-16,4,6,6,-4,27,-30,25,-5⟩,343686522234983394584447083793247300),(⟨-4,-10,4,-9,22,-3,4,-2,11,-14,30,-14,6⟩,387310099059615090211528326503119700)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_25 : checkLeaf ((((((extra_c1 ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,1,1,1,1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩]) cert_25 = true := by decide +kernel
private def cert_26 : LeafCert := ⟨[⟨2730,0,868860167787942,1,[(93,1)],5,[(70,10),(86,1),(43,2)]⟩,⟨1113,7,9627968079027962,1,[(85,1)],1,[(81,1)]⟩,⟨3474,0,112587902735400,1,[(90,1)],5,[(93,5),(83,5),(79,10),(13,1),(70,5),(41,2),(17,1),(16,1)]⟩,⟨6434,6,536346992832930,1,[(81,1)],1,[(91,1)]⟩,⟨5460,0,1165545638308376,5,[(70,10),(86,1),(43,2)],1,[(93,1)]⟩,⟨1613,12,7715862966025388,1000,[(16,308),(17,92),(43,92),(51,154),(83,1231),(86,62),(89,62),(93,615)],1,[(80,1)]⟩,⟨2709,6,5307258569538594,1,[(91,1)],30,[(41,12),(43,2),(90,5),(93,15),(86,2),(47,2),(51,4),(83,40),(89,2)]⟩,⟨5418,6,491164935057736,30,[(41,12),(43,2),(90,5),(93,15),(86,2),(47,2),(51,4),(83,40),(89,2)],1,[(91,1)]⟩],[(10,[(94,4695739208589620)]),(13,[(15,4572994681952),(88,731806724762364)]),(17,[(83,34571854749795080),(93,328544438621340)]),(18,[(94,20610784854004590)]),(29,[(81,25390164785631780),(91,33228985965785460),(87,150206671350272),(43,209922602635488),(93,3201049258615040),(71,50332260602099780)]),(31,[(45,40743497790752),(90,3195108984048490),(89,4790814653112432),(93,6682019087149950),(86,245111598703704)]),(33,[(81,4230427070274795),(70,684674710300400)]),(35,[(81,7731966286409305)]),(38,[(83,14759942165391280),(93,2687132911476860)]),(40,[(81,10500225443666985),(94,5338183667154550),(83,1472950427333840)]),(41,[(93,1974062944768660),(90,2003448635902880)]),(43,[(79,1148744000763760),(94,3273375006000540),(81,11451104860490650),(89,264780848552108),(51,1074930849422816)]),(45,[(70,2858627813973600)]),(47,[(83,7675857188206340)]),(50,[(81,7375698353974420),(87,323370783461738),(94,7783413387806500),(90,501941533178960),(50,50156530785160)]),(51,[(76,3102611116129540),(51,304728822318304),(90,5248356075292220)]),(61,[(79,5629395136770000)]),(68,[(94,41051217740130450)]),(70,[(75,113564754698778200),(76,32541486760850900),(92,14894243654752800),(93,445361713880150),(85,2467030482133750),(89,4731792781087780),(84,197786107546729600)]),(75,[(94,58401275380321300),(79,4115152754069600)]),(77,[(79,315697032240800)]),(78,[(94,19208282606153500)]),(79,[(92,2825404698135600),(94,20657707700017800),(81,30596444678718325),(87,1081201254955530),(83,4732212904029200),(89,1892885161611680)]),(80,[(81,5300402876051575)]),(81,[(92,15330516326326575),(82,99908516287233750),(93,61433047203228600),(81,15435172144069400),(83,32819637549038725)]),(83,[(93,72371792636361650),(90,2191718088536250)]),(93,[(94,48644199594035250)]),(94,[(94,4321631899724600)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_26 : checkLeaf (((((extra_c1 ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,1,1,1,1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) cert_26 = true := by decide +kernel
private def cert_27 : LeafCert := ⟨[⟨1613,12,13043288085202475385621811668,1,[(94,1)],1,[(80,1)]⟩,⟨1113,7,2035869731264533897201369590,1,[(85,1)],1,[(81,1)]⟩,⟨1625,7,508133808318642346481087718,1,[(94,1)],1,[(81,1)]⟩,⟨2709,6,4930019161856449538683014990,1,[(91,1)],5,[(41,2),(86,1),(70,10),(83,10)]⟩,⟨5418,6,6645942267825691442724816672,5,[(41,2),(86,1),(70,10),(83,10)],1,[(91,1)]⟩,⟨597,12,247391615835208482553532322,1,[(94,1)],1,[(90,1)]⟩,⟨2645,7,4503789455329442971012724118,1,[(94,1)],5,[(41,2),(86,1),(70,10),(83,10)]⟩,⟨2466,12,7247113132804841958447612942,1,[(80,1)],1,[(94,1)]⟩,⟨5418,7,1848965180936935554166515102,5,[(41,2),(86,1),(70,10),(83,10)],1,[(94,1)]⟩],[(13,[(90,12093947276091746889940450650),(91,6345926543379407558880332025),(81,20822247437286328170728592780),(13,4571689707933126870162063708),(94,11099196336332004311906593335),(70,22269308187018388945571337510),(29,3797351291502449214816792060),(79,29891461696833737948191909920)]),(16,[(93,3532594553965625967690129270),(29,1190175433661962336706944776)]),(18,[(79,18308451556114912491190645160),(65,13438944758568523934250536760)]),(21,[(70,299816919776543569349044320),(82,46009054748638115933563377990)]),(29,[(71,70927457460100398996450140700),(43,1101720339408712676620813920),(91,11008943367770593590233136030),(94,14957810258146738567920294300),(81,7970743001570679883525333590),(83,32081156942791731514254712260)]),(30,[(70,14252207034285966875342412690),(43,6044072982973061397685249896)]),(31,[(94,1558825972077250918695292290),(80,9517205428868061303950183310),(93,2206395509017876386198278760),(91,28170083958414220990095192090),(90,26502938968672813155636759030),(81,6455261302189573192320850470)]),(35,[(83,52604145274358538722110500)]),(37,[(79,1484320833850870374421119470)]),(38,[(71,21273350259623091180942100410),(82,40313376208574128733826974400)]),(40,[(79,12407464931127230755658584810),(82,12799734553145875417795583460)]),(41,[(65,48920435335040628158643169980),(70,24008999654724011259639668280),(83,15684761033267475165570846900),(82,9601250620535969396826420270)]),(43,[(86,1130633961093195876381296106)]),(45,[(90,36928896091435409807054610)]),(46,[(71,38567706810630841800312256170)]),(65,[(86,7945345674160014841363534590),(79,51546343057723413651742308350),(89,12333020010369041061927267840),(83,75335156296753574275047504000)]),(66,[(79,44323591587149387751099938200)]),(70,[(80,69302235253396751675658655650),(93,121742740409435881865239072500),(71,136196895571950885965893522800),(81,88110730277857788186489406650)]),(71,[(79,7895586090951515004966644850)]),(76,[(90,195929838165102596626359524400),(77,26423140531858024727046104100),(79,128109233084907270035074103150)]),(77,[(93,87747342621650601071047727400)]),(79,[(91,7198750304772990869358860875),(90,47130562346057105329202663750),(92,24402804262201514477289061600),(86,4413043299726342926123091045),(81,61558856662602938345077282750)]),(80,[(82,86720441928050377301151580875),(81,12612017104797012282982437525)]),(81,[(93,17459166297054185220944756925),(81,45123713900437300325958009825),(82,138585495875249458408538611350)]),(82,[(86,2364932146983135199167140685)]),(86,[(90,9110541260210919309012206610),(93,13235038684618137166045470465)]),(87,[(93,969342249305994292477967805)]),(89,[(90,1883818485257420058259543290)]),(90,[(90,34070790395930910287298989850)]),(93,[(94,12090868045197034948198311825)])],[(⟨-11,5,30,-14,29,15,-6,-6,1,-12,-10,-13,5⟩,83209116329314950281661000),(⟨-2,11,3,-4,3,-23,-5,-5,-15,-15,30,-5,11⟩,62706232563524839162039500),(⟨3,-10,17,-23,4,-18,0,0,24,8,10,30,-10⟩,97801512288656682386365200),(⟨-1,6,-7,5,7,-20,-1,-1,-2,-4,30,-20,6⟩,8570428233590280295382400),(⟨-6,16,-19,30,-25,13,-6,-6,-3,9,-13,-20,16⟩,7569407124980498036133000)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_27 : checkLeaf (((((extra_c1 ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,1,1,1,1,-1,1,1,1,1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) cert_27 = true := by decide +kernel
private def cert_28 : LeafCert := ⟨[⟨597,12,8155167379022594480,5,[(70,10),(16,2),(86,1)],1,[(90,1)]⟩,⟨1625,7,22201367054501882544,5,[(70,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨1113,7,447083969212392705688,1,[(85,1)],1,[(81,1)]⟩,⟨4684,0,19624751894377254768,10,[(13,2),(46,1),(47,2),(65,7),(70,3),(79,7),(81,3),(83,10),(91,3)],1,[(90,1)]⟩,⟨2709,6,346877908186840320664,1,[(91,1)],5,[(41,2),(86,1),(70,10),(83,10)]⟩,⟨5418,6,33042384468800397680,5,[(41,2),(86,1),(70,10),(83,10)],1,[(91,1)]⟩,⟨1613,12,507685077601063791000,5,[(83,10),(70,10),(86,1),(16,2)],1,[(80,1)]⟩],[(9,[(94,541092081799788451680),(81,246446968392301383030)]),(13,[(81,551601338982183522270),(93,390913382855464931880)]),(16,[(29,179500753763907488)]),(17,[(93,75626089900869817320),(83,1902929875765197283840)]),(18,[(81,354112116581852423750)]),(19,[(29,3693070736265400864)]),(21,[(88,46425635726460336368)]),(29,[(91,1529349134756587857680),(71,3320343235601245659520),(92,2588651921473396240)]),(30,[(70,837389542571735559120),(81,246641050577612068990)]),(31,[(90,231945518123498512960),(84,669135808239698454160),(86,76147717288602388176),(73,69993157781547389840),(45,151246047717496864)]),(33,[(81,515178762646092906710)]),(38,[(83,1020341046563282515280),(91,182253273547248684000)]),(39,[(70,662765086165573233040)]),(40,[(90,209717017558397503440),(81,287844689770991348780),(93,1892232856548711600),(83,566578508078430244320)]),(43,[(76,720544601010303268320),(89,37811231592511205488),(90,710934287469814185800)]),(47,[(94,611315874413150419480)]),(48,[(76,127710828127906258400),(90,63855414063953129200)]),(49,[(76,479308498361690500800)]),(50,[(86,7124037513777255280),(88,9108531719728261774),(94,63180658782118857320),(89,8676693178509325170)]),(51,[(76,80881863739834826240)]),(65,[(87,40017672238181898480)]),(66,[(94,1472975446029717192200)]),(70,[(90,430994364748936047400),(84,1927198639171970832800),(85,6025783214588618538200),(82,4329163583765215298400),(93,101836101412723761600)]),(71,[(81,6052530633856679529700)]),(72,[(93,8515876484509202600)]),(74,[(94,2603453546233119333600)]),(75,[(79,568332740254692811200)]),(76,[(90,2056254966906434573400)]),(77,[(93,945287798234355400)]),(78,[(94,1048480363458120047400)]),(79,[(81,2600446026991724132450),(89,312960304854970715360),(91,415190574824228825600),(83,415204637660976099200)]),(81,[(92,345558390845138943975),(83,185199496525954221100),(81,2239544299483007524625),(91,1772352435107668895800)]),(83,[(86,176120312834990421480),(90,649352082474248978000),(83,407758368951129724000),(94,1869406810213419653000)]),(84,[(94,2582991889053616356800)]),(86,[(87,7569738817977453128)]),(87,[(90,47503448236122560000),(93,33040205593416732480)]),(90,[(93,328131057568760017000),(90,1198593803076813603900),(94,130078487932034650800)]),(91,[(93,1122561264888275494700),(94,236533463592293596300)]),(94,[(94,729612793129869976800)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_28 : checkLeaf (((((extra_c1 ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,1,1,1,1,-1,1,1,1,1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) cert_28 = true := by decide +kernel
private def cert_29 : LeafCert := ⟨[⟨4684,0,847024887600,15,[(47,2),(86,1),(90,10),(46,8),(83,20),(13,2)],1,[(90,1)]⟩,⟨1613,12,3193043346000,5,[(83,10),(86,1),(70,10),(16,2)],1,[(80,1)]⟩,⟨1625,7,305498986800,5,[(17,2),(86,1),(70,10)],1,[(81,1)]⟩,⟨1113,7,1945218038400,1,[(85,1)],1,[(81,1)]⟩,⟨597,12,69472072800,5,[(16,2),(70,10),(86,1)],1,[(90,1)]⟩],[(2,[(29,4508370736)]),(13,[(13,51658720800),(70,5878406160000),(81,3847408955212),(82,6409857157780),(38,80160084000)]),(14,[(29,76529627696)]),(15,[(91,436427124000),(79,102003232320),(29,284067931664)]),(16,[(29,1605778963328)]),(17,[(79,714242304560)]),(18,[(82,5464083597980),(81,2247451244000)]),(19,[(79,102003232320)]),(26,[(82,1795311001200)]),(28,[(90,925525708775)]),(29,[(83,16733898461440),(37,109497082064),(86,987929525164),(71,5090217890040),(46,1456829109968),(68,10794603244520)]),(30,[(76,3138973380560),(81,2234046585628),(70,10006053752960),(44,98041221904),(48,125639164336),(83,9243068143720),(73,863947572000)]),(31,[(86,1002891717600),(90,1955398816050)]),(32,[(90,844057435725)]),(35,[(82,1013695160200)]),(37,[(81,564095702660)]),(38,[(79,149705267440),(90,3751285598700)]),(39,[(81,620223351212)]),(40,[(82,826129891220)]),(43,[(86,599419294800),(90,740985866000)]),(46,[(82,6023901168420),(81,4530632980128)]),(50,[(86,403472422800)]),(51,[(65,490206109520)]),(53,[(76,9429475961200)]),(65,[(79,1199964722400),(91,1995761633000)]),(66,[(91,16512977304000),(90,8264001189625)]),(67,[(91,21119955465000)]),(68,[(82,28394276395100)]),(70,[(79,68481280519600),(91,27917233699000)]),(71,[(82,36800226980100),(81,16713611029260)]),(73,[(91,16245777024000)]),(76,[(87,22323531820),(90,20917891770900),(79,27179298028400)]),(77,[(82,4845905549900),(91,2182135620000)]),(78,[(81,5921595269360),(90,1851777571625)]),(79,[(86,3485538368040),(81,2473916417620),(83,54364845027000)]),(81,[(91,1672529442820),(82,27189364178540),(81,11396834165000),(84,12127954933300)]),(83,[(83,74905145160000),(91,39337819000000),(86,1527494934000),(90,546049736250)]),(86,[(91,1925697573500)]),(87,[(90,209688314125)]),(90,[(90,11343404138625)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_29 : checkLeaf ((extra_c1 ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) cert_29 = true := by decide +kernel
theorem solve_c1 (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hctx : ∀ v ∈ caseForms 6 7 4 3, 0 ≤ evalV v w) : Sol w := by
  rw [← extra_c1_eq] at hctx
  refine split_lin_pos _ ⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩ ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
  ·
    refine split_lin_pos _ ⟨-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩ ⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
    ·
      exact leaf_sound _ cert_12 w hnn hsum hbase hctx check_leaf_12
    ·
      refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
      ·
        refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
        ·
          refine split_lin_pos _ ⟨1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,-1⟩ ⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_13 w hnn hsum hbase hctx check_leaf_13
          ·
            refine split_lin_pos _ ⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
            ·
              exact leaf_sound _ cert_14 w hnn hsum hbase hctx check_leaf_14
            ·
              exact leaf_sound _ cert_15 w hnn hsum hbase hctx check_leaf_15
        ·
          exact leaf_sound _ cert_16 w hnn hsum hbase hctx check_leaf_16
      ·
        refine split_lin_pos _ ⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩ ⟨-1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
        ·
          refine split_lin_pos _ ⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩ ⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_17 w hnn hsum hbase hctx check_leaf_17
          ·
            refine split_lin_pos _ ⟨1,-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1⟩ ⟨-1,1,1,-1,1,1,-1,-1,1,-1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
            ·
              exact leaf_sound _ cert_18 w hnn hsum hbase hctx check_leaf_18
            ·
              exact leaf_sound _ cert_19 w hnn hsum hbase hctx check_leaf_19
        ·
          exact leaf_sound _ cert_20 w hnn hsum hbase hctx check_leaf_20
  ·
    refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
    ·
      refine split_lin_pos _ ⟨1,1,-1,-1,-1,-1,-1,1,-1,-1,-1,-1,-1⟩ ⟨-1,-1,1,1,1,1,1,-1,1,1,1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
      ·
        exact leaf_sound _ cert_21 w hnn hsum hbase hctx check_leaf_21
      ·
        refine split_lin_pos _ ⟨1,-1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩ ⟨-1,1,1,1,1,1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
        ·
          refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            refine split_lin_pos _ ⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
            ·
              refine split_lin_pos _ ⟨-1,1,-1,1,-1,1,-1,-1,1,1,-1,-1,1⟩ ⟨1,-1,1,-1,1,-1,1,1,-1,-1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
              ·
                exact leaf_sound _ cert_22 w hnn hsum hbase hctx check_leaf_22
              ·
                refine split_lin_pos _ ⟨1,-1,1,-1,-1,-1,1,-1,-1,-1,-1,-1,1⟩ ⟨-1,1,-1,1,1,1,-1,1,1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                ·
                  exact leaf_sound _ cert_23 w hnn hsum hbase hctx check_leaf_23
                ·
                  exact leaf_sound _ cert_24 w hnn hsum hbase hctx check_leaf_24
            ·
              exact leaf_sound _ cert_25 w hnn hsum hbase hctx check_leaf_25
          ·
            exact leaf_sound _ cert_26 w hnn hsum hbase hctx check_leaf_26
        ·
          refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_27 w hnn hsum hbase hctx check_leaf_27
          ·
            exact leaf_sound _ cert_28 w hnn hsum hbase hctx check_leaf_28
    ·
      exact leaf_sound _ cert_29 w hnn hsum hbase hctx check_leaf_29

theorem valid_c2 : ValidOrder1241 7 6 3 4 := valid_base.swap_ca.swap_c
def extra_c2 : List Vec13 := [⟨0,0,0,0,0,0,-1,1,0,0,0,0,0⟩,⟨0,0,0,1,-1,0,0,0,0,0,0,0,0⟩,⟨0,0,0,-1,0,0,0,1,0,0,0,0,0⟩,⟨-1,1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩,⟨-9,1,1,-9,1,1,1,11,1,1,-9,1,1⟩,⟨-39,11,11,11,11,11,11,11,11,11,-39,11,11⟩,⟨-1,-1,-1,-1,4,-1,9,-1,-1,-1,-1,-1,-1⟩,⟨-6,4,4,-6,-1,4,4,-6,4,4,-6,4,4⟩]
theorem extra_c2_eq : extra_c2 = caseForms 7 6 3 4 := by rfl
private def cert_30 : LeafCert := ⟨[⟨1177,6,14382404228504977,1,[(85,1)],1,[(81,1)]⟩,⟨3225,1,3345766158427136,5,[(86,1),(71,10),(29,2)],2,[(91,1),(77,2),(70,2),(81,1)]⟩,⟨1113,7,10627202525256363,10,[(70,10),(82,10),(83,10),(86,1),(89,2)],1,[(81,1)]⟩,⟨5708,0,354351063914952,5,[(71,10),(86,1),(46,2)],1,[(80,1)]⟩,⟨1613,12,454172207927192,5,[(71,10),(86,1),(16,2)],1,[(80,1)]⟩,⟨2218,0,6691532316854272,5,[(71,10),(86,1),(31,2)],4,[(86,1),(83,8),(68,2),(81,1),(71,12),(70,2),(91,4)]⟩],[(13,[(90,1910887272000),(87,92270733962448),(79,2326916851805920)]),(14,[(84,56119374184210240),(81,3317674603569110)]),(15,[(79,1867450016011760)]),(17,[(83,38523912782288700),(79,4649032432177920),(86,322469847050568)]),(23,[(82,14563029800955020)]),(24,[(82,24430811668742220)]),(28,[(81,6446377913681300),(83,39561620383263340),(82,9428459394401540)]),(29,[(79,196190664307920),(91,21316264062138060)]),(30,[(83,50396053990297020)]),(31,[(84,84083867393726960),(80,2179447799620520)]),(32,[(81,6173938670422700)]),(33,[(80,590585106524920)]),(35,[(82,58826547721240)]),(37,[(79,231614238601680)]),(39,[(81,5526536904964820)]),(40,[(82,1064043998333700),(83,911097011155380)]),(41,[(79,196190664307920)]),(43,[(78,454665564360240),(83,801974416458320)]),(44,[(84,2431533588264640),(83,13766838797794420)]),(48,[(79,231614238601680),(81,7514595311711340)]),(50,[(86,630484833955528)]),(61,[(82,40511347445250300)]),(65,[(90,13850164530727200),(84,34427878369965600)]),(66,[(91,4080035007165200)]),(67,[(87,1989942701865960)]),(68,[(82,305152564544762850),(83,7058013290267200)]),(70,[(80,45417551524960600),(82,352856827131118850)]),(71,[(81,227460727170860000),(90,144273377346355400),(85,333614483893493400),(79,31959569883504400),(91,196907180387895400)]),(72,[(91,5226253354425800)]),(74,[(81,34285276087317800)]),(75,[(91,60706987610666500),(86,20911038490169600)]),(76,[(79,19990881017548800)]),(77,[(81,25602171412504850),(80,2952925532624600)]),(78,[(91,8623911176301400),(86,6510561202814160)]),(79,[(83,184121027694760200),(82,30711292731364600)]),(80,[(83,142856190734454000)]),(81,[(84,126447890672210150),(83,111899666022707800),(81,40368987426375050),(90,5978858438718200)]),(82,[(86,11656298116202475)]),(83,[(91,235679825851267400),(86,3874791683441680)]),(84,[(91,390288552364186500)]),(86,[(86,1018708296199154),(91,24836863125602740)]),(91,[(91,76150739739864500)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_30 : checkLeaf ((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) cert_30 = true := by decide +kernel
private def cert_31 : LeafCert := ⟨[⟨4390,6,206806170159696,1,[(81,1)],1,[(92,1)]⟩,⟨5460,0,143698443707898,5,[(43,2),(71,4),(82,6),(83,7),(89,1),(94,3)],1,[(93,1)]⟩,⟨2201,6,51813865868764,1,[(92,1)],1,[(94,1)]⟩,⟨5418,6,353830027844312,1,[(94,1)],1,[(92,1)]⟩,⟨2218,0,354633180447798,1,[(91,1)],100,[(16,24),(18,16),(43,16),(51,24),(70,67),(71,27),(83,160),(89,8),(94,93)]⟩,⟨2226,0,80513980343212,1,[(80,1)],5,[(94,5),(71,5),(43,1),(20,1),(51,1),(18,1),(16,1)]⟩,⟨1109,7,2650565303460,100,[(13,40),(70,67),(71,67),(87,4),(94,33)],1,[(94,1)]⟩,⟨4402,7,4569253733854,1,[(94,1)],1,[(92,1),(82,2)]⟩,⟨6434,7,175852382108658,1,[(81,1)],10,[(13,1),(16,3),(17,1),(70,8),(82,3),(83,5),(89,2),(94,8)]⟩,⟨4394,7,153835116856578,1,[(94,1)],1,[(82,2),(92,1),(83,2)]⟩,⟨2730,0,118594287911986,1,[(93,1)],5,[(43,2),(71,4),(82,6),(83,7),(89,1),(94,3)]⟩,⟨93,12,28749146877756,100,[(13,33),(14,7),(17,20),(43,7),(70,33),(89,7),(92,17),(94,50)],1,[(93,1)]⟩,⟨1613,12,767278373253858,100,[(16,40),(20,27),(22,13),(71,67),(94,67)],1,[(80,1)]⟩,⟨3217,6,37869520837172,1,[(92,1)],1,[(94,1)]⟩,⟨2709,6,332821598205424,1,[(92,1)],1,[(94,1)]⟩],[(0,[(16,286017572181940),(87,30109804686434)]),(13,[(16,482172910371972),(41,100124554997804),(79,345144383785680)]),(14,[(41,747946246429652),(14,312345322906812)]),(16,[(81,607009917729600),(94,216486056103560),(41,55481715770208),(29,698957461596592),(93,172572191892840)]),(18,[(79,1299661158210380),(71,789199547051280)]),(20,[(83,2572300244523045)]),(23,[(83,937927744926525)]),(29,[(71,4244467153696120),(87,50246800510746),(43,131945715653744),(79,113718279090520),(83,1622965325177160),(94,827624863378680),(92,1539898722421970)]),(31,[(93,204073965390820),(80,254788697485380),(94,1269508217501480),(31,274309897012148),(83,6165931263861460)]),(37,[(83,535924221595585)]),(38,[(92,120080379059630),(38,90878234959580),(83,2417791079003025),(43,443198589765584),(93,936121050088550)]),(40,[(71,402003523330940)]),(41,[(82,934455150448060),(41,48949753777916),(94,2324754399855670),(83,125139953670365),(77,56859139545260),(87,5765825832494)]),(43,[(79,1364570863516680),(77,236032366692560),(94,394290572233040),(81,875217645268440),(93,1141148094634540),(83,9696525004725805),(43,488103918860980)]),(50,[(82,231426104695160),(89,158794640245080),(51,367327119380360)]),(51,[(83,2536740409670180),(89,41041263355684)]),(71,[(79,284295697726300),(82,2230061218341600)]),(82,[(89,1235895552414540)]),(83,[(89,1369590611875870),(93,7148162407615300),(94,13662948782146450)]),(89,[(89,5644024531832)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_31 : checkLeaf (((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,-1,-1,-1,1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,-1⟩]) cert_31 = true := by decide +kernel
private def cert_32 : LeafCert := ⟨[⟨93,12,147926464478638081771024752,50,[(13,16),(14,4),(40,6),(43,10),(82,50),(86,1),(89,4),(92,25),(93,15)],1,[(93,1)]⟩,⟨5460,0,194692860694844074222959956,5,[(83,10),(86,1),(43,2),(71,10)],1,[(93,1)]⟩,⟨2730,0,592618710415693553444224256,1,[(93,1)],5,[(83,10),(86,1),(43,2),(71,10)]⟩,⟨1689,6,201197418418518159826705404,1,[(92,1)],1,[(81,1)]⟩,⟨6434,7,208277798194612495360721572,1,[(81,1)],1,[(92,1),(82,2)]⟩,⟨2466,12,205570427867407410522589976,1,[(80,1)],1,[(92,1),(82,2)]⟩,⟨1613,12,1043634755699157809601482616,10,[(70,10),(86,1),(16,2),(92,5)],1,[(80,1)]⟩,⟨5418,6,794080819431132019873499812,10,[(79,10),(86,1),(65,10),(93,5),(41,2)],1,[(92,1)]⟩,⟨4394,7,236261057342672868304849560,20,[(22,2),(40,4),(41,4),(43,4),(86,1),(93,10)],1,[(92,1),(82,2),(83,2)]⟩,⟨2709,6,406529760218215113641922068,1,[(92,1)],10,[(79,10),(86,1),(65,10),(93,5),(41,2)]⟩,⟨4436,0,113878952201444628608956452,100,[(13,27),(43,40),(48,13),(79,67),(83,67),(93,67)],1,[(93,1)]⟩,⟨4390,6,214105765260606200228883412,1,[(81,1)],1,[(92,1)]⟩],[(13,[(81,622868119857623494290990400),(41,2025662149838960869372576),(89,57516640786098514355968672),(16,692030902357593315820413168)]),(14,[(40,288539473713177623473320912),(41,481553285900574280949269936),(14,89032865546708438563897000)]),(16,[(29,682167816513514189024465448),(38,538490053839450076680387608),(87,1666076195184508891183640)]),(18,[(92,4143436493046635258840660),(79,1882781374377878946232466160)]),(22,[(82,2017763258026070114839461480)]),(29,[(70,4210078018353077461372336560),(71,2268918242333653892208790320),(77,375190859137847914250920520),(79,533527345212968538990964400),(83,6112763891938599199822513240),(92,2915826177682918260605879760),(87,110627599918290490792658984),(81,717591896491061261012881840)]),(30,[(71,1115271477611806110539950440),(31,107725069471024052939072864),(92,209438419626119804779024800),(79,961641539248640608752695520),(93,463040689638870592719995180)]),(31,[(81,680634389948098931761862760),(31,256999981869958383460691496),(93,1587692441915725188886404780),(41,156399585927352593192764720),(83,916805179945882231340605440)]),(38,[(38,63960640194778190391226496),(93,1614656118633639740228737660),(71,1198496454714260371605019160),(92,1151212901786662615700239860),(43,1019003575701860134925581688)]),(40,[(83,2179256337476833239036140400)]),(41,[(91,435776040186495300838692360),(82,186337470468136208944805040),(77,43588690532241850909721840)]),(43,[(79,1521664065877484841488706700),(93,1883012698451888255204358370),(83,18192254519083187679956205960),(81,1235482958783727327339505140),(51,322205679144462161702949184),(48,109446795146325766365302040),(87,3981271148077239649609434),(43,703107274087019071012283424)]),(44,[(83,80101756200068508932467320)]),(50,[(79,388761698835072372770990620),(87,63600082178482650234070462),(82,154653592737522518424443360),(83,524428014392701384976748600),(93,212160929402985898041847890)]),(65,[(89,525883288025839722075527760)]),(71,[(94,777334244718256642044741400),(76,4242818388236657092733749600)]),(79,[(81,88900399927248558281762900)]),(81,[(81,2428657302118508358244250025),(82,213481311867541688792415900),(83,1141632076172751922468902700)]),(83,[(91,10627737635422513525769330000),(93,18939327307868550380930590100),(86,1494013693080226811000422580),(92,5139069293046594166947524600)]),(87,[(94,30238171179479024707417880)]),(92,[(94,4102335048009972767502304050),(93,44450199963624279140881450)]),(94,[(94,235233854094713945423281975)])],[(⟨4,-5,17,-7,-7,-2,-3,-10,4,-17,-2,30,4⟩,3243723850506223529372300),(⟨-25,58,-99,-36,-36,-118,51,-17,8,-84,150,4,8⟩,217033273365315369830000)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_32 : checkLeaf (((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) cert_32 = true := by decide +kernel
private def cert_33 : LeafCert := ⟨[⟨2730,0,2699112487464166,100,[(14,27),(17,13),(31,13),(38,27),(70,67),(94,67)],1000,[(43,400),(70,889),(82,222),(83,1333),(87,13),(89,133),(94,556)]⟩,⟨2645,7,369777695903942,5,[(16,2),(29,2),(70,3),(82,3),(94,3)],1,[(94,1)]⟩,⟨5460,0,751844248332460,1000,[(43,400),(70,889),(82,222),(83,1333),(87,13),(89,133),(94,556)],100,[(14,27),(17,13),(31,13),(38,27),(70,67),(94,67)]⟩,⟨5708,0,270350955186,100,[(17,40),(70,67),(71,267),(87,4),(93,100),(94,133)],1,[(80,1)]⟩,⟨2201,6,241874827086306,1,[(92,1)],1,[(94,1)]⟩,⟨5418,7,365827184717800,1,[(94,1)],5,[(16,2),(29,2),(70,3),(82,3),(94,3)]⟩,⟨1613,12,2765888024041514,100,[(16,40),(20,27),(22,13),(71,67),(94,67)],1,[(80,1)]⟩,⟨5418,6,1013459274346738,1,[(94,1)],1,[(92,1)]⟩,⟨6434,7,1103991570009508,1,[(81,1)],10,[(13,1),(16,3),(17,1),(70,8),(82,3),(83,5),(89,2),(94,8)]⟩,⟨4390,6,1218485002079548,1,[(81,1)],1,[(92,1)]⟩,⟨1689,6,878263606953176,1,[(92,1)],1,[(81,1)]⟩,⟨2709,6,931644903424610,1,[(92,1)],1,[(94,1)]⟩],[(0,[(87,83453561751990)]),(13,[(82,9981579872250520),(94,3169416787213700),(16,226253289967296)]),(14,[(14,1916327843492044),(41,2305225255674856),(93,4312265121429885)]),(16,[(29,3433222597283212),(81,3674970427752060),(77,346092374420800),(93,860248599420925),(16,877532657367788)]),(17,[(43,644383835386884)]),(18,[(93,148093372545175),(71,5569447296806420)]),(24,[(82,10447664889436920)]),(29,[(92,4070013004423950),(94,3761012001643110),(87,198104779570466),(71,13717594380816600),(51,827639985744536)]),(30,[(83,8691734371127380)]),(31,[(41,388438699845792),(31,526225359512752),(83,4144386606624860),(65,1522806447451520),(94,6146828414284910),(82,3453340063191620),(80,4512967632857370)]),(34,[(83,9123345175842840)]),(38,[(43,829760894157664),(78,692184748841600),(92,2403424282344810),(83,1084081459185020),(81,195360951432730)]),(41,[(79,692184748841600),(87,50278788787760),(82,4496255830076660),(94,10194150204276570),(93,515507979776055)]),(43,[(47,142080448724052),(79,4165670835951760),(43,723115716950920),(94,4365564877541320),(83,26639026089925160),(78,6496372737392200),(92,2020754215425120),(93,609447317482605)]),(47,[(71,487310455065880)]),(50,[(89,110749559814656),(51,2436970004159096)]),(71,[(82,13708621130668000),(83,43894719451732200),(81,664136476656450),(94,992047466720750),(79,5537477990732800)]),(79,[(83,42074302357953700)]),(80,[(83,13720405233834400),(82,655490823665650),(94,327745411832825)]),(83,[(94,15946459298403950),(92,21838721768865550),(89,9459111479176870)]),(87,[(93,66224959754530)]),(89,[(89,374170612409326)]),(93,[(93,3379386939825)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_33 : checkLeaf (((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,1,1,1,-1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,-1⟩]) cert_33 = true := by decide +kernel
private def cert_34 : LeafCert := ⟨[⟨2709,6,209077568912410658599965878,1,[(92,1)],5,[(71,10),(86,1),(41,2)]⟩,⟨434,12,52076096355517142877404944,1,[(80,1)],1,[(82,2),(92,1)]⟩,⟨2466,12,2905876113427963220854290,1,[(80,1)],1,[(82,2),(92,1)]⟩,⟨5708,0,47845395442092738504956532,10,[(65,10),(79,10),(86,1),(46,2),(70,10),(92,5)],1,[(80,1)]⟩,⟨589,7,90091202628012610626489354,10,[(16,3),(18,2),(43,2),(70,13),(81,3),(86,1),(92,3),(96,5)],5,[(81,5),(96,5),(51,2),(71,10),(83,10),(86,1)]⟩,⟨1177,6,266271817558372439153243274,1,[(85,1)],1,[(81,1)]⟩,⟨1673,6,385774012933430385765255526,1,[(92,1)],5,[(81,5),(86,1),(71,10),(43,2),(83,10),(96,5)]⟩,⟨4932,10,269657576147957343407029230,1,[(90,1)],1,[(96,1)]⟩,⟨4266,8,16550728355893086754945908,1,[(96,1),(79,2),(65,2)],1,[(92,1),(82,2)]⟩,⟨5418,7,75279654287888194942844700,5,[(71,10),(86,1),(41,2)],100,[(16,11),(17,6),(38,11),(43,17),(70,29),(81,29),(82,143),(83,114),(92,71),(96,43)]⟩,⟨5448,0,75573223865556170856825686,100,[(18,15),(43,15),(50,10),(51,20),(70,100),(71,50),(72,50),(79,50),(86,13),(96,38)],100,[(16,13),(70,167),(71,100),(81,117),(83,100),(87,2),(92,67),(96,100)]⟩,⟨1605,12,75351117704730637382247122,100,[(16,27),(70,133),(81,33),(87,4),(92,33)],1,[(96,1),(72,2)]⟩,⟨5410,6,37458242724567992760803076,1,[(95,1)],1,[(92,1)]⟩],[(14,[(96,94436076183973663651105940)]),(15,[(83,1836450736290040270645893980),(90,415842101145781269041437760),(95,43346804452523485529653520)]),(16,[(94,813199296647128426788767280),(84,1487891315744078211359333320),(83,935883338420724378791386420),(93,432684901243942708238765380),(92,359879161395664698745519670)]),(18,[(93,129224435685560216934832390),(88,44014541113915231202788736)]),(19,[(93,67521358314835623796240190)]),(21,[(84,527381543918894716133461580)]),(23,[(87,11106905593082233452339568)]),(25,[(95,30412723807192040081074370),(86,1660621153293529331632880)]),(26,[(96,1627980127574403654898131640),(93,95373154602711517749607960)]),(27,[(95,644005700588575397043048030)]),(32,[(95,164618696861149025122746400)]),(33,[(96,10157101061728333838703200)]),(35,[(83,179000747504887212850769920)]),(38,[(92,302949207649745827456072660),(83,602703324315212509498825360),(96,484112178659795698632088450)]),(42,[(86,61170522671862076208810084)]),(43,[(86,323085074056343984921761776),(91,376306312768008269096755010)]),(45,[(95,9342743360892754149085440),(87,3824406645168327557669392)]),(48,[(96,848662192670989604580662640),(92,26495988873847903845984370)]),(50,[(85,152565334326903758799858600),(87,11949559344264877147627264)]),(51,[(87,6164361835339501374019322),(83,1068328764954926533171786940),(85,1355889546129450939178505840)]),(53,[(86,55483799513495369160642460)]),(70,[(93,923912289164997910960988300),(94,1011159557988603231242616250),(84,7160354658157187643832162300),(91,1566067300982067687572400250)]),(71,[(85,9554929171091343887245258450),(92,758726228080636655145789950),(90,8959231203779905618664842450),(94,5177761281410539310290208400)]),(75,[(96,54687095329680057502959900)]),(76,[(91,1268090835153163898711155100)]),(77,[(96,6622576804389120570912455300),(91,8324897135562885982627800),(94,29128396848886793172021150),(88,197315521203125562012551080)]),(78,[(94,1914898418333482033781468500),(90,878591801822400616396194800),(93,139258981439379469766838850),(95,928443386537241555273676650)]),(79,[(92,132479944369239519229921850)]),(81,[(93,1942819830668527080862582650),(90,6974103889718405573085430300),(85,65419932643620892462849925),(91,4673854878904544582842387175)]),(83,[(95,328102796350765579333622600),(92,368559442348202397678479950),(93,2076561412514568467299529700),(91,1914202273430927651474412050)]),(86,[(93,25212966673976125063286105)]),(92,[(94,1089457563863863238347134875),(95,537986531160812950696629725),(92,1249051172908274391260555850),(96,2761291938795128304922367625)]),(94,[(96,1617896691954194076727671525)]),(95,[(96,623059284151522250526888075),(95,317452274784524947513093650)]),(96,[(96,950331956831873411917297500)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_34 : checkLeaf (((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,1,1,1,-1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,-1⟩]) ++ [⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,-1,1⟩]) cert_34 = true := by decide +kernel
private def cert_35 : LeafCert := ⟨[⟨4428,0,650615277929482,5,[(71,10),(86,1),(43,2)],1,[(97,1),(65,2)]⟩,⟨601,7,54450544901704,25,[(97,5),(70,10),(83,40),(86,2),(47,2),(72,10),(65,10),(89,2),(17,8)],1,[(95,1)]⟩,⟨2466,12,462967594150948,1,[(80,1)],1,[(82,2),(92,1)]⟩,⟨4452,1,1215826388532470,5,[(41,2),(43,2),(70,3),(82,3),(94,2),(97,5)],1,[(92,1)]⟩,⟨1689,6,3826685482196198,1,[(92,1)],1,[(81,1)]⟩,⟨2730,0,12204966926093240,1,[(65,2),(97,1)],5,[(86,1),(71,10),(43,2),(83,10)]⟩,⟨1613,12,13888296013065650,20,[(20,2),(97,10),(17,2),(43,2),(23,2),(96,5),(65,10),(86,1),(16,4)],1,[(80,1)]⟩,⟨5418,7,2686796252548352,5,[(86,1),(41,2),(71,10)],100,[(16,13),(29,7),(30,7),(38,7),(43,7),(81,17),(82,167),(83,67),(92,50),(97,17)]⟩,⟨5418,6,6664712969781712,5,[(86,1),(41,2),(71,10)],1,[(92,1)]⟩,⟨5460,1,7601440753129136,5,[(86,1),(71,10),(43,2),(83,10)],1,[(97,1)]⟩,⟨4390,6,116732243491478,1,[(81,1)],1,[(92,1)]⟩,⟨2709,6,5401295473269440,1,[(92,1)],5,[(86,1),(41,2),(71,10)]⟩,⟨6434,7,5409643076451778,1,[(81,1)],1,[(82,2),(92,1)]⟩],[(13,[(82,70376531851235460),(95,3788037159354280),(97,26903943265266490),(92,25494531780204460)]),(14,[(14,3944914534872660),(97,3302957197687950),(76,56739024376120),(40,4500246457814320)]),(16,[(93,412700447583180),(79,3263331595573960),(43,5081478488397568),(29,4150010531058124)]),(18,[(97,14959687798842860)]),(29,[(65,15643193236673460),(71,674666460844700),(95,2073866074612330),(96,17899214365553930),(92,16586559934182880)]),(30,[(97,5983084295726460),(80,24440320439239640)]),(31,[(91,655650658714960)]),(34,[(83,24179413157837720)]),(38,[(97,28292276547017010),(43,5315634127481144),(38,4650415086624964)]),(40,[(41,4635281320100164)]),(41,[(81,692962769477390),(86,918770406567944),(97,23150807026718790),(82,21979531209344880)]),(43,[(95,3294377120240220),(83,99808862056870860),(43,14099091015786772),(92,4317368104485020),(93,2878366668403830)]),(47,[(97,656270865541120)]),(50,[(95,6823238491026020),(89,2410975302686008),(87,547623140837570),(94,18100975659213200),(50,1583469257010528)]),(51,[(94,350114884510970)]),(65,[(91,36308151701071350),(93,80198507254598050)]),(70,[(80,16577993043771850),(83,411581694473592600)]),(71,[(97,2567854917358450),(79,45563977016147200)]),(79,[(97,10122055766000700)]),(80,[(97,27703252517653225),(83,57028979836226050),(81,24952672488076975),(95,7195916671009575)]),(81,[(81,36169925286148275)]),(82,[(95,17278546285949750),(88,17791514341250360),(94,116259643113179900)]),(83,[(89,45454685905520340),(92,133042363873082950),(86,1752224407218830),(95,134680752104671300),(97,2962665237197600),(94,41341027103529850)]),(86,[(93,1657799304377185)]),(87,[(94,627192850042130)]),(89,[(94,7029257750901420),(93,1991916469897400)]),(92,[(93,44861140108000700),(94,41087853140248825)]),(95,[(95,1352187057458050)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_35 : checkLeaf ((((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,1,1,1,-1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) cert_35 = true := by decide +kernel
private def cert_36 : LeafCert := ⟨[⟨4394,7,389762089223147760,5,[(71,10),(86,1),(41,2)],1,[(82,2),(92,1)]⟩,⟨5418,6,304049041495711680,5,[(71,10),(86,1),(41,2)],1,[(92,1)]⟩,⟨2709,6,545979180017450928,1,[(92,1)],5,[(71,10),(86,1),(41,2)]⟩,⟨1613,12,723329973519332928,10,[(70,10),(86,1),(16,2),(92,5)],1,[(80,1)]⟩,⟨1689,6,867655683808222680,1,[(92,1)],1,[(81,1)]⟩,⟨4402,6,44929892382750312,10,[(41,2),(80,5),(86,1),(76,10),(83,10)],1,[(92,1)]⟩,⟨2466,12,297852206022139608,1,[(80,1)],1,[(82,2),(92,1)]⟩],[(14,[(93,643643225340540600)]),(15,[(83,1432096589457201360),(95,73280490883709130)]),(16,[(98,872839042364638260)]),(26,[(91,504904459165146600)]),(29,[(80,613660174595385960),(71,3437438726478039360)]),(30,[(96,478020271384365360),(92,216286172740362760)]),(31,[(78,2438166735109123200),(92,3908767774635229800),(97,803771482165156680)]),(33,[(98,272469503949772710)]),(35,[(82,142213954848708960),(86,899418476323920)]),(38,[(94,339876738118309560),(92,2093407777883100280),(98,580540214687617830)]),(40,[(86,85974863429306712),(95,1455682295363320170)]),(44,[(70,16825421386683840)]),(65,[(93,289897019827892400),(95,5089323052027399050),(86,621835783979171160)]),(67,[(79,7575625963428280800)]),(70,[(92,1200372320282079000),(98,6049393592412143850)]),(71,[(97,3816701454258735000),(85,15524364166810287600),(88,2194895971191515760),(93,3332936471871325200),(90,4721770243477459200)]),(76,[(98,2701187719130748750)]),(77,[(98,856604359292358600),(95,154827331200871200),(81,778224303658170600)]),(78,[(91,146845931946302400)]),(79,[(92,1081430863701813800),(90,375775701404703600),(95,3356356690868831850),(88,52892306405793120),(85,1218679791952266000)]),(80,[(97,144948509913946200),(95,5803602956324386125),(96,2966434803509524200),(94,380453666848928400),(90,520209106390894200),(92,685663941764853100)]),(81,[(92,116140421736633000),(90,2426714951835218100),(94,766883567686099500),(98,990220635273369600)]),(82,[(90,9649023057132496800),(94,7244638222393509000),(91,18974353254022735800),(92,14567308038177227200),(95,6668507939946157200)]),(83,[(93,512702120489294400),(92,6790137165943973800),(85,1319921529098873400),(95,880705144925524500),(91,23295797809315789800),(98,35115755601541243350)]),(85,[(95,278230191188199600)]),(86,[(95,333310110580406325),(86,49597454942282520),(89,107783168169526080),(98,2623842946315768425)]),(89,[(89,156412490868901512)]),(91,[(91,961631074988026800)]),(92,[(92,5412741547140253900),(98,5927911633848309450),(95,2927113161272231725)]),(95,[(95,105462695837199075)]),(96,[(98,4696805729170893225)]),(98,[(98,481512853798140900)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_36 : checkLeaf (((((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,1,1,1,-1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,-1,1,1,1,-1⟩]) cert_36 = true := by decide +kernel
private def cert_37 : LeafCert := ⟨[⟨2709,6,25568516427727797218330,1,[(92,1)],5,[(86,1),(71,10),(41,2)]⟩,⟨4394,7,20045914011524749303782,5,[(71,10),(86,1),(41,2)],1,[(92,1),(82,2)]⟩,⟨5460,0,30111490837508941248354,5,[(86,1),(71,10),(83,10),(43,2)],1,[(98,1)]⟩,⟨5418,6,43443963624031373180416,5,[(86,1),(71,10),(41,2)],1,[(92,1)]⟩,⟨5708,0,6831230176222066904494,10,[(79,10),(86,1),(46,2),(65,10),(70,10),(92,5)],1,[(80,1)]⟩,⟨1613,12,69391411392111923025970,10,[(70,10),(86,1),(16,2),(92,5)],1,[(80,1)]⟩,⟨2730,0,42927853175609932183348,1,[(98,1)],5,[(86,1),(71,10),(83,10),(43,2)]⟩,⟨1689,6,37067411700196303703972,1,[(92,1)],1,[(81,1)]⟩,⟨4390,6,26854090163481418308216,1,[(81,1)],1,[(92,1)]⟩,⟨1177,6,11199480488557981443468,1,[(85,1)],1,[(81,1)]⟩,⟨2466,12,26437949707770235866046,1,[(80,1)],1,[(82,2),(92,1)]⟩],[(13,[(38,3080628126503781457184),(41,21441296821710445700384),(82,119147906485462953289780),(81,110789008791341481596000),(93,2867159568466726554410)]),(14,[(81,45747992357686387078970),(82,18263689072553976415180),(14,35572945731289375492096)]),(16,[(29,26696236608492942189620),(79,42959758366929521626460),(93,46886472661101791411190)]),(18,[(94,7669544876890538314600),(71,24608245229818903513280)]),(20,[(83,126724196416949290981880)]),(22,[(83,78653692346168624365800)]),(29,[(70,455909184161091866463200),(83,103211073167170178683740),(71,108407091145925867171200),(87,5523269396916950359800),(92,280662420128726260805670),(95,52461887779386892334160)]),(31,[(80,65145457385194337259670),(65,176727814638262441234480),(98,28943061126015556704690),(81,52323423815811020916030)]),(38,[(89,7345908580347937240712),(92,41798947520962776463650),(78,51626957465918604314460),(43,405888421795067875256)]),(41,[(82,98623783548807418596000),(70,14090503545036761520440)]),(43,[(78,91052148456235825949480),(86,2778245701667986452786),(79,17527230373898313700680),(97,7187996599499118770190),(82,94189195254305290468900),(43,19602163468824295223044),(92,183670935471862047280410),(83,599294998326192894886180)]),(51,[(97,131612811508308629932090),(89,3940666892788242492344)]),(71,[(79,1159004486965167764316500),(83,1329578997339862893558300),(81,48890057354845923003800),(97,291292610536215089319900),(80,146890275707223981279100)]),(78,[(93,32183111036749456600600),(97,13288196545492308044950),(83,309485413728100793246000)]),(79,[(80,6238769126803244239550),(81,516612883103050947408350)]),(80,[(81,106471416635556529548525),(83,1139284538634435414570550),(95,163667048323166218815300)]),(81,[(81,218495242435949663506000)]),(82,[(95,15758856850604401600300),(93,46199214013848118494650),(89,8232692854390854124800)]),(83,[(92,788670256593041340642750),(97,160117984811733234113850),(89,1982654990207826668740),(86,102764145664633816152810)]),(86,[(94,10579054356359988862865),(95,24477105769697999732540),(93,9863719848175734175665)]),(89,[(94,25859044759478835657410),(97,6162143367531738017710)]),(92,[(94,309028315836584331601050),(97,85151655483250848104325)]),(95,[(97,164383979031738250221600),(95,14758599006104080323550)])],[(⟨-4,8,-9,7,15,5,-11,-3,-1,-29,30,-20,19⟩,988874290309244161100),(⟨11,-26,-76,-43,-25,-150,29,-1,110,-49,137,81,-31⟩,1149617877094265000)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_37 : checkLeaf (((((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,1,1,1,-1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,-1⟩]) ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) cert_37 = true := by decide +kernel
private def cert_38 : LeafCert := ⟨[⟨2466,12,1716830746239914148,1,[(80,1)],1,[(82,2),(92,1)]⟩,⟨5460,0,2775797104176494172,5,[(43,2),(86,1),(83,10),(71,10)],5,[(95,5),(81,5),(71,10),(86,1),(31,2)]⟩,⟨2709,6,1740583767179138172,1,[(92,1)],5,[(86,1),(41,2),(71,10)]⟩,⟨6434,7,1438668799427335284,1,[(81,1)],1,[(82,2),(92,1)]⟩,⟨5418,6,4642887946855283940,5,[(86,1),(41,2),(71,10)],1,[(92,1)]⟩,⟨1613,12,5828144231970958080,10,[(70,10),(86,1),(16,2),(92,5)],1,[(80,1)]⟩,⟨2730,0,3858066658100465388,5,[(95,5),(81,5),(71,10),(86,1),(31,2)],5,[(43,2),(86,1),(83,10),(71,10)]⟩,⟨4390,6,1652895870759833016,1,[(81,1)],1,[(92,1)]⟩,⟨4394,7,817418629205669856,5,[(71,10),(86,1),(41,2)],1,[(82,2),(92,1)]⟩,⟨1177,6,3673312297645747944,1,[(85,1)],1,[(81,1)]⟩],[(1,[(92,965678737876481340)]),(13,[(86,748164508005629820),(95,3225473591168360820),(93,897897893945497500),(81,13722556036134917340),(82,5059992887403483480)]),(14,[(93,6831638886909507600),(14,3467541803235836904),(81,7907197921276424640),(40,915229694259885696),(95,6422576062453331160)]),(16,[(95,8631998898912921840),(29,4138841028391225800),(93,1059250545556188420),(92,5537445527268436560)]),(29,[(92,13170730804554957980),(50,118751757911188872),(78,1862797847126676360),(87,372768578629406772),(71,42706875206966518200)]),(30,[(72,831142490072397720),(70,5693824003540887840)]),(31,[(81,4384233804906035040),(92,9768451955311072440),(65,8287499897476081200),(80,10299257403264713400)]),(32,[(83,7890106724033565900)]),(34,[(83,678187862382743100)]),(38,[(92,15313182866772944320),(43,3754564458977305488),(78,662318418182230680),(82,20399205514917135120),(51,1857540765966857136),(83,4139188918599910020),(87,155109889959015372)]),(40,[(83,4611820489957252200)]),(41,[(71,11950525815597445320),(82,2610112780709574000)]),(42,[(95,1275255151272564300)]),(43,[(92,19303949809429514340),(51,768640119069997176),(77,1544935887753047160),(83,50203560329663679060),(43,6424504642741799856),(82,9472626137198244000),(79,3685925015758390920)]),(50,[(51,1155166045860384096),(50,845632396936624824),(83,9751280672071187880),(71,660899730198483600)]),(51,[(80,2173251914932005420)]),(65,[(79,21140809923415620600)]),(70,[(95,10459663034064650250)]),(71,[(89,253792635339389760),(79,38257808403534840600),(95,20900437817886506550)]),(77,[(81,48191084614509736500),(95,36264619298192720100),(93,4246274368263408000)]),(78,[(83,85034339336596938900)]),(80,[(92,10326000886084228350),(82,26319471862759347000),(83,12274386250042555650),(81,586815805335937950)]),(81,[(94,5111472585162627600),(95,19410198552631437075),(81,44194509672838224300)]),(82,[(94,5603433869860569900)]),(83,[(91,40183745964290863650),(92,59663903380083196000),(95,21147758816222287650)]),(86,[(93,2869318270089255810)]),(87,[(95,141355797234599115)]),(92,[(94,4246944075279529600),(95,22121793805805996450),(92,1852488772260167100)]),(93,[(95,7680049027289520750)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_38 : checkLeaf ((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,1,1,1,-1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨-1,1,1,-1,-1,1,-1,-1,1,-1,1,1,1⟩]) cert_38 = true := by decide +kernel
private def cert_39 : LeafCert := ⟨[⟨5418,7,1830582542542660128,5,[(86,1),(41,2),(71,10)],1,[(93,1)]⟩,⟨3234,0,1034319584085616296,1,[(91,1)],1,[(94,1),(76,2)]⟩,⟨4932,0,1650716382677423352,1,[(90,1)],1,[(91,1)]⟩,⟨2218,0,1628267649512724240,1,[(91,1)],250,[(46,30),(50,10),(71,200),(76,250),(79,50),(81,50),(83,250),(87,4),(92,50),(94,225)]⟩,⟨1613,12,2404413269723324304,1,[(93,1)],1,[(80,1)]⟩,⟨1689,6,2758850301945874632,5,[(18,2),(86,1),(71,10),(83,10)],1,[(81,1)]⟩,⟨2217,1,2512498774932078504,5,[(31,2),(79,10),(94,5),(14,2),(0,2)],250,[(46,30),(50,10),(71,200),(76,250),(79,50),(81,50),(83,250),(87,4),(92,50),(94,225)]⟩,⟨2466,12,485927012454428952,1,[(80,1)],1,[(93,1)]⟩,⟨1177,6,2475232897537157112,1,[(85,1)],1,[(81,1)]⟩,⟨2645,7,457219171385731488,1,[(93,1)],5,[(86,1),(41,2),(71,10)]⟩,⟨4390,7,90204543559559112,1,[(81,1)],1,[(93,1)]⟩],[(0,[(81,1913963706252311660),(94,6007993413585601080)]),(2,[(92,4768307380328947860)]),(10,[(81,3000636802849235480)]),(11,[(92,52810636736499330)]),(13,[(94,257513256841966920),(38,898162764101711232),(83,15349490517697660430),(79,7496627120051904720),(81,7144271976159214620),(71,2526929928537720360)]),(14,[(83,16139203105533203220),(31,1683708689264421024)]),(16,[(16,21983511082653780),(18,191765997408700224)]),(18,[(81,1603028794151220660),(43,458205611301498984),(79,6453973932585268080)]),(29,[(77,4522110662330559480),(87,119598781534063536),(79,4183870227688086960),(94,558855106202953440)]),(30,[(83,26960128585250701510),(81,2470235391888686300)]),(31,[(94,7412179457400720480),(65,2358524649660630720)]),(32,[(81,271382800978405720)]),(36,[(83,4115831140937338200)]),(38,[(94,20892048931453800)]),(39,[(83,5378937445805922570)]),(40,[(81,1711246793950324600),(43,1245867354057534144),(71,288801243086182080)]),(41,[(79,1844978604721274160),(71,21702001443605640840)]),(43,[(50,146083229568411408),(65,5949161279237169120),(94,16127098359320746080),(86,1891249882725648852),(46,487380053234646696),(79,8766954085942516800),(83,44577611493056525980),(47,179738423406444264),(71,12429507392329760160)]),(48,[(92,3123784782300526680)]),(50,[(92,2256363552842123010),(94,451022717797795560)]),(65,[(79,4510227177977955600)]),(70,[(83,25778373774567020700)]),(71,[(71,29687809204848292500),(79,20775811930575636000)]),(78,[(92,7530431164359693150)]),(79,[(92,40599118554581126700),(81,44323226454146826900),(83,33214415709386884700)]),(80,[(81,18212938912950350850)]),(81,[(82,50275526838255392700),(83,9707160690139387125),(92,10509749960097817850),(81,25448533409698492325)]),(83,[(92,28671667523829336725),(85,25745320624715646525),(94,43981722997807797550),(91,33266732837790431825)]),(86,[(92,1833568883831619450)]),(91,[(92,15159788573378911725)]),(92,[(92,19365715448279543025),(94,16795471354309173675)])],[(⟨2,0,6,4,4,8,20,-1,-14,14,-30,0,-14⟩,68402506982355000),(⟨-9,-23,3,2,2,-21,-5,6,27,21,9,-30,27⟩,33116682776808900)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_39 : checkLeaf (((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,-1,1⟩]) cert_39 = true := by decide +kernel
private def cert_40 : LeafCert := ⟨[⟨1177,6,41314602272776,1,[(85,1)],1,[(81,1)]⟩,⟨5418,7,82867511160,5,[(71,10),(86,1),(41,2)],1,[(93,1)]⟩,⟨2466,12,763261954658,1,[(80,1)],1,[(93,1)]⟩,⟨1613,12,1082040598884,1,[(93,1)],1,[(80,1)]⟩,⟨1689,6,15624276499216,5,[(18,2),(83,10),(71,10),(86,1)],1,[(81,1)]⟩,⟨1113,7,11591894282654,1,[(93,1)],1,[(81,1)]⟩],[(9,[(38,1222605239016)]),(11,[(92,916259997060)]),(15,[(96,27171577559700)]),(17,[(96,30228090657240)]),(18,[(87,81945401748)]),(29,[(83,149245736041780),(91,4866248864260),(84,16980617866520),(86,6362162911370),(78,4629815735580)]),(30,[(70,176422015980),(84,16664595135440),(73,12144132223300)]),(32,[(76,11098242334900),(96,11414855164720),(80,2735614414750)]),(33,[(65,9677919423620)]),(35,[(83,5072273120740)]),(38,[(83,86901800534920),(90,490064630230),(84,321903115241820)]),(40,[(96,49540142781080)]),(44,[(83,12643363629960)]),(48,[(76,1045889888400)]),(50,[(95,1262025922010),(92,23816828863760),(91,165319530320),(93,22427982795890)]),(53,[(83,29473734193400)]),(65,[(90,42145382862450)]),(67,[(93,258339430993350),(92,178107956733850)]),(68,[(92,123638986691650),(96,430778836351850)]),(70,[(94,22629949318200)]),(71,[(88,252074669786100),(92,662390563766300),(95,65181035757950),(93,203706987268400),(85,617657780854800)]),(72,[(94,4253086850600)]),(73,[(93,447434008968450),(92,116633021691450)]),(75,[(93,241363284988000)]),(76,[(91,73365757363150)]),(78,[(87,385454355440),(92,35832419919300),(80,14764282788850),(96,50908743824400)]),(79,[(90,60145067264100),(92,89050205660450),(93,125334735565550),(95,6310129610050),(84,178463777787400),(94,941613104250)]),(80,[(93,86502262257250),(90,29379749694575),(91,32556188958300),(81,76911296700),(96,53346809691000),(84,77868833727650)]),(81,[(95,14776112390025),(96,88717252262800),(84,356779250019500),(81,8346305128700),(92,181238577994600),(91,3558354413775),(83,253466345727700),(88,53172469562590)]),(83,[(83,439856241325900),(96,220248170683450),(90,26942023398500)]),(86,[(86,7893720608970),(96,71965168655415)]),(90,[(90,2539842251100)]),(91,[(92,59440599043575),(93,40844284717425)]),(92,[(92,51928603586125),(96,86239648855450),(94,10261062830150)]),(93,[(96,362133526813975)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_40 : checkLeaf (((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) cert_40 = true := by decide +kernel
private def cert_41 : LeafCert := ⟨[⟨589,12,9342675285528844,1,[(93,1)],1,[(97,1)]⟩,⟨4450,2,9092216479241512,1,[(92,1)],1,[(96,1)]⟩,⟨5418,7,8032089870591324,5,[(71,10),(86,1),(41,2)],1,[(93,1)]⟩,⟨4390,6,2981920644993716,1,[(81,1)],1,[(96,1)]⟩,⟨3225,1,43100236209317256,1,[(96,1)],1,[(98,1)]⟩,⟨4932,0,542193723489648,1,[(90,1)],1,[(91,1)]⟩,⟨4390,7,490434785966500,1,[(81,1)],1,[(93,1)]⟩,⟨1613,12,28405182918335236,1,[(93,1)],1,[(80,1)]⟩,⟨2645,7,411758170054536,1,[(93,1)],5,[(71,10),(86,1),(41,2)]⟩,⟨1240,0,9060244887314148,10,[(70,20),(71,10),(83,10),(86,1),(89,2)],1,[(81,1)]⟩,⟨4394,7,4334810654355536,5,[(71,10),(86,1),(41,2)],1,[(93,1)]⟩,⟨1689,6,1740572819046268,1,[(96,1)],1,[(81,1)]⟩],[(0,[(93,47938555840575840)]),(13,[(93,50915545202291980),(97,11824202290801240),(95,11244210483243500),(94,1431202973150200)]),(14,[(91,3925160441229060),(88,2651826324563972),(98,14619991735140740),(89,2960864708533180)]),(15,[(97,2428383647561640),(94,1214191823780820)]),(16,[(93,32117150488328240),(97,21789724991194420)]),(17,[(88,1643989671932512)]),(18,[(97,5433669677132780),(98,7362636152315660),(91,9999201857250580),(96,8308231184596400)]),(20,[(89,7296507014457304)]),(22,[(86,7875434671452360),(89,17517297749726168)]),(26,[(92,8707444691365580)]),(29,[(96,2826861086497720)]),(30,[(97,28720171461994620)]),(38,[(93,57455570038331780),(86,3177824244899452)]),(43,[(96,17100267738007400),(86,3411622087169288),(98,13480202823873240),(87,703560053436748)]),(48,[(97,1214191823780820)]),(50,[(92,34243854276423420),(93,4663288722182480)]),(65,[(94,67137127021618700),(90,61438182465281200),(87,410851939562360)]),(67,[(92,322608060971399900)]),(71,[(90,193628452609969600),(95,41903802841889900),(96,2236417576247300),(92,423988459545009900),(94,98911032852062500),(97,79070333421434400)]),(77,[(89,3455760227637400)]),(79,[(92,683932910825600)]),(80,[(96,8656382117127100),(98,41267344703629250)]),(81,[(85,109180453944261675),(94,95128712686088000),(90,120464744072805250),(98,17210127365143000),(88,5336061144747530),(95,32810740548318900),(97,116555357959089150),(86,4150925223152935),(93,68710823487676900),(91,29606234138554200)]),(83,[(95,69054007590435100),(93,248552232055004600),(91,9354503717086300),(97,279275713076246300),(90,190256071522667600),(94,211923688830144800),(85,150925499222899700)]),(86,[(92,49534365095165810)]),(92,[(93,59533712948060250)]),(93,[(94,55994685939660450)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_41 : checkLeaf (((((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩]) cert_41 = true := by decide +kernel
private def cert_42 : LeafCert := ⟨[⟨4452,1,19687994877508210656282824,1,[(95,1)],1,[(96,1)]⟩,⟨589,12,707597224670245023538528,1,[(93,1)],1,[(97,1)]⟩,⟨1177,6,3680667445252796916865360,1,[(85,1)],1,[(81,1)]⟩,⟨1625,7,18473804126705540601900024,1,[(93,1)],1,[(81,1)]⟩,⟨1689,6,2494451032087400635532872,1,[(96,1)],1,[(81,1)]⟩,⟨2466,12,19609161651997955939255648,1,[(80,1)],1,[(93,1)]⟩,⟨1613,12,39218703274242417890573696,1,[(93,1)],1,[(80,1)]⟩],[(9,[(98,27104719478719265097959440)]),(10,[(92,269552579619951655373960)]),(13,[(83,8629533918384500229817520),(13,8822881419511329092250304),(16,5983129405201594593932544)]),(14,[(38,1692506979074738460989876),(79,42378341386652916792735200),(81,55772019831630709513301150)]),(16,[(99,4285498467276585486268810),(29,335787333926350092044712),(43,3862611784223644865400688)]),(17,[(81,45926930475558658886824200)]),(18,[(31,3039409607092548028443744),(38,13401440972537601782490048),(71,118478056891900521302862000)]),(19,[(29,1880567929271115107219796)]),(21,[(79,5239473820350403738278640)]),(29,[(93,75947528785104190521816480),(97,8060149858662656706199040),(86,10009217315668562904708758),(71,246015964668988928880763680),(81,53399633910634427622416490),(87,1764520556265154181932812),(98,48321746957631022078493610),(44,4922813387664517649780552)]),(30,[(81,8838704566950425121609160),(71,69428975621811473602866600)]),(31,[(97,58844707258620134342058960),(83,36802563985277509805557440),(72,15862300182325437053146320),(81,6010436999812418824406720)]),(38,[(91,15414144031645410247464000),(77,1158917883946675622314080),(94,3774195920994665513980040),(81,15987102996579310738865080)]),(43,[(94,20739940629065722355202840),(93,6095017868818472013926400),(71,47086228115523287179101600),(83,139368768679939394076311600)]),(48,[(79,57369163815286000132734600)]),(50,[(86,240835019267091978153928),(97,10553270190323821319018920),(92,15560255923240464585957880)]),(70,[(97,190522522066777182381709000)]),(71,[(91,167407618941229255420644600),(99,436485864814323088590935500),(92,673663133431497695501950600),(94,63047220727414216083924800),(76,16923489861414874713925800)]),(73,[(79,88511911526102064405117800),(99,40504253867501499707386600)]),(74,[(98,64930659552110322427122000)]),(77,[(98,21603052108198814681042200),(79,17572729072790367281168200),(99,39290585236483267027178350)]),(78,[(93,36193532733882918233737400),(99,67964171708183137354074900),(81,17644026324479631266924200),(92,10413309372065245115074600)]),(79,[(97,411973005427557559064057200),(92,64893356436014831389025400),(93,245279019087967398091829000),(94,103621416338199423345066100),(95,135527776381562177925303900)]),(81,[(99,269582745167666087298151525)]),(83,[(98,172709639777105309073025600),(99,208292767525508902319686650),(93,10058580941490980807069600)]),(86,[(98,26500700281717788716647460),(92,30984254619344225490008600)]),(87,[(99,4767705716968817283393540)]),(91,[(98,117427976871606401300014400)]),(92,[(99,27290295006160830703410325),(93,268214966685998511136656600),(98,135263199707461337030071100),(92,43797531972395069215291200)]),(93,[(97,77182528955112545978674900)]),(94,[(98,41073265545351409973792600)]),(97,[(98,65718188886860967289369600),(99,33222253206515599104462450),(97,54148310125314192375996900)])],[(⟨1,3,-15,3,20,0,3,1,-10,21,-30,-5,3⟩,288794387503183326846400),(⟨13,-1,29,-27,1,19,-1,13,-21,0,-4,-30,-1⟩,161144667782478797583200)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_42 : checkLeaf ((((((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩]) ++ [⟨1,-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1⟩]) cert_42 = true := by decide +kernel
private def cert_43 : LeafCert := ⟨[⟨2730,0,37515166288414259028,1,[(91,1),(99,1),(81,1)],5,[(43,2),(71,10),(83,10),(86,1)]⟩,⟨2466,12,25187620183061982780,1,[(80,1)],1,[(93,1)]⟩,⟨4452,1,23958584055576285588,1,[(95,1)],1,[(96,1)]⟩,⟨6450,2,5769988449455927610,1,[(81,1),(80,1),(98,1),(92,1),(93,1),(79,2)],1,[(99,1)]⟩,⟨1225,4,12223991633926260792,1,[(99,1)],1,[(81,1)]⟩,⟨1113,7,16061555962925948280,1,[(93,1)],1,[(81,1)]⟩,⟨589,12,12648944090384561412,1,[(93,1)],1,[(97,1)]⟩,⟨1625,7,19182520063405571142,1,[(93,1)],1,[(81,1)]⟩,⟨6438,4,11872622625511332498,1,[(81,1)],1,[(99,1)]⟩,⟨5460,0,13176235719028737540,5,[(43,2),(71,10),(83,10),(86,1)],1,[(91,1),(99,1),(81,1)]⟩,⟨2645,7,15477696029851167636,1,[(93,1)],5,[(71,10),(86,1),(41,2)]⟩,⟨4684,0,19440372290425466502,100,[(40,20),(43,20),(46,7),(71,100),(79,67),(81,67),(92,17),(93,100),(98,33),(99,50)],1,[(97,1)]⟩,⟨1613,12,16015018722254636736,1,[(93,1)],1,[(80,1)]⟩],[(8,[(98,15674611134006838520)]),(11,[(81,32735377565860385790)]),(13,[(31,2621563677275509452),(13,2267112021787285236)]),(14,[(31,9728294646988852320)]),(15,[(93,49694605727808344340)]),(16,[(29,7219110447899842620)]),(17,[(98,127572037582372140100)]),(18,[(99,17370095045902381950)]),(21,[(79,7055107619170954500)]),(24,[(71,39511422456289251720),(79,3821817575727571680)]),(29,[(97,124662001151068470780),(93,122274775467421241400),(98,101383804239279416490),(66,41422745577183684960),(90,30124935554186342070)]),(31,[(99,33858702620674887270),(94,51154480410163407000)]),(38,[(95,10839367650793178070),(87,670061113700745948)]),(43,[(43,35505267611519039676),(86,4004845679549924514),(83,305607833981650307100),(90,53772312352427861220),(97,44674733647349171040)]),(45,[(98,51476551182467870380)]),(47,[(99,17183378499789645480)]),(48,[(79,92979732254098326420)]),(50,[(93,72245317360355422770),(92,2387507294197983720),(51,7805298681650942280)]),(51,[(51,2471897300652941136),(98,144049160805571316780)]),(65,[(98,326209963698739186950)]),(70,[(93,21320568554792878650)]),(71,[(89,26556398101428488280),(96,305715992732066550750),(97,276958473506587403700),(99,26861940129442331400),(92,1291872471853423364850),(94,161720499804372605100)]),(78,[(99,322547734639254264450),(97,128677956790735945200),(92,285416901394524601500)]),(79,[(93,277682525049780594600),(97,426335129705243687850),(89,146162097654619207920),(90,672079790555214899700)]),(80,[(99,141779195867111565300)]),(81,[(95,175294187907668017650),(97,388480321086089433750),(92,131741138740771603050),(88,11935814148031040370),(96,387166654242779576925),(94,142903920794417898525)]),(83,[(96,26501072155993578750),(94,227319742440490393350),(95,197698175782753796850),(93,520102055165504641800)]),(86,[(99,11851521518449969095),(92,57724999637493767010)]),(87,[(98,2466233896068032860)]),(92,[(93,410008617102765099675),(92,450085550701913482425),(96,314072510515393184775)]),(93,[(95,160929255739143565125),(99,490692855334780500075),(93,131953008932332518600),(97,348908205011868064200)]),(94,[(94,16063940869229016075)]),(95,[(98,131890897738181304350)]),(97,[(98,367011393369142396175),(97,259544633900720278500)]),(98,[(98,205382595850347620700)]),(99,[(99,4119663249291915750)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_43 : checkLeaf ((((((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩]) ++ [⟨-1,1,1,-1,1,1,-1,-1,1,-1,-1,1,1⟩]) cert_43 = true := by decide +kernel
private def cert_44 : LeafCert := ⟨[⟨2629,7,313128528906696516,1,[(93,1)],5,[(43,2),(86,1),(80,5),(98,5)]⟩,⟨2730,0,1958057882432091180,1,[(98,1)],5,[(43,2),(83,10),(71,10),(86,1)]⟩,⟨1689,6,2638338663022972104,1,[(96,1)],1,[(81,1)]⟩,⟨5460,0,651884120614121512,5,[(43,2),(83,10),(71,10),(86,1)],1,[(98,1)]⟩,⟨1113,7,3581608363290052576,1,[(93,1)],1,[(81,1)]⟩,⟨4685,10,5172623334779559152,1,[(97,1)],1,[(80,1)]⟩,⟨4452,0,331883638926541468,1,[(95,1)],1,[(98,1)]⟩,⟨4452,1,2447718297632071828,1,[(95,1)],1,[(96,1)]⟩,⟨3250,8,1403265692145601960,1,[(91,1)],1,[(97,1)]⟩,⟨589,7,102458646510384424,1,[(93,1)],100,[(43,40),(80,100),(81,25),(83,50),(86,10),(87,3),(92,25),(93,25),(98,100)]⟩,⟨3157,8,2823436988764127320,1,[(93,1)],1,[(98,1)]⟩],[(0,[(93,20177646821165597660)]),(4,[(92,1086810220659576660)]),(11,[(98,1973041635708610670)]),(14,[(97,1158552430116445520),(87,102302861932676080),(92,6001099083061813120)]),(16,[(94,85246409342313440),(89,4745975262263402440),(97,31701871391331188840)]),(18,[(93,1298931316536432540)]),(19,[(98,4264145218548929290)]),(22,[(89,1482128991045656928),(98,23072687101608302695),(86,2411545654837972588)]),(23,[(87,47004714677745396),(97,1225641642490957380),(89,593878748916839880),(92,17861058892220246300)]),(26,[(97,2233415351110534760)]),(30,[(87,93321854536814800)]),(31,[(88,848752917426495172)]),(38,[(96,169935257069597500),(91,8155590945856381560),(90,2475257518810655800),(86,1077934628189738540),(88,1134973062617847804)]),(43,[(90,23117109924752919400),(87,706435539892035044),(92,4551127523718967360),(86,558506906606591800)]),(50,[(96,6881681222065056680),(93,2739706722902688760),(89,1048669613594345444),(98,13211220493273648335)]),(66,[(97,46904174599967088300),(98,12419236951208946400)]),(70,[(98,44868162819376383300)]),(71,[(89,17065113411611237960),(97,50351405523814432700)]),(72,[(98,17066066196337192325)]),(77,[(92,1674231731091034700)]),(78,[(97,34836106119827485200),(92,36903252068587483800),(89,8791871478918652540)]),(79,[(98,2132909325038758075)]),(80,[(93,6864267364775119650),(94,42437239332946122600),(90,26893983787841769950),(96,33906665093038101650),(92,2147386493195183500)]),(81,[(88,8227366511750482330),(92,6663949292848382600),(97,33711441193519293750),(98,877715583880029550),(95,10218234741816827050),(91,23250780805007640300),(94,2241998013956415000)]),(83,[(94,36375132074721624600)]),(84,[(98,2544431239142828625)]),(86,[(92,5128793725085063410)]),(87,[(97,272930617586456440)]),(92,[(93,27035242593842147600),(92,10297221275221628150)]),(94,[(98,1110356421847510025)]),(95,[(98,12530822948382406325)]),(97,[(98,71795052784437909200)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_44 : checkLeaf (((((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,-1⟩]) cert_44 = true := by decide +kernel
private def cert_45 : LeafCert := ⟨[⟨4394,7,468899636256326,5,[(71,10),(86,1),(41,2)],1,[(93,1)]⟩,⟨1240,0,4306985954734782,10,[(70,20),(71,10),(80,5),(83,10),(86,1),(89,2),(97,5)],1,[(81,1)]⟩,⟨1613,12,9811569497293190,1,[(93,1)],1,[(80,1)]⟩,⟨2645,7,316111705290568,1,[(93,1)],5,[(86,1),(41,2),(71,10)]⟩,⟨3225,1,13797976314277584,1,[(96,1)],1,[(99,1)]⟩,⟨4450,2,2422163087301892,1,[(92,1)],1,[(96,1)]⟩,⟨4390,6,1028738844567038,1,[(81,1)],1,[(96,1)]⟩,⟨5418,7,2814893037858264,5,[(86,1),(41,2),(71,10)],1,[(93,1)]⟩,⟨4685,10,2587535670893646,1,[(97,1)],1,[(80,1)]⟩,⟨1689,6,133959055556282,1,[(96,1)],1,[(81,1)]⟩],[(0,[(93,14419018991576760)]),(13,[(93,7139688460742750),(91,575925586612640)]),(14,[(98,5324026952991120),(97,12590933144351980),(91,8009498504502330),(99,7243356218016820)]),(16,[(86,794598379595724)]),(18,[(91,936591046924500),(88,116585191614276),(93,5757193513740240)]),(20,[(97,7230654898167470)]),(22,[(89,7454239695407208),(97,20758571853056510),(86,3565427297882890)]),(29,[(93,9943653757411770)]),(32,[(92,7386053157948520)]),(38,[(86,1451514883881766),(93,11691190019332890)]),(43,[(99,3811665106014040),(96,180332730155930),(86,522810589629328),(87,203950106829150)]),(50,[(86,317952332092010),(89,633783378974988),(92,7704972016871910)]),(65,[(94,29219830219948500),(90,17769662811875700)]),(70,[(97,82113551073337300)]),(71,[(87,375549687500900),(94,25665503097495250),(96,45702082956451900),(99,8870919524547300),(98,21148465350811150),(90,59457257534606800),(92,314277971497932200)]),(72,[(94,13427357757556050)]),(76,[(97,3057044093292750)]),(77,[(97,32362762340994250)]),(78,[(92,24110695949268500)]),(79,[(89,27533834898460),(94,951857432164650)]),(80,[(94,53148080554243950),(99,18827490757504275),(98,25834530940587875),(91,4698319892637250),(96,36736095272509325)]),(81,[(98,12496982757312625),(96,28503727048078975),(91,40240092980299300),(90,43837250621290225),(95,17464059185944800),(97,64006606921085125),(94,9447503634979850)]),(83,[(90,81830981670424300),(94,85387869116053900),(95,38427555030525650),(91,15849268867769200),(87,1433549863264400),(92,7902792632264200),(93,136798400194473600)]),(84,[(92,59088670784976250)]),(86,[(92,25159743576997700)]),(89,[(99,4302495310263810)]),(91,[(97,10614651898867775)]),(92,[(93,22311909164512550)]),(93,[(98,29723133996958050)]),(96,[(97,10901564331921450)]),(97,[(97,32022777729705400),(99,3928787602454825)]),(98,[(99,3330072792052875)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_45 : checkLeaf ((((((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,-1,1,1,1,1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩]) cert_45 = true := by decide +kernel
private def cert_46 : LeafCert := ⟨[⟨1689,6,1641169666256976,1,[(96,1)],1,[(81,1)]⟩,⟨5418,7,18487840876128,5,[(86,1),(41,2),(71,10)],1,[(93,1)]⟩,⟨1625,7,651454018531956,1,[(93,1)],1,[(81,1)]⟩,⟨6948,6,279838294372728,1,[(81,1)],1,[(99,1)]⟩,⟨1613,12,602943087161520,1,[(93,1)],1,[(80,1)]⟩,⟨4452,1,1276953071787036,1,[(95,1)],1,[(96,1)]⟩,⟨2466,12,459505684668348,1,[(80,1)],1,[(93,1)]⟩,⟨3250,8,3013193348122356,1,[(91,1)],1,[(97,1)]⟩],[(11,[(81,1388351387792160)]),(12,[(97,89899876999980)]),(16,[(99,1728862956278640)]),(17,[(97,3773295114810660)]),(18,[(79,573856888195440)]),(19,[(38,126703212664032),(78,238292112994200)]),(20,[(81,79029666468720)]),(29,[(92,395991680220445),(71,4301611235629560),(77,3133769089458600),(41,526240942415352)]),(31,[(77,718156725008760)]),(32,[(70,435090836721600),(92,1371966316411485)]),(37,[(92,58365807320780)]),(38,[(77,1231980179211720),(93,5562766619882460),(91,1619666476628580),(83,1058973322449240),(96,2929398603767820),(92,2061911248989960),(84,491526227847600)]),(43,[(86,1139705459283924),(43,740955293919000),(81,1291224538143900),(93,12137370076505160),(92,2324178117626340),(83,17900879539505760)]),(50,[(78,4624476964926120)]),(51,[(92,1243819724164090),(99,6649649971108380),(71,3778642235213280)]),(70,[(93,19000388970705600)]),(71,[(93,8154074069787600),(79,18118063735282800),(90,15361860964895100),(99,17087458066227000),(94,15952282491894300),(92,12458836852909325),(89,3239268938544240),(95,25026405887825100)]),(73,[(97,1678025507616450)]),(77,[(97,9438806995718850),(98,16931124290620800)]),(78,[(92,21311508801793925),(93,25990083451192500),(88,441360745923960),(94,5091670825718400)]),(79,[(81,16826258312100),(88,1037327686593120),(98,1072498365744300)]),(80,[(80,2857334903231400),(81,9759479121626850),(93,9583954407209700),(96,8463595825421100)]),(81,[(84,188196816816900),(97,16255789299763875),(92,3126489817858600),(98,2993830239346650),(95,2576950818534000)]),(83,[(99,33196985787323700),(97,30310365553891650),(89,331377726672360),(98,3315062590299000),(92,341814277728900),(83,31404940607428200)]),(86,[(86,216470543561244),(97,2137865808743370)]),(87,[(97,85171606477515)]),(91,[(97,3891347591126625)]),(92,[(97,10197106370420350),(92,8503604423571575),(93,10699892021856100)]),(93,[(99,14485856294150100),(97,9516252019039425)]),(96,[(97,1806117178115925),(96,78635208297600)]),(99,[(99,8980709744574000)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_46 : checkLeaf ((((((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,-1,1,1,1,1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩]) cert_46 = true := by decide +kernel
private def cert_47 : LeafCert := ⟨[⟨2729,2,139606289279740069484264,1,[(95,1),(77,2)],5,[(83,10),(71,10),(86,1),(92,5),(95,5),(43,2)]⟩,⟨5444,0,73215310242271088152746,100,[(43,40),(71,200),(81,25),(83,50),(86,10),(87,3),(92,25),(93,25)],10,[(77,20),(43,2),(70,10),(14,4),(15,2),(13,2),(92,5),(79,10),(95,25),(81,10)]⟩,⟨2466,2,225318167899059802118544,1,[(80,1)],1,[(79,2),(95,1),(93,1),(92,1)]⟩,⟨5412,6,44952668882981833372660,1000,[(42,133),(43,133),(71,2000),(77,667),(81,667),(83,667),(86,133),(87,27)],1,[(95,1)]⟩,⟨4464,2,87387783459816191077962,25,[(41,2),(95,20),(79,30),(77,30),(68,10),(15,6),(13,2),(92,25)],1,[(95,1)]⟩,⟨1194,0,268671088792165420061944,1,[(91,1)],8,[(76,2),(78,6),(70,6),(83,8),(95,5),(43,2),(92,1),(79,4),(81,4),(93,4)]⟩,⟨5444,5,50496698743135793219178,100,[(43,40),(71,200),(81,25),(83,50),(86,10),(87,3),(92,25),(93,25)],1,[(95,1)]⟩,⟨4436,5,324311865996422442295102,15,[(79,10),(95,5),(43,4),(83,10),(40,2),(15,4)],1,[(95,1)]⟩,⟨2645,7,27218500576479115662780,1,[(93,1)],5,[(86,1),(41,2),(71,10)]⟩,⟨1109,7,206151386331368350608004,1,[(93,1)],20,[(40,2),(95,25),(93,15),(14,6),(43,2),(81,20),(79,20),(92,20),(78,30)]⟩,⟨2730,0,54436983926218415085736,10,[(14,4),(16,1),(31,1),(43,6),(70,5),(77,25),(81,8),(92,5),(93,2),(95,25)],5,[(43,2),(83,10),(71,10),(86,1)]⟩,⟨6405,6,4664620417305754442522,5,[(95,10),(77,10),(0,2),(43,4),(81,5)],1,[(95,1),(69,2)]⟩,⟨4390,7,334422842003159858620740,1,[(81,1)],1,[(93,1)]⟩,⟨6468,5,130763297118004800821186,10,[(31,2),(43,10),(77,20),(81,5),(92,5),(93,5),(95,20)],1,[(95,1)]⟩,⟨4940,5,363504146668389063739226,5,[(92,5),(43,8),(95,20),(81,5),(77,20),(14,2),(93,5)],1,[(95,1)]⟩,⟨4932,0,250402391565094802199758,1,[(90,1)],1,[(91,1)]⟩,⟨1613,12,205964373935091335962558,1,[(93,1)],1,[(80,1)]⟩],[(0,[(95,1228265559998712185387600)]),(2,[(95,1413397831463639476214800)]),(13,[(83,862669555419557778321620),(85,478681474160068431528440),(90,122958167885809936309560),(93,2372970007489363873631710),(91,348552044850262008320400)]),(14,[(93,629310517912727719801950),(83,1014400328547720918600890),(84,53490834385271086402520),(94,1589387218001650365909700)]),(15,[(92,1189536509141782848394560)]),(16,[(84,672579191281412167501940),(94,155586655534653682240160),(87,598026042698424334062),(95,1148204462235977271066730),(88,101140242862128146217732)]),(17,[(93,475339468181422146429030)]),(19,[(95,1945752814360685677747610)]),(20,[(92,1096654172778122160138070)]),(25,[(87,5377944124400508871770)]),(26,[(83,1607995917372154301564790)]),(27,[(95,850030432100978337786740)]),(31,[(88,192735396781922165242044),(90,222601114636237563937780)]),(36,[(92,121847112247083345539980)]),(38,[(91,10281152694228272835520)]),(41,[(86,81579622377263405643058)]),(43,[(83,4123537508210627117773140),(90,2231316803308796650350800)]),(44,[(83,221606345957255084783210)]),(47,[(92,524419689862217766779390)]),(48,[(86,167316042988837170882010)]),(49,[(95,2567769716983685467707170)]),(50,[(92,852330541706440929211570)]),(51,[(89,45441882257724830784316)]),(66,[(91,3056583456300846236259050)]),(67,[(92,5440856652908308539111300)]),(70,[(94,6766403465883779318855800),(93,11300359629909163748543500)]),(71,[(85,4241232158368864261293150),(92,9132852944439713787054000)]),(73,[(93,3794723673062169610787150)]),(75,[(95,8329733933658652863390300)]),(77,[(84,9784928020712409534090900),(85,3973865128610019431381750),(90,4727741997591830396891300),(91,908275860268540422069800),(93,4068377244932602851481550),(94,10490308826656795850719100)]),(78,[(93,9683020012047420629746900),(87,56362296125134299803270),(91,8493212859560810000006600)]),(79,[(86,111843656274248604600230),(90,8473502573431178218808500),(93,469957345103852587188200)]),(80,[(94,120454200029613890350275),(91,614810541806915840375975)]),(81,[(91,958060468973781400174700),(94,1720409684742976955389975),(83,3187070001266801283758725),(95,1307290968994189607834675),(88,86443729811271355863110)]),(83,[(91,1872738525852509103989225),(95,7727660428843840934920950)]),(84,[(95,4556201627419030686395750)]),(85,[(92,312224580751469718826125)]),(87,[(87,1970092501598057428159)]),(93,[(94,2675226846465851001991300)]),(94,[(95,3379483515711780499436225)]),(95,[(95,5426290396938987111527275)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_47 : checkLeaf ((((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) cert_47 = true := by decide +kernel
private def cert_48 : LeafCert := ⟨[⟨1613,12,1384414778208,5,[(71,10),(86,1),(16,2)],1,[(80,1)]⟩,⟨3225,1,1996339959328,5,[(71,10),(86,1),(29,2)],1,[(94,1)]⟩,⟨1689,6,1090738340384,5,[(71,10),(18,2),(86,1),(83,10)],1,[(81,1)]⟩],[(8,[(81,2616721800)]),(10,[(81,560684756080)]),(12,[(91,3399582560)]),(13,[(91,237514830080),(81,3488364505650),(90,234115247520),(84,3749671513280),(82,1869983594160),(83,9638671518080)]),(14,[(84,2476029533120)]),(16,[(91,13866469760),(84,2651991893760)]),(29,[(86,486642565376)]),(30,[(81,691342239940),(83,4274770001920)]),(31,[(83,5132113525440),(91,10466887200),(86,268848364576)]),(32,[(91,3399582560)]),(38,[(81,2553372708570),(83,1984516879840)]),(41,[(86,780564428160)]),(43,[(91,7067304640),(94,10466887200),(84,2456750860080),(83,5123212359760),(86,235914786360)]),(65,[(93,64264098800),(90,1326238848000),(92,6926506008400),(91,1256906499200)]),(66,[(93,3495385053600)]),(67,[(81,13507866712000)]),(68,[(92,216913510000),(93,1804569434800),(81,17325011583750)]),(70,[(82,4753190794000),(81,5343273495200),(92,11551279220800)]),(71,[(85,30674283200000),(94,3172137936000),(87,769755452400),(92,66644225639200),(81,13613753998550),(93,2238334964800)]),(78,[(93,3482301444600),(87,5188753680),(92,13083609000),(86,158606896800)]),(79,[(92,3495385053600),(82,8422143659600),(86,158606896800),(87,39019207920),(81,4249745683700),(83,22959918977600)]),(80,[(87,16915227120),(81,2118331037350),(83,11479959488800),(82,7693373274400)]),(81,[(81,7847433893575),(92,12139734454875)]),(83,[(93,6341523522400),(92,15341104904400)]),(86,[(93,153519961100),(92,4892548435940),(87,145159411056)]),(91,[(93,1782358701200)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_48 : checkLeaf (((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,1,-1⟩]) cert_48 = true := by decide +kernel
private def cert_49 : LeafCert := ⟨[⟨1240,0,13111870724678808,20,[(13,1),(16,1),(18,1),(70,40),(71,15),(77,10),(78,10),(79,10),(83,5),(86,1),(94,20)],1,[(81,1)]⟩,⟨1613,12,66677963237766554,5,[(71,10),(86,1),(16,2)],1,[(80,1)]⟩,⟨4900,6,3146343672888620,1,[(81,1)],1,[(94,1)]⟩,⟨1689,6,6697198056289380,5,[(83,10),(71,10),(18,2),(86,1)],1,[(81,1)]⟩],[(1,[(94,43684470390107630)]),(9,[(94,34520569783776340)]),(11,[(81,52054536929408550)]),(12,[(94,6567817758111810)]),(13,[(90,12517139346386170),(91,9008959554663770),(87,4417236240107538),(81,152162931584613930),(82,76602885487546460)]),(14,[(87,262758033310472)]),(15,[(83,3204385417428580)]),(16,[(84,70979758003296540)]),(19,[(81,62246894070372570)]),(20,[(94,51431683769499860)]),(26,[(82,5270995283082940)]),(29,[(81,9051525513268810)]),(31,[(93,1406073621993980)]),(32,[(81,51957907983341660),(82,36751801494434400)]),(33,[(82,2378252651699680),(94,34520569783776340)]),(38,[(86,9099029571559848)]),(40,[(82,18315710389702180)]),(43,[(90,12928049728879970),(83,178039282128753160)]),(44,[(94,27952752025664530)]),(47,[(83,3827112115155600),(81,50425468444618290)]),(48,[(82,6983201909628580)]),(51,[(83,16965013780679200)]),(65,[(83,359621199830215600)]),(66,[(93,78658591822215500),(91,3522555780796350)]),(67,[(94,669143902268214200)]),(68,[(83,35884623138775100)]),(70,[(93,314598295394245400),(91,41522241992522500),(82,445587874492862000),(84,812828489377192800)]),(71,[(81,1143557517708954950),(92,2023375008295754600),(85,1055515067007041100)]),(72,[(83,3113633488635100)]),(74,[(93,278736625662983500),(94,489333302353106400)]),(75,[(94,185583263159979100)]),(77,[(90,516622042003202650),(91,464637269725448850),(93,14051155170284050),(86,21080096624442900),(89,10666892976780020)]),(78,[(91,452059615341754200),(93,47755342824715650),(86,12994284123828710),(90,439404138975108150)]),(79,[(81,7662197693616850),(86,12994284123828710),(92,47755342824715650),(90,439404138975108150),(91,452059615341754200)]),(81,[(92,233023814400100125),(83,153151901889973150),(93,123136734499058950),(81,235211708204305025)]),(83,[(91,539397117013286400),(86,33462538730545160),(92,95698404883695650)]),(86,[(86,14368450507146016),(92,98635101543460055),(93,107241155205808350)]),(90,[(94,62239047426935975)]),(92,[(92,15451624498749925)]),(93,[(94,131688378059161025)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_49 : checkLeaf (((((extra_c2 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1,1⟩]) cert_49 = true := by decide +kernel
private def cert_50 : LeafCert := ⟨[⟨1386,12,7212491591605918456666076,20,[(16,6),(17,4),(18,2),(43,6),(51,6),(70,30),(72,40),(81,20),(86,1),(90,50)],55,[(78,30),(47,2),(83,60),(90,100),(86,1),(79,80),(16,28),(18,10),(71,80),(81,60),(15,12)]⟩,⟨4177,8,41415291778118836676619498,100,[(17,40),(18,13),(43,67),(46,13),(47,13),(50,13),(79,67),(81,33),(83,267),(90,200)],5,[(71,20),(86,1),(81,5),(16,2),(90,5)]⟩,⟨585,7,575061626726559966822850094,2,[(17,1)],5,[(90,5),(83,10),(71,10),(81,5),(43,2),(86,1)]⟩,⟨5418,6,35547911419627706618759676,25,[(18,2),(43,6),(47,4),(51,6),(71,10),(72,20),(81,25),(86,2),(90,40)],55,[(78,30),(47,2),(83,60),(90,100),(86,1),(79,80),(16,28),(18,10),(71,80),(81,60),(15,12)]⟩,⟨4460,9,427192225447945722196789342,20,[(90,60),(81,25),(18,4),(86,1),(78,40),(43,14),(47,2),(17,2),(46,8),(70,30),(15,2)],1,[(90,1)]⟩,⟨4186,8,145585394621626663008638082,25,[(47,12),(90,55),(18,8),(86,2),(17,2),(81,10),(43,20),(15,2),(83,60),(65,50)],10,[(16,10),(50,2),(51,1),(71,35),(78,15),(79,15),(81,12),(83,5),(86,1),(90,25)]⟩,⟨589,7,363782020096138416657047558,20,[(16,8),(90,5),(18,2),(43,2),(86,1),(67,20)],5,[(50,1),(72,5),(79,5),(81,2),(82,5),(83,5),(90,5)]⟩,⟨5700,8,511292044002557417909173934,25,[(16,8),(46,8),(50,2),(51,4),(71,60),(79,10),(81,10),(83,20),(86,4),(90,15)],1,[(90,1)]⟩,⟨1609,12,437537032049347917283110746,25,[(16,6),(17,4),(18,2),(51,6),(71,10),(73,20),(86,2),(90,15)],10,[(43,4),(83,10),(17,2),(90,25),(71,20),(78,10),(15,2),(81,15),(16,2)]⟩,⟨4436,9,393588285222242953620390754,25,[(90,15),(43,10),(76,20),(86,1),(83,30),(18,4),(47,2),(81,5),(15,6)],1,[(90,1)]⟩,⟨233,9,145597498215981359561176184,5,[(16,2),(17,4),(43,4),(51,1),(71,15),(78,5),(79,5),(81,8),(83,5),(90,20)],5,[(83,10),(43,2),(90,5),(71,10),(81,5),(86,1)]⟩,⟨1179,6,90927832806779735580672156,1,[(90,1)],1,[(81,1)]⟩,⟨1225,12,422752773803017240683199416,20,[(16,6),(18,6),(43,6),(51,6),(70,10),(71,20),(86,1),(90,30)],40,[(16,4),(17,2),(65,20),(15,12),(73,30),(83,30),(86,1),(18,4),(78,20),(81,45),(90,40)]⟩,⟨4692,0,525487384319193878468240786,25,[(46,6),(47,6),(66,20),(81,5),(18,4),(90,15),(86,1),(43,4),(15,2),(83,50)],20,[(16,6),(18,6),(43,6),(51,6),(70,10),(71,20),(72,40),(81,20),(86,1),(90,50)]⟩,⟨4418,7,142196237163920366561117476,5,[(43,4),(17,2),(18,2),(90,10),(83,10),(65,10),(51,2),(81,5)],40,[(66,30),(81,25),(16,10),(18,4),(86,5),(78,80),(68,30),(90,80),(46,16),(83,20),(73,10)]⟩,⟨139,8,132942562284429145176725038,1,[(90,1)],5,[(79,10),(71,10),(81,5),(90,5),(70,10),(16,2),(83,10),(86,1)]⟩,⟨4708,0,387059651827488083983707898,2,[(16,1),(70,4),(79,4),(81,2),(90,2)],1,[(72,2),(90,1)]⟩,⟨681,6,29265133633153520624495910,10,[(16,3),(17,4),(18,1),(43,1),(51,1),(71,17),(78,10),(79,10),(81,12),(83,3),(90,20)],5,[(83,10),(43,2),(90,5),(71,10),(81,5),(86,1)]⟩],[(0,[(90,1934565704992515975147217510)]),(2,[(90,1991988479515451077104615110)]),(13,[(78,5478059238289929482710220840)]),(14,[(87,14760731790012202168870776)]),(15,[(86,277862538669842414725839468)]),(16,[(77,1319423322025850806338550560),(87,62797383127906898830663632),(84,1744529410062811731236521220)]),(17,[(80,790766061236994294810849230)]),(18,[(87,53479502601750111796315358),(77,2437356062547198308298515320)]),(19,[(81,381157937549044329158068630),(79,3258590446606820301485308640)]),(23,[(80,1047750027687357263570702080),(88,149936128634073446657012928)]),(25,[(86,38423522304267123782165008)]),(26,[(82,1122789987254444471392209880),(90,1427029253366042023897139150),(80,2288181016937406475627253830)]),(27,[(79,3339678039628335213023885300)]),(29,[(78,828457669613063428704923540)]),(30,[(87,5314779455032953514197652)]),(32,[(80,352384291144559562571944050),(86,438803559977632387856256)]),(33,[(82,908048340102386180282624500)]),(34,[(82,57252097384590844020984580),(78,2908604492915302873837224720)]),(35,[(81,1143098310707467065151217270),(83,93923030120657677350358340)]),(39,[(90,913598174896440116702463920)]),(40,[(90,499256770681950250419460280)]),(41,[(81,1862755392134703300484454630),(78,2649118655062366685633723860)]),(42,[(83,1244803079354364418565642500)]),(43,[(84,2361585450480682885296027020)]),(44,[(81,2897215178796127691909932830)]),(45,[(82,1519686686231925981404141680)]),(47,[(79,1109739537467163030627013160)]),(48,[(82,2286169828543671713947237760)]),(50,[(87,72250109712993311528140030),(79,4680552818246023967096483400),(83,1952353105690669788128502980),(84,1111145843317141402956011940)]),(51,[(90,2518806553104285650422511640),(78,2446605908607496689865517700)]),(54,[(83,21109775783015151224756274600)]),(66,[(80,7928674662432554433278507700),(83,15046257247187491749759003500),(78,13709108757171580471061631400),(79,3652548915562995827709231100)]),(67,[(81,4117037149862487440675333600)]),(70,[(80,3700291676605939552486779650)]),(71,[(81,16603601372455241725380854700),(85,24086728459671747492909292450)]),(73,[(80,317283466143004974797967550),(82,18075485874096071975603432400)]),(74,[(81,8613983873617962353791984650)]),(77,[(79,11434542539450942054389588300),(90,15481339455703937038364272000),(78,4801678846332600614360247700)]),(79,[(81,5833692656308076978222457350)]),(81,[(85,3578035968470533226221129475),(90,8494371912872322514727063175)]),(83,[(90,6684711800956533899949936100),(85,218277667254716379897750200)]),(84,[(90,11192123773297450373824674650)]),(85,[(90,7876923790358527505177515725)]),(90,[(90,4678218905100769529090822625)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_50 : checkLeaf (extra_c2 ++ [⟨-1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) cert_50 = true := by decide +kernel
theorem solve_c2 (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hctx : ∀ v ∈ caseForms 7 6 3 4, 0 ≤ evalV v w) : Sol w := by
  rw [← extra_c2_eq] at hctx
  refine split_lin_pos _ ⟨1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩ ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
  ·
    refine split_lin_pos _ ⟨-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩ ⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
    ·
      exact leaf_sound _ cert_30 w hnn hsum hbase hctx check_leaf_30
    ·
      refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
      ·
        refine split_lin_pos _ ⟨1,-1,1,-1,-1,-1,1,-1,-1,-1,-1,-1,1⟩ ⟨-1,1,-1,1,1,1,-1,1,1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
        ·
          refine split_lin_pos _ ⟨1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,-1⟩ ⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_31 w hnn hsum hbase hctx check_leaf_31
          ·
            exact leaf_sound _ cert_32 w hnn hsum hbase hctx check_leaf_32
        ·
          refine split_lin_pos _ ⟨1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,-1⟩ ⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_33 w hnn hsum hbase hctx check_leaf_33
          ·
            refine split_lin_pos _ ⟨1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,-1⟩ ⟨-1,1,1,-1,-1,1,-1,-1,1,-1,1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
            ·
              refine split_lin_pos _ ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,-1,1⟩ ⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
              ·
                exact leaf_sound _ cert_34 w hnn hsum hbase hctx check_leaf_34
              ·
                refine split_lin_pos _ ⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                ·
                  exact leaf_sound _ cert_35 w hnn hsum hbase hctx check_leaf_35
                ·
                  refine split_lin_pos _ ⟨-1,1,-1,1,1,1,-1,1,-1,1,1,1,-1⟩ ⟨1,-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                  ·
                    exact leaf_sound _ cert_36 w hnn hsum hbase hctx check_leaf_36
                  ·
                    exact leaf_sound _ cert_37 w hnn hsum hbase hctx check_leaf_37
            ·
              exact leaf_sound _ cert_38 w hnn hsum hbase hctx check_leaf_38
      ·
        refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
        ·
          refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_39 w hnn hsum hbase hctx check_leaf_39
          ·
            refine split_lin_pos _ ⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩ ⟨-1,-1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
            ·
              refine split_lin_pos _ ⟨1,-1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩ ⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
              ·
                exact leaf_sound _ cert_40 w hnn hsum hbase hctx check_leaf_40
              ·
                refine split_lin_pos _ ⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩ ⟨-1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                ·
                  refine split_lin_pos _ ⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩ ⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                  ·
                    exact leaf_sound _ cert_41 w hnn hsum hbase hctx check_leaf_41
                  ·
                    refine split_lin_pos _ ⟨1,-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1⟩ ⟨-1,1,1,-1,1,1,-1,-1,1,-1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                    ·
                      exact leaf_sound _ cert_42 w hnn hsum hbase hctx check_leaf_42
                    ·
                      exact leaf_sound _ cert_43 w hnn hsum hbase hctx check_leaf_43
                ·
                  refine split_lin_pos _ ⟨1,-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,-1⟩ ⟨-1,1,-1,1,1,1,-1,1,-1,1,1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                  ·
                    exact leaf_sound _ cert_44 w hnn hsum hbase hctx check_leaf_44
                  ·
                    refine split_lin_pos _ ⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩ ⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                    ·
                      exact leaf_sound _ cert_45 w hnn hsum hbase hctx check_leaf_45
                    ·
                      exact leaf_sound _ cert_46 w hnn hsum hbase hctx check_leaf_46
            ·
              exact leaf_sound _ cert_47 w hnn hsum hbase hctx check_leaf_47
        ·
          refine split_lin_pos _ ⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,1,-1⟩ ⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_48 w hnn hsum hbase hctx check_leaf_48
          ·
            exact leaf_sound _ cert_49 w hnn hsum hbase hctx check_leaf_49
  ·
    exact leaf_sound _ cert_50 w hnn hsum hbase hctx check_leaf_50

theorem valid_c3 : ValidOrder1241 7 6 4 3 := valid_base.swap_ca.swap_c.swap_a
def extra_c3 : List Vec13 := [⟨0,0,0,0,0,0,-1,1,0,0,0,0,0⟩,⟨0,0,0,-1,1,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,-1,0,0,1,0,0,0,0,0⟩,⟨-1,1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩,⟨-9,1,1,1,-9,1,1,11,1,1,-9,1,1⟩,⟨-39,11,11,11,11,11,11,11,11,11,-39,11,11⟩,⟨-1,-1,-1,4,-1,-1,9,-1,-1,-1,-1,-1,-1⟩,⟨-6,4,4,-1,-6,4,4,-6,4,4,-6,4,4⟩]
theorem extra_c3_eq : extra_c3 = caseForms 7 6 4 3 := by rfl
private def cert_51 : LeafCert := ⟨[⟨5645,6,488334203611905694068882,100,[(14,20),(76,150),(81,25),(83,100),(86,10),(87,2),(91,25),(92,75),(93,50)],1,[(80,1)]⟩,⟨4394,7,2516626706380461547312062,5,[(65,10),(83,10),(79,10),(14,2),(86,1),(93,5),(80,5)],5,[(31,2),(93,5),(70,10),(86,1),(92,5)]⟩,⟨1194,12,4859266551177593980247835,100,[(14,40),(70,50),(71,150),(81,25),(83,50),(86,10),(87,3)],1,[(80,1),(92,1),(82,2),(93,1)]⟩,⟨5410,6,674207719334939214746025,100,[(41,40),(70,50),(71,150),(81,25),(83,50),(86,10),(87,3)],1,[(92,1)]⟩,⟨1689,6,430225917586890848981178,1,[(92,1)],1,[(81,1)]⟩,⟨3225,1,3383105912579785817895692,1,[(92,1)],1,[(69,2),(93,1)]⟩,⟨434,12,1215128694324879480902950,1,[(80,1)],100,[(31,13),(70,67),(81,17),(82,167),(83,100),(87,2),(92,100),(93,33)]⟩,⟨2709,6,49739929632883019703453,1,[(92,1)],5,[(71,10),(86,1),(83,10),(41,2)]⟩,⟨2226,0,2405996177956867196129718,1,[(80,1)],5,[(92,5),(93,5),(41,2),(83,10),(71,10),(70,10),(86,1)]⟩],[(1,[(92,3829028670367155023933160)]),(2,[(93,327008650562049835579970)]),(10,[(93,16193615374048332716986810)]),(13,[(91,631433031997246991454790),(87,208551857624618793210556),(80,8536076553667020060038335)]),(15,[(81,1483912536001621736285760)]),(16,[(92,5810234150958636244737155)]),(18,[(87,15820587961606792574414)]),(19,[(80,1235210674154345676549940)]),(21,[(86,1131731462454425276915926),(92,10073024735310256232256940)]),(24,[(83,1087634272625864196271990)]),(25,[(81,652844469717671597028040),(84,4392481193104178122701190)]),(26,[(82,1060278553639324290644570)]),(27,[(90,203564578713177816677390)]),(28,[(92,675867534262594704357395)]),(29,[(93,6231429411726087274754745),(91,1752795667891956664782200),(87,186034199927181283816150)]),(30,[(81,3849622630610217169860840)]),(31,[(91,7612523992735159993838505),(89,762706610611073274101538)]),(32,[(81,1361950113636267210452580),(86,1493712285524655985229072)]),(33,[(82,6185509898089453843956650)]),(35,[(83,6313184437561178712570540)]),(36,[(82,11082128337327764069363960)]),(37,[(92,3829028670367155023933160)]),(38,[(93,1718289960527900453760310),(92,675867534262594704357395),(80,7820223692364887433264140),(86,1009526965809453225296390)]),(39,[(83,9028541416654600930904970)]),(40,[(87,18980684002104905312202),(81,3112872090920539648625)]),(42,[(82,714250550715777230443250)]),(43,[(90,1391281309965850618180340),(86,1308469014422998946092059)]),(45,[(82,5994641455774090334955090)]),(47,[(87,178766047126464305279166),(81,1031353039486051366563355)]),(48,[(82,4592767528250618577700800)]),(50,[(86,372835063706107904010685),(89,782083832672157018602822)]),(51,[(83,7597213355257808181073910)]),(65,[(90,27912130662787668845274200)]),(66,[(80,5753954224247300206152675)]),(70,[(91,76125023470908111976760900),(82,93801044924715803250815800),(80,72984774426037598761586475)]),(71,[(85,69827709641504363809913575),(90,46354082259015713418886800)]),(76,[(93,35992416171855824861204625),(80,18028058395617375898035550)]),(77,[(91,41256297718618996092149050),(80,38168271033233131900774200),(93,13956065331393834422637100)]),(78,[(87,952088248942028145181075)]),(79,[(85,17141057472734461963895825),(81,31961700881320591629339725),(83,78865772097731711173762400),(84,99909237492920911102614650)]),(80,[(81,16452788014068577855639500),(80,9014029197808687949017775)]),(81,[(81,9855795736118883384493725)]),(83,[(91,7997301211158517240376775),(93,73104030671650035366054500),(85,9253468173102016442556425),(92,19788172265842001720038525)]),(84,[(92,14315253897964162551050650),(93,101981368479139011142329225)]),(90,[(92,3721020797371646244409825)]),(91,[(92,13624556718489394825517425)]),(92,[(92,5670007940784804408831500)]),(93,[(93,33065870168460186075795700)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_51 : checkLeaf ((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) cert_51 = true := by decide +kernel
private def cert_52 : LeafCert := ⟨[⟨4908,6,8785178097328342,13,[(83,8),(82,8),(92,8),(40,2),(79,6),(81,9),(78,8),(72,8),(77,6)],1,[(94,1)]⟩,⟨2645,7,315539331730636,1,[(80,1),(91,1),(82,2),(92,1)],5,[(83,10),(86,1),(41,2),(71,10)]⟩,⟨4390,6,10751506124353074,1,[(81,1)],1,[(92,1)]⟩,⟨4402,7,412414175117842,10,[(80,5),(76,10),(86,1),(41,2)],1,[(92,1),(83,2),(82,2)]⟩,⟨4394,7,2628397554703732,10,[(65,10),(41,2),(83,20),(80,5),(86,1),(79,10)],1,[(82,2),(92,1)]⟩,⟨1613,12,27030358039033962,100,[(16,13),(70,67),(81,17),(82,100),(83,100),(87,2),(92,67)],1,[(80,1)]⟩,⟨1177,6,5334539384591922,1,[(85,1)],1,[(81,1)]⟩,⟨2709,6,11351322625143260,1,[(92,1)],5,[(83,10),(86,1),(41,2),(71,10)]⟩,⟨1689,6,11429378217350108,1,[(92,1)],1,[(81,1)]⟩,⟨5418,7,8017331289688468,5,[(83,10),(86,1),(41,2),(71,10)],1,[(80,1),(91,1),(82,2),(92,1)]⟩,⟨2466,12,10654014386139110,1,[(80,1)],1,[(92,1),(82,2)]⟩,⟨5418,6,4739098724760482,5,[(83,10),(86,1),(41,2),(71,10)],1,[(92,1)]⟩],[(13,[(78,42711690063626440),(77,16158145233681280),(16,8347429924881400),(86,2474219761857138),(82,108280995910538060),(81,6854646496634070)]),(14,[(41,5768013317831552),(79,9302848328641980)]),(16,[(78,7753086098724900),(16,8818947539105332)]),(17,[(83,82427904195394040)]),(18,[(18,4328472605019820)]),(19,[(79,15132823563466620)]),(29,[(92,85666347246817670),(71,185577681281848480)]),(31,[(81,21331984095446780),(92,98948585664754820),(80,7327562122996140)]),(32,[(82,47028540876665040)]),(38,[(92,4331084831031690),(83,52094496091755520)]),(39,[(71,2185192708473020)]),(40,[(79,4108320490524200)]),(41,[(41,7398535060203908),(93,46693690075444810)]),(43,[(71,142271237972676360),(86,8391369824957782),(80,26708657264797570),(94,58935209700463890),(77,71040138246765680),(90,12411656573286600),(81,62438117802216200)]),(47,[(71,98610934764499200)]),(50,[(94,4939296690298310),(79,4573786976051260)]),(51,[(83,20006692163627300),(51,3265339742417832)]),(65,[(94,195544560678036650)]),(66,[(79,117050235917023900)]),(70,[(80,372920055033756600),(71,58243208975924600),(83,250636793101389200),(91,79001516352065150)]),(71,[(89,52040061853185720),(93,83679206464531850)]),(72,[(79,65720786345533100)]),(76,[(82,335352636388500000)]),(77,[(80,116100245445810500)]),(78,[(94,377843123310055250),(78,149450631940516600)]),(79,[(92,26716245259515650),(81,11132928909428400),(82,338183641260790400),(86,38514673145779410),(83,464227715272951700)]),(80,[(82,85252313099634050),(91,26067862011901125),(92,42219264565209100),(93,78660491273700275),(81,148192305591816125),(87,2620115673953730),(83,80470229452992050)]),(82,[(82,89562672368474600),(94,443563281853312000),(89,27511709823662820),(83,647939285995120000),(92,85598082964460200)]),(83,[(86,15625129315738330),(94,107681795389296650)]),(89,[(94,25488868027770800),(89,1599951679245772)]),(91,[(92,62237391519125775)]),(94,[(94,138054312087469450)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_52 : checkLeaf (((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,-1,1,1,-1,1,1,-1,1,1,-1,-1,1⟩]) cert_52 = true := by decide +kernel
private def cert_53 : LeafCert := ⟨[⟨6434,6,177870383779756,1,[(81,1)],1,[(92,1)]⟩,⟨3217,1,82931765072358,1,[(92,1)],1,[(94,1)]⟩,⟨4402,7,119410050804648,10,[(76,10),(86,1),(41,2),(80,5)],1,[(92,1),(83,2),(82,2)]⟩,⟨2466,12,100670788343560,1,[(80,1)],1,[(92,1),(82,2)]⟩,⟨5418,7,45581234887638,5,[(41,2),(83,10),(86,1),(71,10)],1,[(80,1),(91,1),(82,2),(92,1)]⟩,⟨3225,1,1185946765097078,1,[(92,1)],1,[(94,1)]⟩,⟨6434,7,260044905508598,1,[(81,1)],1,[(92,1),(82,2)]⟩,⟨5708,0,252970219552288,100,[(65,29),(70,57),(71,257),(76,29),(81,14),(83,200),(86,23),(91,86),(92,14),(94,14)],1,[(80,1)]⟩,⟨4390,6,75353178412378,1,[(81,1)],1,[(92,1)]⟩,⟨2645,7,271265105605168,1,[(80,1),(91,1),(82,2),(92,1)],5,[(41,2),(83,10),(86,1),(71,10)]⟩,⟨5418,6,88811976966806,5,[(41,2),(83,10),(86,1),(71,10)],1,[(92,1)]⟩,⟨4394,7,40136048310446,100,[(41,29),(65,53),(76,53),(80,27),(83,160),(86,8),(89,8),(94,27)],1,[(82,2),(92,1)]⟩,⟨1613,12,910510024171890,125,[(16,20),(65,50),(70,50),(82,100),(83,100),(87,3),(92,75),(94,25)],1,[(80,1)]⟩,⟨2709,6,118524627981718,1,[(92,1)],5,[(41,2),(83,10),(86,1),(71,10)]⟩,⟨1689,6,101043308702272,1,[(92,1)],1,[(81,1)]⟩],[(13,[(82,1926390944865040),(31,229900899037684),(91,245811135938700),(92,177104084496250)]),(14,[(82,687682018470160)]),(16,[(86,140968298572310),(79,687682018470160),(29,67498007040724),(82,1305946943250280)]),(18,[(83,2936632785149680),(31,79194542212928)]),(22,[(82,985059069901020)]),(29,[(87,23569433633076),(43,98324454375480),(92,133117916311130)]),(31,[(94,343841009235080),(81,160274656863020),(92,1002582623135140)]),(38,[(89,37417534240840),(83,921692283934540)]),(41,[(49,580500969816490),(86,19911880330233),(48,512132400197352),(94,1280331000493380),(76,2234680450573430),(81,356028574214895),(90,1617190083359535),(93,1268665252674155)]),(43,[(94,376765892061890),(92,933410307590890),(86,136837892843598),(81,108463486218820),(82,511564811746880),(68,1026260524341200),(80,617170263308860),(91,617170263308860)]),(47,[(71,510893422997640)]),(50,[(89,34384100923508),(82,687682018470160)]),(51,[(65,65849765653620)]),(65,[(91,4587500349807650),(71,11584371609228800)]),(70,[(91,13134185045829550),(71,8647848758894500),(80,8631452292514900)]),(71,[(94,4932583281526700),(81,38267318197150)]),(76,[(91,395364623685900)]),(78,[(83,630712546538500)]),(79,[(83,182174855167700)]),(80,[(94,308199156481975),(80,2690707821075575),(81,10430092614093400),(92,9551315016315650),(82,3161342238001000)]),(81,[(91,5917054541442025)]),(83,[(86,1243687275425870),(89,772987136066980),(83,13115069218423900)]),(87,[(89,4874509430584)]),(89,[(89,223859247023516)]),(91,[(92,14735048346623850),(94,2601949331385800),(91,273737611485075)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_53 : checkLeaf (((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,1,-1,-1,1,-1,-1,1,-1,-1,1,1,-1⟩]) cert_53 = true := by decide +kernel
private def cert_54 : LeafCert := ⟨[⟨5444,5,2288208781039751188619704,1,[(90,1)],1,[(93,1)]⟩,⟨4908,6,3326516702169934612809072,5,[(43,3),(83,5),(93,10),(81,5),(40,1),(15,1),(77,15)],1,[(93,1)]⟩,⟨6436,0,9856047251118438956016974,1,[(81,1)],1,[(70,2),(93,1)]⟩,⟨5460,1,16202899448393802210604578,5,[(86,1),(71,10),(43,2)],5,[(77,30),(93,25),(13,2),(81,5),(14,2),(43,6),(92,5)]⟩,⟨6468,0,1809400996826342361557408,5,[(31,1),(43,5),(77,10),(81,2),(82,5),(93,10)],1,[(69,2),(93,1)]⟩,⟨4420,5,20572647192412865770710676,1,[(90,1)],1,[(93,1)]⟩,⟨4456,2,16563007415824144301767712,20,[(40,2),(78,30),(43,2),(92,5),(14,6),(79,20),(93,5),(82,30)],1,[(93,1)]⟩,⟨4417,2,15401017956436819737949124,5,[(43,1),(92,5),(0,1),(16,1),(93,5),(79,5),(78,5)],1,[(69,2),(93,1)]⟩,⟨6306,2,3449269191856525947224388,1,[(71,2),(81,1),(91,1),(92,1),(77,2),(93,2)],1,[(78,2),(93,1),(82,2)]⟩,⟨4436,0,13400283103445104255480062,15,[(76,20),(78,10),(41,2),(43,2),(13,4),(93,5),(15,2)],100,[(13,20),(69,100),(70,50),(71,150),(77,100),(81,75),(83,150),(87,3),(92,50),(93,150)]⟩,⟨2466,2,1395874556903999847418890,1,[(80,1)],1,[(93,1),(82,2),(79,2)]⟩,⟨1689,6,10118920253360225217791752,1,[(93,1)],1,[(81,1)]⟩,⟨1109,7,15608045963862428735895112,100,[(13,30),(66,50),(70,50),(71,50),(86,5),(87,3)],20,[(40,2),(79,20),(82,30),(81,20),(43,2),(78,30),(14,6),(93,25),(92,5)]⟩,⟨2729,1,3478623220682960514841156,5,[(77,30),(93,25),(13,2),(81,5),(14,2),(43,6),(92,5)],5,[(86,1),(71,10),(43,2)]⟩,⟨4390,10,42094708555792086588991074,1,[(81,1)],5,[(77,30),(71,10),(13,4),(83,10),(43,6),(81,5),(93,30),(92,10)]⟩,⟨1613,12,28596128814713641648743870,5,[(83,10),(86,1),(16,2),(71,10)],1,[(80,1)]⟩],[(1,[(93,12921985022177812554881390)]),(8,[(93,311217257119231732763859790)]),(9,[(80,20896190854317783674937550)]),(10,[(93,224686757765708029758177630)]),(12,[(93,292840119333217877831793030)]),(13,[(88,21159271555002952544074836),(80,128217606022026927556992390),(91,38134604128913883696798220),(85,224476200792054166975268210),(87,2534626377524236974336446)]),(14,[(80,54719582040505409373866890),(88,27557425773400984771620812),(91,79655966943047762246141480)]),(16,[(91,95668610234097181115955910),(84,89815353327912370695670460)]),(17,[(83,74192929086119053019273320)]),(19,[(93,137107863252206647086729730),(81,53936612626124228981068630)]),(24,[(92,128509956694765668554462815),(81,105393552205244639662460800)]),(25,[(86,3654233788296289580605422)]),(26,[(92,7645193149865682637650455),(86,7050157196600638689109440)]),(27,[(90,7149794935120751188659790),(92,36903203559276457342000850)]),(29,[(90,142903503545723844783930680)]),(31,[(85,35273678646832347885582180)]),(33,[(82,20441090904932479878566320),(92,38577311698348507587201530)]),(35,[(83,58515104609548124260504220)]),(37,[(80,6274578980362562550833580)]),(38,[(81,31514991442605201656964870),(93,59714824694979040788951300),(80,34631329234607890163535990)]),(39,[(83,72705240917162100071516580)]),(40,[(81,38587476715852559864073940)]),(42,[(81,222368196370498723129439210)]),(43,[(90,154724468445655372508636070),(84,74998974747112980160486200)]),(44,[(83,61247644012953233358031200)]),(45,[(82,55677698472864363627157080)]),(47,[(91,454239492676157974391490)]),(48,[(92,116617541517660651266677090)]),(50,[(87,800871694856878150945268),(89,2636166357213126202918460)]),(51,[(83,44540874408720832313136620),(90,1535735278310130562494810)]),(61,[(82,169118282605213583473194400)]),(70,[(91,237310119210522094884727250),(80,319113052660959031729742000)]),(71,[(92,338388638556390167895217075),(85,1241210610410633659276619200),(90,383554714099999378571358500),(81,369071351978442066831616900)]),(73,[(92,339885176338674666235328300)]),(74,[(92,51855600748426548316158700)]),(76,[(80,74161615102342548778501650)]),(77,[(81,1131303194385952633060175650),(85,1842277032971312158886437350),(92,547151203240843166553852200),(83,51118622165779573880572500),(80,80301888062857440650602450),(90,436807890788645105873016600)]),(78,[(91,48756116223645266899901550),(92,99013601108780386067936275)]),(79,[(85,411147230467191437705136200)]),(80,[(80,60323266931303512903222875)]),(83,[(84,379685954363648447728000100),(85,1200175157674020870166032400),(91,151450727874626922716236800),(92,951536352779649984628197400)]),(84,[(93,9615044120949181862683750)]),(87,[(87,238015698707010146589056)]),(93,[(93,475246744991176755939946425)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_54 : checkLeaf ((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) cert_54 = true := by decide +kernel
private def cert_55 : LeafCert := ⟨[⟨1240,0,1376665574508,10,[(70,20),(71,10),(83,10),(86,1),(89,2)],1,[(81,1)]⟩,⟨2218,0,925391382840,25,[(83,20),(14,2),(67,20),(31,8),(86,1),(29,2)],4,[(68,2),(94,4),(71,12),(86,1),(81,1),(70,2),(83,2)]⟩,⟨1625,7,526834958016,5,[(18,2),(70,10),(86,1)],1,[(81,1)]⟩,⟨3225,1,4079056315080,5,[(29,2),(83,10),(86,1),(71,10)],2,[(81,1),(77,2),(94,1),(70,2)]⟩,⟨1613,12,1889911860048,5,[(86,1),(16,2),(83,10),(71,10)],1,[(80,1)]⟩,⟨1689,6,2524351010832,5,[(71,10),(86,1),(18,2)],1,[(81,1)]⟩],[(9,[(81,1063965715484)]),(13,[(81,651669507114),(87,77115948570),(84,12324677857740),(90,1110407467500)]),(14,[(83,46041389296200),(84,7808660639640)]),(16,[(84,2493461296290)]),(17,[(83,7580019099480)]),(20,[(86,2795646659856)]),(28,[(86,534904554000)]),(29,[(94,4626956914200),(82,3703097936880)]),(30,[(81,4970875519352)]),(31,[(84,19765656415590)]),(32,[(83,5408959185660)]),(34,[(82,5328292675440)]),(35,[(83,2285359816620)]),(37,[(82,16880216460)]),(38,[(83,4318994153700)]),(40,[(81,3857927894322),(82,9817497066780)]),(41,[(86,3174574084326)]),(43,[(86,1250994801810)]),(48,[(83,1645801257360)]),(50,[(86,14149692600)]),(65,[(90,17119429623000)]),(66,[(94,4490751621900)]),(68,[(89,222412515000),(81,28307044984265)]),(70,[(94,29598709300200),(82,60860414528100),(81,26657810595020)]),(71,[(91,10738563250200),(81,18097113816095),(85,95989112970300),(84,62875592373150),(93,35564066178600),(92,145253965004400)]),(72,[(94,2966148295800)]),(77,[(82,8848816003500),(84,4712571341550)]),(78,[(94,7076640663600),(83,3008582935800)]),(79,[(87,570647654100),(94,10042788959400),(86,2684640812550),(83,38620453285500),(81,8470250189760)]),(80,[(84,8053922437650),(82,8538370165800),(87,285323827050),(81,12537624424410)]),(81,[(83,23104213591140),(94,7693622970030),(81,4720338911260),(93,12637571975825)]),(83,[(92,54038008382400),(94,119309174847900)]),(84,[(92,20967253127625),(94,72576210690000)]),(86,[(92,3256029087435)]),(94,[(94,6545997805800)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_55 : checkLeaf (((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩]) cert_55 = true := by decide +kernel
private def cert_56 : LeafCert := ⟨[⟨1689,6,38400507142501065818,1000,[(18,255),(83,182),(86,36),(89,109),(96,364),(98,364)],1,[(81,1)]⟩,⟨5418,7,19254003914224968968,30,[(98,10),(94,5),(65,20),(41,8),(83,60),(86,2),(50,2),(80,5),(79,10),(89,2)],1,[(95,1)]⟩,⟨3217,1,14366675822995281754,1000,[(29,333),(51,67),(71,1000),(81,167),(86,33),(87,27),(94,167),(95,167)],1,[(83,2),(98,1)]⟩,⟨1240,0,32535152287242045742,10,[(71,30),(83,10),(86,1),(89,2),(92,10),(95,10)],1,[(81,1)]⟩,⟨4436,0,9090628544117617466,1,[(98,1)],1,[(96,1)]⟩,⟨5460,0,3124523667786515242,1,[(98,1)],1,[(96,1)]⟩,⟨2645,7,424619967647816754,1,[(95,1)],30,[(98,10),(94,5),(65,20),(41,8),(83,60),(86,2),(50,2),(80,5),(79,10),(89,2)]⟩,⟨1613,12,54711832658779134792,1,[(95,1)],1,[(80,1)]⟩,⟨2193,1,8854831454893578194,2,[(29,1)],1,[(98,1),(83,2)]⟩,⟨3225,1,59000228399722596656,20,[(80,5),(94,5),(95,10),(83,20),(50,2),(89,2),(29,4),(79,10)],1,[(98,1)]⟩,⟨2705,1,10078299126420796630,25,[(18,2),(29,4),(30,2),(38,6),(86,1),(96,5),(98,10)],1,[(83,2),(98,1)]⟩],[(13,[(96,122298953198356561700),(32,184347185207913028),(25,3242097767777734752),(95,186133051922286567320),(89,11757391875348190340),(31,10980115994153704548),(98,108177339443029631530)]),(14,[(76,16210488838888673760)]),(16,[(95,14785002315793838250),(87,195343304380739898)]),(22,[(86,23197838353395904856)]),(24,[(89,27054115893097560096)]),(25,[(80,25583171858627837690)]),(26,[(43,3179711836528234804)]),(29,[(87,283891865438476130),(96,31985609197950894650),(98,59438746108080953660)]),(31,[(86,11566917148264516030),(89,11573298168024923176)]),(32,[(71,15299001688490126360)]),(33,[(81,49243453969181964860)]),(38,[(86,25911424065744902548)]),(41,[(98,182906906564451492060)]),(43,[(88,17678740221376458028),(48,6421809604305969556),(92,117351483530579984070),(98,24003803602085510900),(90,53126481468200076530)]),(47,[(81,33271368763530470780)]),(50,[(92,98189615427155062470)]),(65,[(92,553150896240804069200),(88,111313577647873033120),(91,127915859293139188450)]),(66,[(91,13610967536140235500)]),(70,[(80,77556086213158557550)]),(71,[(88,97929512641376631380),(93,195478428174830434650),(96,849772076046771903050),(97,426897281241755543000),(98,91797143697808661450),(90,169393816115741927350)]),(76,[(91,51832849818263007050)]),(77,[(97,4342266406937322750)]),(78,[(97,1263388162403605800),(92,40526222097221684400)]),(79,[(97,53096237980666612850)]),(80,[(91,75860566450703866075),(80,49944141541572362550)]),(81,[(85,35534445451427809050),(93,101566824838440064925),(95,189834005067329150775),(96,183347879535790224750),(97,39930213014128735200),(90,21601176398328194875),(94,337790819885050158575)]),(83,[(88,237467466306284828940),(91,261075166647000344300),(85,209013115973822411750),(94,516840467379876666100),(92,1151976107712128952600),(93,185983908694468916050),(97,1400351498332786005800)]),(84,[(92,535488274321219752200),(91,6056134429377657500)]),(89,[(92,32409203652639430120),(98,9192382783094427760)]),(92,[(98,293547176879963898625),(95,501786375639678848575),(94,558845543896438756375)]),(96,[(97,154175510756594394650)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_56 : checkLeaf (((((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,-1,1,1,-1,-1,1,-1,1,1,1⟩]) ++ [⟨1,1,-1,1,-1,-1,-1,1,-1,-1,-1,1,-1⟩]) cert_56 = true := by decide +kernel
private def cert_57 : LeafCert := ⟨[⟨2730,0,1825931966106325112961356135613653299212,1,[(96,1)],5,[(86,1),(71,10),(43,2)]⟩,⟨4390,7,57374449333469504321313574181735064312,1,[(81,1)],1,[(95,1)]⟩,⟨1177,6,2146009812489925328163642876055150015848,1,[(85,1)],1,[(81,1)]⟩,⟨1625,7,21542430282946787325306690204974649252,1,[(95,1)],1,[(81,1)]⟩,⟨2466,12,857749089488330474900532208932844568928,1,[(80,1)],1,[(95,1)]⟩,⟨1613,12,1841365229206595524948397881584116187852,1,[(95,1)],1,[(80,1)]⟩,⟨2645,7,822382702685046876550091457249748629504,1,[(95,1)],5,[(71,10),(83,10),(86,1),(41,2)]⟩,⟨5460,0,2684408892094130573019902105671384983600,5,[(86,1),(71,10),(43,2)],1,[(96,1)]⟩,⟨1689,6,6536822497744374650181723486685355441424,5,[(18,2),(86,1),(71,10)],1,[(81,1)]⟩,⟨4452,0,550166751417887562736849629627973156764,1,[(93,1)],1,[(96,1)]⟩],[(9,[(92,145003262080642601809948175738031583980)]),(13,[(29,1837608543712152324340739788096398996096),(43,1616163302086216902811921262041850888232),(81,9639225831377782282764351863663912543460)]),(14,[(98,860926963690796544166141717312117483800)]),(15,[(79,518217626426815691694195825014967159120)]),(16,[(98,5587424415531263823642907788326083699020)]),(24,[(80,2955403164186336275907935212441638889080)]),(29,[(86,1051807479618425378083349776623834695928),(79,239923803755216069550083355127335450840),(65,6469435452631588104142057106639979004680),(71,7682951057236758778650144370990257640440)]),(30,[(43,1178222866382811078067080592683281541816)]),(31,[(96,19427786664367429510837701998499722370540),(65,15135649817100096287529668224735666571040),(86,2458713639847783634322255972149166014016)]),(33,[(98,80731885652488212985479810745749482340)]),(38,[(41,291535624823291660240860316678945173224),(71,6307023204409634660312872580819611429920),(97,42046305779227698165771348253425739080),(96,1281100531984143023288809897171927996080)]),(40,[(81,10157650765923666619479499079245542406560)]),(41,[(79,725466931534010830383227983379335919520),(98,3805180536334388062361045267612700740760),(71,47082321573340142838123365088998322754800),(83,2834287140153961415736167890246260648120)]),(43,[(80,5766969451428273138925123334665744847340),(95,4940931302900891072104041385680521282880),(92,5704876403599055413107954431627539118800),(76,24289634872443244518472455473334890503560),(86,1163962388437539455416070680474874018568),(96,7456381832090088499200722181151778568240)]),(71,[(79,109796704163733603610534329531384717720000),(97,47832457065365956613242494911752262536500),(80,29106770637107261029254191664221551626900),(92,16627453440541087168737736473598322015100),(98,3778311866033285618683676204232900269400)]),(77,[(81,3844667573439755726344506392254898522400),(79,2982497969470919131723301304724947469200),(98,11877720239198283540847558064012039559900)]),(78,[(92,5320088574451201799188843236691772254000),(79,8834894792405314329770001494727509955600),(81,49443187223163685835928036568984776592500)]),(79,[(97,1909383517982071425290697801300989155500),(81,21968313323692545560901462691801036322700),(87,2784780087148128560609278179965387757420),(92,564443709818289994526711568213981652600)]),(80,[(89,1479662082864550811522969197061799453240),(84,1707059336002159861605155238543225377400),(91,4565702260317163689445664700695735692650),(81,7715203511711470652054761865850224812650)]),(81,[(98,13716225607620320947347274314321099474000),(92,42488367378493204257391109745109676560450),(95,41621125483221386067633156736138969717050),(97,14563140248789068074465282491885443227300),(90,1901864946604529921193207220363611276000),(81,34272164385467740946272312755771078746925)]),(83,[(98,16020602743690555735540781818211101362900),(97,20224776621291229028199145952856188507700),(92,55762634059749627170931460785783696215900)]),(84,[(92,14865144766209319019166829790228915736500)]),(86,[(92,9741104618210217154411936419882896610800)]),(91,[(98,1904414662993006120668063659815401915000),(97,4308068245795914934092790377177918439500)]),(92,[(95,9357583453854893032182833760930313266150),(92,10092172069957887884361556310241871922200),(93,5991397870830410747282237280128625794450)]),(96,[(98,9862758683641438511156961054536974605000)]),(97,[(97,7793748189016480415709655233592341895275),(98,1509096133609180370301299030221411668000)])],[(⟨-5,-17,7,-16,30,12,12,-7,20,-16,-5,15,-11⟩,19061630992830374957940376280703369600),(⟨-10,-6,19,-30,20,-19,3,15,3,8,-4,-3,-6⟩,21182862221896439086064591548842221400),(⟨-8,1,-9,-3,-2,-21,9,-10,20,-9,29,30,1⟩,14589360099108903532722489221809457700),(⟨-4,5,-8,-4,1,4,8,-13,-4,-8,30,24,6⟩,9789340556819857650341175933535403700),(⟨0,7,-30,6,-22,16,-30,22,-3,15,21,-15,8⟩,2892057098046124443735696169490077200),(⟨-8,-7,3,5,12,13,30,-9,-12,-1,-18,23,-7⟩,2131234289695936676752671142134691200),(⟨0,6,-3,-9,-2,-17,-15,-3,16,-16,30,4,9⟩,61343671921595229194161911916014473100)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_57 : checkLeaf (((((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,-1,1,1,-1,-1,1,-1,1,1,1⟩]) ++ [⟨-1,-1,1,-1,1,1,1,-1,1,1,1,-1,1⟩]) cert_57 = true := by decide +kernel
private def cert_58 : LeafCert := ⟨[⟨1689,6,37937849104547802,5,[(18,2),(86,1),(71,10)],1,[(81,1)]⟩,⟨2645,7,6526076122126218,1,[(95,1)],1000,[(41,145),(50,55),(65,455),(78,364),(79,364),(83,1727),(86,55),(89,55),(92,318),(96,318),(97,318)]⟩,⟨2730,0,13698474597748290,1,[(96,1)],5,[(86,1),(43,2),(71,10)]⟩,⟨2466,12,1899591350601480,1,[(80,1)],1,[(95,1)]⟩,⟨1613,12,23381976572231214,1,[(95,1)],1,[(80,1)]⟩,⟨1673,6,7704117925090218,50,[(18,14),(71,10),(83,20),(87,1),(89,2),(90,15),(96,15)],1,[(97,1)]⟩,⟨2697,6,1971699461737518,100,[(18,13),(29,13),(38,15),(78,12),(79,12),(81,12),(83,100),(95,19),(96,19)],1,[(97,1)]⟩],[(0,[(97,70011832477723010)]),(1,[(92,50563976481911400)]),(13,[(97,21435419246174670),(89,2528825252852172),(95,96859503803241180),(91,9218605083801300),(87,346172465017734),(86,2463641181213798)]),(21,[(97,59920053584737760),(92,35656819845645990)]),(22,[(95,30461769368214870)]),(24,[(89,11250437737179960)]),(26,[(97,46590793296178190)]),(29,[(84,2912804376108600),(90,125166575129938710),(87,641887679509740),(89,16500069243601920),(96,49409810398832160)]),(30,[(97,63559980621498860)]),(31,[(87,202314217846440),(96,62022372324821100)]),(32,[(92,15571119995011030)]),(35,[(92,26818422421589250)]),(38,[(95,78414447414488670),(92,8036304548674160),(96,7264391742365100)]),(43,[(86,609645524983140),(90,76972001473907100),(96,70502000809986750),(88,1050952784223960)]),(45,[(92,21920351955550540)]),(66,[(91,1396758346030500)]),(71,[(84,486330435274969400),(88,72198350120751520),(96,91397956374186850),(90,32875491128129350),(85,193473373295592350)]),(74,[(92,189937977304952900)]),(77,[(97,175766050767485950)]),(79,[(97,199221768053413350),(92,86981610498913200)]),(80,[(95,31427062785686250),(87,279351669206100),(97,174615904434462125)]),(81,[(88,31396104823660080),(95,110859089073275550),(91,15364341806335500)]),(82,[(97,351025451859434600)]),(83,[(85,75162621911498750),(95,151052032683335550),(90,53885760779478850),(96,34672667262676600),(84,443832124497849200),(88,128931090697296520),(86,12300827271137580),(92,311167522452375750)]),(84,[(91,32125441958701500)]),(85,[(92,75711895020494000)]),(90,[(92,15873079901348775)]),(91,[(97,167737111765682425)]),(92,[(95,191818437065885050)]),(95,[(97,73640061259377825)]),(96,[(97,41730867659502000)]),(97,[(97,146236342213119450)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_58 : checkLeaf ((((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,-1,1,-1,-1,1,1,-1,1,-1,-1,-1⟩]) cert_58 = true := by decide +kernel
private def cert_59 : LeafCert := ⟨[⟨1613,12,544142047502221984,1,[(95,1)],1,[(80,1)]⟩,⟨2466,12,563349368293247872,1,[(80,1)],1,[(95,1)]⟩,⟨1689,6,3322062030612763136,5,[(86,1),(18,2),(71,10)],1,[(81,1)]⟩,⟨2645,7,223354262392663072,1,[(95,1)],5,[(71,10),(83,10),(86,1),(41,2)]⟩,⟨5418,7,162480561549971360,5,[(71,10),(83,10),(86,1),(41,2)],1,[(95,1)]⟩],[(1,[(95,942573653236429480)]),(5,[(95,591740413171805640)]),(14,[(38,46786633426308416)]),(18,[(91,660458597553779200),(38,13554775294607360)]),(19,[(96,1607900776689018040)]),(25,[(96,1568436126077432470)]),(28,[(95,1958865348287395600)]),(29,[(66,212851255302104000),(83,3571111260747635200),(71,3804351483628292720)]),(30,[(71,3376185120055802080),(85,73029223976159840),(86,145064769570494784),(81,1674990066644262320)]),(31,[(86,701411695691186176),(78,840324777910529600),(84,6702827165462299520)]),(32,[(71,321314418741003360)]),(33,[(71,8110777734791427360)]),(35,[(79,144358085200706560)]),(38,[(83,4349418789148819520)]),(40,[(95,1633047589713713520),(81,373134344075776320),(92,1771949048997517440)]),(47,[(81,967943111136346640),(71,3626981117141910800)]),(48,[(96,301928694185567730)]),(50,[(79,441710818426363680)]),(51,[(80,2893155416067936960),(76,503150477592660160),(65,184580899706076800)]),(65,[(92,4715270769782146000),(87,514159739881255440),(83,21373785174160629600)]),(66,[(95,1935649856371639400),(96,6705936908506773400)]),(70,[(83,23858899667161879200),(96,22869917839417802250)]),(71,[(84,2456299888838550400),(94,69590598928880065200),(90,54420605019373400),(92,25945405096225052600),(91,34587564494665289400)]),(72,[(96,8531148210443658800)]),(76,[(94,1944507035258027200),(96,10684917667313659750),(77,413704636064273600),(86,3449783981717913600)]),(78,[(91,93843960340313600)]),(79,[(85,1456689153638478000),(92,2316628506596786400),(87,284275732810616480),(83,17781271372898916000),(90,2654348876643287200),(93,733150201663946000)]),(80,[(95,4770717479637302000),(87,106409165500848320),(94,3257811039353030400),(81,4344272183914085000)]),(81,[(92,10071405257412829900),(84,16811318967004460400),(93,2546285409683906400),(96,7628150628806177025),(95,11050009944646269000),(94,6982357158460471000),(81,7460485918125355200),(83,14916171910879901200)]),(83,[(83,48626033315730502400),(92,11682633027178339800)]),(84,[(96,3236154708271469050),(92,14481016392682718600)]),(86,[(95,1917308305750955840),(92,1150509332841894580),(96,8289634605653761025),(94,5827659288519191760)]),(92,[(92,4984734775827455700),(95,19558436054445661400),(94,3765222499002110000)]),(94,[(95,603207126291274200),(94,1130209693208833600),(96,489900410689782300)]),(95,[(95,11004988101165634200)])],[(⟨7,1,-5,2,-3,-2,4,7,-19,27,-30,-15,1⟩,2273695866710400)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_59 : checkLeaf (((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,-1,1,1,1,-1⟩]) cert_59 = true := by decide +kernel
private def cert_60 : LeafCert := ⟨[⟨597,8,148525846380836764411368,5,[(86,1),(16,2),(71,10)],1,[(97,1)]⟩,⟨1613,12,2099275197927087358567016,5,[(86,1),(16,2),(71,10),(83,10)],1,[(80,1)]⟩,⟨589,7,1582830156587091557436322,15,[(16,4),(13,2),(86,1),(15,4),(83,20),(18,2),(97,10)],5,[(97,5),(86,1),(43,2),(80,5)]⟩,⟨93,7,594537918579048022136104,5,[(13,2),(71,10),(86,1),(83,10)],10,[(16,2),(81,5),(92,5),(97,10),(78,10),(96,5),(86,1)]⟩,⟨1364,0,2272394383795971406211360,10,[(13,2),(15,2),(71,10),(83,10),(86,1),(90,5),(96,5)],1,[(97,1)]⟩,⟨1689,6,5215309949258916537155412,5,[(71,10),(86,1),(18,2)],1,[(81,1)]⟩,⟨4716,0,873488364730501968810564,10,[(78,20),(15,2),(83,10),(97,25),(82,10),(81,5),(13,8)],1,[(96,1)]⟩,⟨4684,0,1154140094149018762861546,15,[(16,2),(83,10),(13,4),(97,35),(15,8),(86,2),(18,4),(43,6)],1,[(96,1)]⟩,⟨2730,0,2874004568809827116922138,1,[(97,1)],5,[(71,10),(86,1),(43,2)]⟩,⟨2133,8,4954062315895722165073536,10,[(81,5),(83,10),(97,10),(82,10),(96,5),(29,2),(13,8),(78,10)],1,[(97,1)]⟩],[(11,[(95,380716173992650726591890)]),(12,[(97,14210103224345464744600960)]),(13,[(95,13064399718946803327235930),(86,516692977226723425230254),(87,93320596010759778554248),(91,12079964837579486219019430)]),(14,[(95,1338146570305805815523960),(97,5423506740615091009223060)]),(17,[(90,656536391921415245997630)]),(18,[(97,5458603814155246152563490),(93,2618325455278314434761710)]),(21,[(86,2885562876744999484985114),(97,806836070103183292665360)]),(23,[(96,10451914549259422179249090),(85,58572744765238522584610)]),(26,[(92,933101302053735997815540),(97,4216250478656268882291610)]),(28,[(97,1297615487302261880860120)]),(29,[(90,3723300666432983510951950),(93,3401744845710706507526520),(88,3702086504017431904464836),(86,394177104504893464523466)]),(31,[(86,1838913264694040636594000)]),(32,[(95,2074010931257020757878900)]),(38,[(93,1719189289003866648131730),(85,346519987598105884286200)]),(40,[(92,363421545405249278541490)]),(43,[(91,1613855999963335701920050),(88,378487447147788291798136),(84,30294929501539562378482140),(90,6830380496351305530764070),(86,2281117912692414049636140),(89,1243225038297723511745548)]),(45,[(97,5321081386708675741960650)]),(47,[(95,5473525334977894431479490)]),(48,[(86,153202278503055289622854),(95,3629091139660687017866820)]),(65,[(87,1725401864841082234270320),(93,5181015712880627767615800)]),(66,[(96,5302295869237826537344050),(92,24179991700693183585166000)]),(67,[(92,15082007195417304929809800)]),(68,[(95,22793057388171564711517850),(97,11335676875160444192048600)]),(70,[(95,97116452833759565795473700)]),(71,[(90,18198611806225512744170150)]),(77,[(96,1228680652733345949814400)]),(78,[(94,4779136541092077468802400),(85,20407193693675048990147250),(95,38634744560936539689274900),(96,15660299060989444721466400),(90,46494576653649478592036350)]),(79,[(86,5996709161434188474192800)]),(80,[(87,757492344370524433372705),(93,3425487782749552116708775)]),(81,[(87,556968634326361330733110),(92,5657496140567829495900050),(94,11357208734056176873942650),(84,24174652951185499124646150),(93,8585851303996934615593200),(88,9966729844898670781943880)]),(82,[(84,82040817623335089307379500)]),(83,[(84,84725242107507697917839000),(93,4116688339246985636976300),(92,60604979645829100284523250),(91,8755618319357341892038550),(87,3992691541407526443789000),(90,28525281882273553003219700)]),(84,[(96,71893262106443920675223950)]),(87,[(96,491641039332335541269370)]),(88,[(92,6417231446715786524247270)]),(89,[(89,1225164065514812052177304),(96,984365139003607634999020)]),(93,[(97,5429663440960597050225150)]),(95,[(95,2420153544783739825532300)]),(96,[(96,7333875988936918656312550)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_60 : checkLeaf ((((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,-1,1,-1,1,-1,1,-1,-1,-1,-1⟩]) cert_60 = true := by decide +kernel
private def cert_61 : LeafCert := ⟨[⟨1240,0,23261406432,10,[(70,20),(71,10),(83,10),(86,1),(89,2)],1,[(81,1)]⟩,⟨1689,6,3982249392,5,[(71,10),(86,1),(18,2)],1,[(81,1)]⟩,⟨1113,7,50812679984,10,[(70,10),(82,10),(83,10),(86,1),(89,2)],1,[(81,1)]⟩,⟨1613,12,12455640120,5,[(86,1),(16,2),(71,10),(83,10)],1,[(80,1)]⟩,⟨1625,7,1306036688,5,[(18,2),(70,10),(86,1)],1,[(81,1)]⟩,⟨3225,1,61414608816,5,[(83,10),(86,1),(29,2),(71,10)],1,[(98,1)]⟩,⟨5708,0,13468160464,5,[(83,10),(86,1),(46,2),(71,10)],1,[(80,1)]⟩,⟨4677,8,5296887904,1,[(91,1)],1,[(94,1)]⟩,⟨589,12,28192812472,10,[(16,1),(13,3),(65,10),(86,1),(83,15),(98,5),(18,3),(71,5)],1,[(96,1)]⟩],[(2,[(94,210581360)]),(11,[(94,1541442320)]),(13,[(91,78552687840),(96,122387808840),(86,7736236640)]),(16,[(79,434403200),(86,7829848840)]),(18,[(96,18744250360)]),(19,[(94,147873440),(83,13944500240)]),(21,[(86,13982114608)]),(27,[(94,1271430160)]),(29,[(96,40834659360),(86,10967817168)]),(30,[(43,585158816)]),(32,[(97,1028493840),(81,7993080480)]),(40,[(97,1150632560)]),(43,[(98,1680098640),(73,2491390880),(91,975683280)]),(65,[(92,485088867450),(90,340989660000),(98,66789868200),(94,351089732400)]),(66,[(95,6703791600)]),(68,[(98,273548187000)]),(70,[(86,59672611680),(97,3633938000)]),(71,[(91,1948260068700),(88,194005032760),(96,1587684693100),(92,1093065908550),(95,1018095828200),(90,217387836600),(97,141030168400),(94,358553384200)]),(76,[(91,189338446000)]),(78,[(95,210877088400)]),(79,[(92,7314485200),(85,27258869000),(96,185899309200),(91,312644783000)]),(80,[(96,121146698200),(98,65943971500)]),(81,[(94,38960281800),(95,16630805400),(88,130296791680),(91,39965402400),(97,18142427600)]),(82,[(98,437808979850)]),(83,[(85,480347795400),(94,98364310600),(92,1099274945450),(87,40773340720),(98,218659977800),(95,397474070400),(90,139691695600),(93,59775159400)]),(84,[(96,140296802800),(92,523796250450),(98,40399805600)]),(86,[(95,120334474480),(96,152194874920),(91,173780115300),(92,39802266845),(87,919382376)]),(91,[(96,113645544100)]),(93,[(98,2028230600),(94,2652122000)]),(94,[(95,102918448600)]),(95,[(98,131420416325)]),(97,[(97,3114238600)]),(98,[(98,31366703500)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_61 : checkLeaf (((((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1,1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩]) cert_61 = true := by decide +kernel
private def cert_62 : LeafCert := ⟨[⟨1689,6,6664941518294445606,5,[(71,10),(86,1),(18,2)],1,[(81,1)]⟩,⟨1240,0,1895102791683306942,100,[(13,6),(18,6),(29,6),(70,200),(71,92),(77,31),(78,31),(79,31),(83,62),(86,8),(89,3),(98,62)],1,[(81,1)]⟩,⟨6948,6,163422931457496106,1,[(81,1)],1,[(98,1)]⟩,⟨1613,12,15847435694817345058,5,[(86,1),(16,2),(71,10),(83,10)],1,[(80,1)]⟩,⟨589,12,1531147751555499440,25,[(16,4),(13,6),(86,1),(83,40),(18,2),(73,20)],1,[(96,1)]⟩],[(9,[(98,3973269970033479830)]),(11,[(83,8546595666411036960),(99,5743278105779153450)]),(13,[(91,43354963233506036255),(96,32466886824068411825),(86,247294780092803982),(88,330440476909889522)]),(14,[(98,527291959494583250)]),(16,[(97,1062157875159226780)]),(18,[(95,9157614841479444010),(81,10602282416527476950)]),(19,[(96,554060466592930660),(31,152552383844195808)]),(25,[(96,10589810997272570030)]),(29,[(90,38475728568200105930),(94,31703747909375170750),(98,12183901554584011780),(45,926258243215436736),(88,526606822913082912),(77,10274223932670161200),(42,590427338332373168)]),(30,[(76,9467815559438612420),(81,7301390111165993700)]),(31,[(90,381380959610489520),(86,2302060014808029652)]),(32,[(83,6411631375483652120),(96,1915614297690405180)]),(33,[(99,2558426964148458840)]),(37,[(99,2580951338599754950)]),(38,[(67,17934837427990133200),(71,3595182822865726620),(73,2521183259625025600)]),(39,[(81,5277927130240464700)]),(43,[(86,2057016796936283402)]),(47,[(71,40732626776442337440)]),(49,[(96,12462740849499067270)]),(50,[(83,24486437335422322920)]),(65,[(98,4085573286437402650)]),(66,[(95,76626173290097532200),(96,78917725849147804300)]),(68,[(95,12550670934708058900)]),(71,[(99,310713236794223070350),(92,438400721825007246250),(94,21565958868810946150),(90,18571999309428468750),(98,168203333751810057250)]),(73,[(99,19095092969804858200)]),(77,[(95,13449099604533212950)]),(78,[(95,7594782848072064150)]),(79,[(90,106300070384007888850),(89,3598221316332498680),(92,40120353917811584450),(94,99492301228520516250),(86,11931290179341883790)]),(81,[(97,12241365426574937950),(92,83748662116954634800),(91,31792819095028151050),(99,52048217376296269000)]),(82,[(99,76663481352491557950),(92,83342031130414297450),(87,299445001457786030),(86,16129264908013118290)]),(83,[(94,110755429039931104550),(89,4721406353361058130),(91,69774257982279790500),(92,241272730461897257200),(86,22280074138321230990),(88,2037522661098605670),(90,34191945971359883300)]),(86,[(96,1829250961553638700),(92,31994012385633257960),(99,17870039398531741685),(98,15556581520730420610)]),(87,[(98,790221335942639590)]),(90,[(99,1145645180320717800),(92,2178668488384955050)]),(91,[(98,23855091342299467800),(99,52726398090210986900)]),(92,[(99,84790903418445350),(92,15597514998244906925),(98,31283347258849393675)]),(96,[(96,26367816379521655225),(99,37519596588561026700)]),(97,[(98,5811448720672621950)]),(98,[(99,10574104550910465000)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_62 : checkLeaf ((((((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1,1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩]) ++ [⟨1,-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1⟩]) cert_62 = true := by decide +kernel
private def cert_63 : LeafCert := ⟨[⟨1240,0,907706294466966280,100,[(13,11),(70,143),(71,86),(78,57),(79,57),(83,29),(86,6),(94,29),(98,57),(99,29)],1,[(81,1)]⟩,⟨341,12,87277625961211400,1,[(97,1)],1,[(99,1),(81,1),(94,1)]⟩,⟨589,12,714809177647080230,25,[(16,4),(13,6),(86,1),(83,40),(18,2),(73,20)],1,[(96,1)]⟩,⟨597,7,244735627707683112,5,[(86,1),(16,2),(71,10)],1,[(83,2),(98,1),(96,1),(79,2),(82,2),(81,1)]⟩,⟨1613,12,2014281960112906484,10,[(86,1),(16,2),(99,5),(83,10),(66,10)],1,[(80,1)]⟩,⟨2730,0,1295325051753738148,1,[(94,1),(81,1),(99,1)],5,[(71,10),(86,1),(43,2)]⟩,⟨5460,0,386027317892226868,5,[(71,10),(86,1),(43,2)],1,[(94,1),(81,1),(99,1)]⟩,⟨2482,2,385540219861433208,1,[(80,1)],1,[(98,1),(81,1),(79,2),(82,2),(99,1)]⟩,⟨1689,6,749631616752657496,5,[(71,10),(86,1),(18,2)],1,[(81,1)]⟩,⟨1113,7,441201939317326044,100,[(13,11),(70,29),(78,57),(79,57),(82,114),(83,29),(86,6),(94,29),(98,57),(99,29)],1,[(81,1)]⟩,⟨6438,4,953744391874949532,1,[(81,1)],1,[(99,1)]⟩,⟨4677,3,544160240584706746,1,[(91,1)],1,[(96,1)]⟩],[(9,[(98,2072685561079424720)]),(10,[(95,188462416049241990)]),(13,[(91,7371153646486621420),(95,2273976222452451460),(99,1216600728398198000)]),(19,[(95,172076615133922740),(29,125085911726756552)]),(28,[(92,359990782410587240)]),(29,[(98,2570469991732026670),(86,692259467660225322),(93,1176769944410028540),(66,3014449854149264960),(94,2455122137652459990),(78,1186372230790092060),(90,4253963110398959100)]),(30,[(70,809502961423053040)]),(31,[(87,7873873601692956),(94,4153527909889618260)]),(32,[(71,3828370860828106120),(70,1115507154791396840)]),(38,[(95,90339164705212620),(97,539549426031129800)]),(39,[(98,301772556989869680)]),(43,[(90,2489419072681386560),(86,851216345496434632),(68,2293776982198158600),(97,257709580376268020)]),(50,[(76,152599400367299600)]),(51,[(98,4007680606813094640)]),(70,[(96,22547424130798317300),(92,27009842220837525500)]),(71,[(96,12059913902714084000),(92,44636553203799780300),(98,24788854661389018200)]),(76,[(79,98728065173137400)]),(77,[(96,4118091490638911500),(91,4929806179903748000),(92,1308163852131224000),(99,5863755407261423100)]),(78,[(91,341897906402009100)]),(79,[(94,31544387500100017400),(95,18877993559669141800),(93,8005312679935828400),(90,46329884615107793700)]),(80,[(99,2049640460139436450),(91,6558048528683208700),(95,4747229231480129675)]),(81,[(99,10346059376181021350),(95,5703667624732036975),(94,15800064753663340150),(88,3754196071918140420),(91,3752413407758944500),(92,20330065877411537500),(93,7999576311193681500)]),(82,[(99,6664345864119256500),(86,7420791153751237230),(95,10917556828839435750),(94,1314150499100611200)]),(83,[(86,5627822799636972220),(95,13034849685662085250),(99,30667936665261924600),(92,46714629482695607400),(91,6134581836601589800)]),(84,[(95,8212625255413608350),(91,3801014622561484900)]),(86,[(96,2813911399818486110),(98,3452766456232014350),(92,2779593443237124915)]),(87,[(91,19418872998845320)]),(92,[(97,10315188083344100),(94,1039924107552432000)]),(93,[(98,7013488160699620600)]),(94,[(98,9402547993466935450)]),(95,[(98,16916544657006808350)]),(96,[(99,243342840875573725),(97,6704315465590928900)]),(98,[(99,10590488582771904950)]),(99,[(99,1483052049016509400)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_63 : checkLeaf ((((((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1,1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩]) ++ [⟨-1,1,1,-1,1,1,-1,-1,1,-1,-1,1,1⟩]) cert_63 = true := by decide +kernel
private def cert_64 : LeafCert := ⟨[⟨4685,10,87657413574887876,1,[(96,1)],1,[(80,1)]⟩,⟨1625,7,217626175127524600,5,[(18,2),(70,10),(86,1)],1,[(81,1)]⟩,⟨2482,10,54350546191785144,1,[(80,1)],1,[(96,1)]⟩,⟨1689,6,423587305802463184,5,[(71,10),(86,1),(18,2)],1,[(81,1)]⟩,⟨1613,12,230962449409859432,5,[(86,1),(16,2),(83,10),(71,10)],1,[(80,1)]⟩,⟨1177,6,124513030681577212,1,[(85,1)],1,[(81,1)]⟩,⟨5708,0,5803086963427312,50,[(70,50),(71,150),(81,25),(83,50),(86,10),(87,1),(96,50)],1,[(80,1)]⟩,⟨3250,8,487395429843257780,1,[(94,1)],1,[(96,1)]⟩],[(2,[(95,12123295027235660)]),(13,[(89,1235547546853224),(45,5700976479633728),(87,34479787807794828)]),(14,[(91,376411039053493160)]),(15,[(79,47783759878032400)]),(16,[(96,338723286903663430),(77,337451332642310960)]),(17,[(83,458178614993135280)]),(18,[(95,43448621670583820)]),(28,[(81,836399286241216740)]),(29,[(83,65061119886164480),(94,278185594816196380),(78,229181061144355240),(86,468937161089908320),(77,385261182325836120),(71,5103028706200714360)]),(30,[(79,276261874077784120),(94,44097564889336180),(71,1140884322194449760)]),(31,[(77,420769482888241480),(94,62019256730099980),(96,752069834142932590)]),(32,[(79,214649101020997040)]),(33,[(81,390398097962432760)]),(34,[(83,385457965994903000)]),(38,[(80,1384535038382554920),(66,395317365537223600),(78,242398856863576640),(96,1298423300403053180)]),(39,[(83,1243108751388178760)]),(40,[(83,1163198801712401240)]),(43,[(86,363124397657259576),(94,272403998174220720),(84,2820276983171705840),(89,5064823859153800)]),(50,[(71,2765271767384834160),(83,456681392748827960)]),(51,[(86,5084656682855500)]),(65,[(92,55516021452893400)]),(71,[(87,59640593751634580),(93,10081525152054021500),(89,1474875733908278740),(91,2246370770753809350),(95,5400301143477490400)]),(73,[(95,1093650592312242400)]),(77,[(80,2832442450468868900),(96,1301371618608091250),(95,831435882773922800),(81,573711535044119100)]),(78,[(83,15232148224533770000),(92,1378278954768044700),(91,4814015036668406100),(93,1227277437746952900)]),(79,[(92,119621007786013400)]),(80,[(80,1665461396908847400)]),(81,[(84,2588457234220753600),(81,212818719107266600),(92,1437432880929862150),(96,1865938562511482275),(93,147480435506463250),(95,2537010736311708450)]),(82,[(92,1755895780815058600),(84,11630380090361098800)]),(83,[(86,556350009156490720),(94,596637011403895800),(95,2012321575187261700),(92,1866437761790878700)]),(86,[(95,846811738866248860),(87,29937901225718018),(89,16845287193192780)]),(87,[(95,77274565593968940)]),(91,[(96,389418155331130900)]),(92,[(96,423554621410317575)]),(94,[(95,1058907880921447250)]),(95,[(96,452805365665637700),(95,65858536520333750)]),(96,[(96,752707629260852950)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_64 : checkLeaf (((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1⟩]) cert_64 = true := by decide +kernel
private def cert_65 : LeafCert := ⟨[⟨6434,7,4988725560120568,1,[(81,1)],10,[(13,1),(16,3),(17,1),(70,8),(82,3),(83,5),(89,2),(93,8)]⟩,⟨5418,7,8355419502363716,1,[(93,1)],5,[(13,2),(38,2),(70,3),(82,3),(93,3)]⟩,⟨2709,6,14795982644632468,1,[(92,1)],1,[(93,1)]⟩,⟨4452,1,3932276715260026,5,[(43,2),(94,5),(41,2),(6,2)],1,[(92,1)]⟩,⟨4390,6,1525164902890356,1,[(81,1)],1,[(92,1)]⟩,⟨4394,7,1040786270817464,1,[(93,1)],1,[(92,1),(82,2)]⟩,⟨1613,12,18632799712550404,1000,[(16,400),(70,889),(82,222),(83,1333),(87,13),(89,133),(93,556)],1,[(80,1)]⟩,⟨4402,7,495887510527030,1,[(93,1)],1,[(92,1),(82,2),(83,2)]⟩,⟨2226,0,20129965460993436,1,[(80,1)],100,[(16,24),(17,13),(18,3),(43,16),(51,24),(71,93),(83,80),(89,8),(93,93)]⟩,⟨93,7,3763296286293110,100,[(13,40),(70,44),(82,44),(83,133),(89,13),(93,44)],1,[(93,1)]⟩,⟨589,12,1743393027486248,10,[(13,2),(16,2),(17,1),(18,1),(70,3),(83,10),(93,3)],1,[(91,1)]⟩,⟨5460,1,10343363611585556,100,[(21,27),(24,13),(43,40),(71,67),(93,67)],1,[(94,1)]⟩,⟨597,12,4279954897946298,100,[(16,40),(21,13),(24,27),(70,67),(93,67)],1,[(91,1)]⟩,⟨5418,6,8030776713483400,1,[(93,1)],1,[(92,1)]⟩],[(0,[(87,471503613237436),(23,2952589791725728)]),(13,[(82,40741453964463300),(94,27683873225151320),(81,3172574678661740),(31,4922713133461388),(13,15689509565738836)]),(14,[(40,8599211724289312),(41,6442965541390500),(14,8713465822780440),(31,6240720357247672)]),(16,[(38,11752489612765960),(43,13123980795664784),(29,6390153362666200),(94,15250533075815085),(93,1600785128285040),(91,491307916216975),(83,128521691535889220)]),(17,[(89,2331106239780512)]),(18,[(18,36075807012372),(71,10653383106985940)]),(21,[(83,124142196137490060)]),(23,[(29,2318566924543968)]),(25,[(38,60927751813656)]),(29,[(93,12532479685499960),(92,39901329671483450),(71,70612619762242580)]),(31,[(94,21046950387175005),(91,25434935716819815),(93,37668665652396350),(70,40636387938584600)]),(38,[(94,37822760047262945),(91,3936906406096535),(38,3645754835856728),(71,28101541661217720),(83,101528776892673920)]),(41,[(77,26709593645510440),(83,87977918852859580),(91,491307916216975),(87,294110796950502),(81,38399434560977480),(94,5164429710858445)]),(43,[(94,37273775533329395),(82,74788832796799140),(43,16706533017669448),(93,27457679990751710),(71,73445485826028900),(91,3936906406096535)]),(48,[(83,1034704339503680),(89,344559848987956)]),(50,[(51,6490730058461756),(89,2212076588919504)]),(51,[(89,7024767279256956)]),(65,[(82,110603829445975200)]),(71,[(79,17227992449397800)]),(79,[(83,598299170080643800)]),(82,[(83,49211924698468800),(89,27200545627975000)]),(83,[(93,189794401349436700)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_65 : checkLeaf (((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) cert_65 = true := by decide +kernel
private def cert_66 : LeafCert := ⟨[⟨3217,6,1918305430221712,1,[(92,1)],1,[(93,1)]⟩,⟨5418,7,5338354766857720,1,[(93,1)],5,[(13,2),(38,2),(70,3),(82,3),(93,3)]⟩,⟨2645,7,981814077492360,5,[(13,2),(38,2),(70,3),(82,3),(93,3)],1,[(93,1)]⟩,⟨5418,6,1412672684852256,1,[(93,1)],1,[(92,1)]⟩,⟨2226,0,8086563809564600,1,[(80,1)],100,[(16,24),(18,16),(43,16),(51,24),(70,67),(71,27),(83,80),(89,8),(93,93)]⟩,⟨4390,6,8131019793455568,1,[(81,1)],1,[(92,1)]⟩,⟨2709,6,7738433774090720,1,[(92,1)],1,[(93,1)]⟩,⟨589,12,3006814585579968,10,[(13,2),(16,2),(17,1),(18,1),(70,3),(83,10),(93,3)],1,[(91,1)]⟩,⟨6434,7,5078762532422352,1,[(81,1)],10,[(13,1),(16,3),(17,1),(70,8),(82,3),(83,5),(89,2),(93,8)]⟩,⟨5410,6,1003967967874096,1,[(93,1)],1,[(92,1)]⟩,⟨4932,0,9534250461216,1,[(90,1)],1,[(91,1)]⟩,⟨1613,12,14597983643763584,1000,[(16,400),(70,889),(82,222),(83,1333),(87,13),(89,133),(93,556)],1,[(80,1)]⟩,⟨1689,6,5043571566711936,1,[(92,1)],1,[(81,1)]⟩,⟨2730,0,2277000996770328,100,[(14,27),(17,13),(31,13),(38,27),(70,67),(93,67)],100,[(21,13),(24,27),(43,40),(70,67),(93,67)]⟩,⟨5460,0,4663775346035680,100,[(21,13),(24,27),(43,40),(70,67),(93,67)],100,[(14,27),(17,13),(31,13),(38,27),(70,67),(93,67)]⟩],[(9,[(94,199619774116600)]),(13,[(31,5266806521198544),(13,9523870249995808),(93,21888668205798320)]),(14,[(14,7121489633454304),(31,7742197036004160)]),(16,[(79,28532992937415920),(38,1395551848040320),(83,57650727371390000)]),(18,[(71,13822711927952800)]),(24,[(91,8386398096360680)]),(25,[(94,2854831365173990)]),(29,[(91,2926011791629760),(87,831159116596256),(92,56498675426812680),(71,134136340942493840),(82,89370027682670560)]),(31,[(77,7926268515494800),(82,20342598415061840),(93,49947162523829440),(31,313177747288464),(91,8248975654080120)]),(38,[(43,1868712377823344),(92,5656723513012600),(71,12055679428399840),(83,48419670251153120),(91,8201304401774040)]),(40,[(41,5706598587483184)]),(41,[(83,20164119601887680),(70,12212621475768800),(93,20630555545736840),(71,26868207445153760),(41,2718551504121104)]),(43,[(79,33871206377160000),(82,33651307656794080),(81,8547373064035960),(91,13049707821930520),(93,31994287342577600),(78,24269742041459200)]),(50,[(91,5244396804755080),(89,135746522899920),(79,10488793609510160)]),(51,[(89,4945387664472752),(94,18754640254233710)]),(70,[(71,204102500230281200)]),(71,[(81,14741293747167600),(94,62184581624883850),(79,115282332065199600),(91,1352485725629600)]),(79,[(89,22522474697078400),(83,285114207246385200),(93,159798328135708600)]),(82,[(93,17255182676905200),(94,81284111800279250),(83,305084895782296400)]),(83,[(86,10223302299601360),(94,66716676626286250),(89,25412136516189520)]),(89,[(94,18163687925175870)]),(91,[(93,79899164067854300)]),(93,[(94,84874978796224025)]),(94,[(94,5973913598952725)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_66 : checkLeaf (((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,-1⟩]) ++ [⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩]) cert_66 = true := by decide +kernel
private def cert_67 : LeafCert := ⟨[⟨1109,7,220832590441564467951509554006302331678781852183158057639220468620656,100,[(13,30),(66,50),(70,50),(71,50),(86,5),(87,3)],1,[(94,1)]⟩,⟨2645,7,131722394183652164337363707303265962140940111859710842029935797112668,20,[(29,2),(38,2),(13,4),(92,10),(82,30),(81,5),(46,2),(95,5)],200,[(41,40),(65,200),(79,200),(81,25),(82,50),(83,250),(86,10),(87,3),(91,100)]⟩,⟨2466,12,649034734117378370573097661841993163038771910040933610357996424327382,1,[(80,1)],1,[(92,1),(82,2)]⟩,⟨5460,0,709308253316531030156348466472981574015218245882255071797638078708460,5,[(86,1),(71,10),(43,2)],1,[(95,1)]⟩,⟨4394,7,20889677667777077015430143840389908894480597895017384047861411138346,1,[(94,1)],1,[(82,2),(92,1)]⟩,⟨2709,6,1345778254910222297048352791156267589859815540329900378885781145389556,1,[(92,1)],200,[(41,40),(65,200),(79,200),(81,25),(82,50),(83,250),(86,10),(87,3),(91,100)]⟩,⟨2730,0,608515750836579535666557448941118656291866503310893373577864159472664,1,[(95,1)],5,[(86,1),(71,10),(43,2)]⟩,⟨1689,6,434308518820489212494788523402218473917041441394858262694987689837820,1,[(92,1)],1,[(81,1)]⟩,⟨5418,6,772246913972294855440643615291880744629660781225388272106146797448670,200,[(41,40),(65,200),(79,200),(81,25),(82,50),(83,250),(86,10),(87,3),(91,100)],1,[(92,1)]⟩,⟨4932,0,532633788323759427265850918591276369228358558087926306374015377598782,1,[(90,1)],1,[(91,1)]⟩,⟨1613,12,1196404227289790419994299449364808604975795921703483356863076352127140,100,[(16,13),(70,67),(81,17),(82,100),(83,100),(87,2),(92,67)],1,[(80,1)]⟩,⟨5418,7,871694430393852579852312998043434640392697614438713313709755883623632,200,[(41,40),(65,200),(79,200),(81,25),(82,50),(83,250),(86,10),(87,3),(91,100)],20,[(29,2),(38,2),(13,4),(92,10),(82,30),(81,5),(46,2),(95,5)]⟩,⟨4390,6,954831867490834294623687816448211651618943259117734007615600256610004,1,[(81,1)],1,[(92,1)]⟩],[(13,[(31,63479114025627340369537970266084682206966397951825581019218457715176),(83,5234999941579737351447142088644750135957676864786633512315153353631760),(79,2248538947266524986176453846019144568047758666712554444435316751799900),(70,2930493465414562074731780246427719711680363757792896385179659266986680),(71,2340030063327335402560059722823046849702359787180887975813233846465340),(95,1147557059531288912639813774064643972984180398861106402226556155732550),(43,436709636521400221805961191075218924586650804961682798433882034545668),(13,65745765108219320986883097177018210418705974771336785778650297186254)]),(14,[(79,1071514683459685773052346600604897848983876211747867786798978191055920)]),(16,[(29,160517472385747413517399622408176811220616247254990568052470045312024),(31,379332745563113847712846456063169917231438620188023030445684921593776)]),(18,[(79,491621767595295050938759047897748838322154908516692922396860298454380),(93,15250152840095152459634021315345882612068625678421843402223050066740),(71,1542596706482014017514221450801434755612416340688362586164640401392160)]),(29,[(70,8087866157885378865880641569245779819396371468296307399536098873144740),(92,7238758940749987847717726170773620215254047624537873454057227852953990),(71,4672409104827766268907971896187502178596402361904277452283729113270240),(87,14694425883680841720732142615664479322826968317216664914431302595526),(77,1001446067467454184248477611145934428453816038716695905466435118627580)]),(30,[(83,2342264804926212120059141391075780020563824705249246475655587985192360),(91,2732703914755075385890901859962588579662222509835563338399390805941550),(87,146717400291988330389731676526009024538615969821055975262083515977952)]),(31,[(95,2929827813652966077834461518254884662512352376550389784062238054462080),(65,4667095697143519014584715935336609292191616142313725434688165844290280),(89,142244976954726592618948452381394161677017686121211109045104683759700)]),(38,[(71,1492104166430955146654435978235099950546478089035323923164411258992920)]),(41,[(87,5790143898582244190121192299937805416636381405100186974722069654586),(82,222618329766006097299888525359774328873532618334428860955721880251000),(71,3474101499966455112710717142314841592633348174478480950156347918876440),(83,414903208986659512217063316776849599228749070991425330455615934794700),(91,23287585898026419551586851055071688960301065504829180008897779832600)]),(43,[(82,4099727939944375736059774798748449502110063898847259934463162854047040),(95,2394070471923123191308288217952435738020414270676455890662748958934120),(94,682635331558059096061933143196671489194113988883517650891790161078250),(86,215216905310173980430544561550896085732582466432235152571843183004240)]),(46,[(83,975912771238127378592449505617491184172722224637567817821948777964880)]),(50,[(82,1304150742501258248739789041482052948993269176120437442570543676144920)]),(65,[(91,3278965249942626554544921594536990406213896742938040510414605295731250),(83,10407738911398003798143385992249053288326464641779954102388969346501600),(71,17743208142814545620721036255907996437753278444523688987081825790344650),(79,33884969647436006967998861788699866609050018584231714404823118650878000)]),(71,[(95,4819171588888430351030327104447643032066699578891531747493764321668925),(93,1589933582407963361316305180805707591529172704275220508467942534155300),(94,6777242623071695360138601524588835184338019840945994990765193597152375),(79,21492257607902344560844161043382106309433965183641197048256784538845450)]),(79,[(89,1278214002046853054991584801509960447010787387486574341865137287331000),(93,11407313308121759055486352106420886640341658236166830954515298596500),(83,39981654401784923218944887390559698833587092654199583442057114448834300)]),(81,[(82,11407313308121759055486352106420886640341658236166830954515298596500)]),(82,[(89,2896677808974901102220854149479279747137627170006259443451854679557760)]),(83,[(94,2285321047424955195998678850310001123359888256656532569691181041934100)]),(92,[(93,11259687135604605142226400716404096795011265881517640334764315217461400)]),(93,[(95,5703656654060879527743176053210443320170829118083415477257649298250)])],[(⟨4,22,-30,24,-5,8,-14,5,-9,-7,14,-13,-9⟩,9031022129269318944223363461270876462298871469864236155245379104600),(⟨-4,16,-22,15,-16,-5,8,-3,-2,-8,14,-30,-2⟩,27051880824959598950499750134365081337925274627893306775368665777050),(⟨4,13,-3,30,13,22,-13,-13,4,-22,-10,-10,4⟩,20932503376077434888386764351524649274759437089392115742129185410450),(⟨4,22,-3,17,-16,30,-11,3,-22,14,-21,13,-22⟩,18952488450898847572763030094646345571164000354086000282380952285200),(⟨-9,-15,10,-30,-6,-7,-10,6,18,27,11,25,18⟩,9760912843485560125129587610535655758396278481011814322067006310050),(⟨150,-118,12,-15,-7,-9,6,-23,-18,-1,-50,21,-18⟩,287765607987922005871629362547038142164714773791588576360290362400),(⟨-15,5,14,-12,30,-14,6,-11,11,-23,24,-3,11⟩,12432100579231244457939714609492062209078608077570991713259165797500),(⟨-3,7,18,25,11,-11,12,11,-30,23,-12,12,-30⟩,11343928104705875540948386517021504735104871117775524848435331174200),(⟨-11,-13,14,4,16,11,10,15,-3,-2,-30,-12,-3⟩,3508633691589960582740568184316322180474467045721410591939852812700),(⟨6,30,19,29,12,20,-5,-22,-21,-2,-23,22,-21⟩,5441380322105307488618581432892886722925581282078445868303414223700),(⟨-21,-37,-57,45,-27,32,11,18,63,-49,-17,-150,63⟩,169432254254746178367690970900230657728895245590446002556027956200),(⟨-20,17,5,7,3,28,-19,-20,30,-10,-8,-3,30⟩,8250570946502022035768166654830847406208029263592497113666690175150),(⟨5,-4,8,13,30,-9,-4,-6,3,-21,11,4,3⟩,3112293587332837500076424603039750349656796448292124562479137153100),(⟨-29,-45,150,-23,25,-118,64,-32,-1,36,10,142,-1⟩,29328104695890933831046140970753706346602842019500711417740275350),(⟨150,-97,-52,76,10,-71,-16,17,-36,-2,77,11,-36⟩,381634209569476694580109029131824725665440659374109563796005117450),(⟨-19,22,-30,0,-3,16,-26,29,-4,-8,19,10,-4⟩,5757682932801374647534309286649788808335892672494146069451732017550)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_67 : checkLeaf ((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,-1,1,-1,1⟩]) cert_67 = true := by decide +kernel
private def cert_68 : LeafCert := ⟨[⟨1689,6,7218576830337764185656,1,[(92,1)],1,[(81,1)]⟩,⟨2709,6,19990321260464941253000,1,[(92,1)],100,[(41,20),(50,10),(51,5),(65,25),(82,25),(83,100),(91,50),(94,38),(95,50),(96,38)]⟩,⟨4932,0,4878168349161729473140,1,[(90,1)],1,[(91,1)]⟩,⟨5418,7,11716987742925105254840,100,[(41,20),(50,10),(51,5),(65,25),(82,25),(83,100),(91,50),(94,38),(95,50),(96,38)],15,[(94,5),(29,2),(16,4),(92,5),(82,20),(43,2),(30,2),(96,5)]⟩,⟨597,12,347177844929448847154,20,[(13,4),(16,8),(24,2),(71,20),(86,1),(94,10)],1,[(91,1)]⟩,⟨2730,0,8292411922905195257814,10,[(17,2),(31,2),(38,1),(41,1),(65,10),(71,5),(83,5),(94,3),(96,5)],5,[(71,10),(86,1),(43,2)]⟩,⟨5418,6,11913956631141718464112,100,[(41,20),(50,10),(51,5),(65,25),(82,25),(83,100),(91,50),(94,38),(95,50),(96,38)],1,[(92,1)]⟩,⟨2466,12,10751342811600963744304,1,[(80,1)],1,[(82,2),(92,1)]⟩,⟨589,12,13040026605035544226922,20,[(13,3),(16,5),(17,1),(70,5),(83,25),(92,5),(94,5)],1,[(91,1)]⟩,⟨5460,1,18129625253637147738842,5,[(71,10),(86,1),(43,2)],1,[(96,1)]⟩,⟨2645,7,7686479994143392543778,15,[(94,5),(29,2),(16,4),(92,5),(82,20),(43,2),(30,2),(96,5)],100,[(41,20),(50,10),(51,5),(65,25),(82,25),(83,100),(91,50),(94,38),(95,50),(96,38)]⟩],[(13,[(82,141150511342228715875560),(30,14801650309304840034836),(43,30926515084591695148284),(96,55443029577807868491700),(95,8748695829296899521140),(91,47078591399384236794620)]),(14,[(82,32110205448490951988840),(14,17128331048381045492372),(94,30344546115613158359260)]),(16,[(70,81020260798504202793620),(29,11596005176741706669228)]),(17,[(95,32198409548047120933810)]),(18,[(93,10175105654932619643750),(31,2821270920448346028676)]),(21,[(91,13279024052216574600360)]),(23,[(70,16538073427982941441740)]),(24,[(71,34787998289986326311600),(83,81342553247548494437920)]),(25,[(91,28148927567318658316790)]),(29,[(30,10704941189708047059548),(71,69996135524795365523120),(96,67273315475701855617400),(43,23309550438068162477552),(65,31235212165558362769800)]),(30,[(91,47960940793028113656990),(96,7421769755069594106090),(30,2311042667477550444796)]),(31,[(92,22685586069197469223010),(38,18064698137598166132484),(94,24594785857193821487000),(81,2529445811720691569530),(96,21464862021698713776950)]),(32,[(95,1518302475321909086550)]),(36,[(83,248191805642856407880)]),(37,[(96,100707026480616473030),(95,4087422860701177376470)]),(38,[(38,10153400278182031108748)]),(41,[(41,12714301681322381465672),(82,97614710313906500415240),(79,15702015216241644215400),(91,29875352841034881497620)]),(42,[(71,5493492572473904465720)]),(43,[(81,30622011142637956839130),(43,3962842396871688314372),(80,6724365317321521368570),(95,31616197312753910830990),(82,61096610954170801074440),(96,24066499428013725932820)]),(45,[(71,3832835414996303224760)]),(50,[(93,8003449169645163929360)]),(51,[(71,64883320564384786307560)]),(65,[(95,428473490544427963161000),(82,89812850587690510440400)]),(70,[(91,98541848806022955765550),(71,414970104034714728799800),(95,34400209039337442563950)]),(71,[(81,202224547892852929679550),(94,335921017255093785100),(79,5007001815382723546100)]),(76,[(91,88569347948475621607650)]),(78,[(93,6829214607525171415800)]),(81,[(81,42086844579080778080300)]),(82,[(96,84741003466593361729100),(89,1126274373362475722280)]),(83,[(96,20848362470261863089350),(94,297736423531637907266850),(95,161230705305753646837650),(89,2492590278281991025340)]),(89,[(93,19022482123917755400900),(95,31308706566912762045470)]),(91,[(94,109143970783583956238850)]),(93,[(94,39711197128138718704375)]),(94,[(95,103749573258024554769950)]),(95,[(95,28149437653566582473325)])],[(⟨4,5,-6,23,-4,16,-7,4,-19,-3,-4,-30,6⟩,127558352057446406700)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_68 : checkLeaf (((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,1,-1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩]) cert_68 = true := by decide +kernel
private def cert_69 : LeafCert := ⟨[⟨1613,12,58923337862270648522999519968296030623762105929909032,100,[(16,13),(70,67),(81,17),(82,100),(83,100),(87,2),(92,67)],1,[(80,1)]⟩,⟨4394,6,18927981933892161106296772659734492546384849515053864,1,[(94,1)],1,[(92,1)]⟩,⟨2466,12,70108201965589228076677921529271342456239280122973408,1,[(80,1)],1,[(92,1),(82,2)]⟩,⟨665,6,11205241160302731568493083277082804767408994418683672,1,[(92,1)],1,[(91,1),(95,1),(81,1)]⟩,⟨4932,0,41988712928548239496479322667560092733021942105060992,1,[(90,1)],1,[(91,1)]⟩,⟨2645,7,14909435463259824093284634039265995287463949582840296,20,[(38,4),(92,10),(81,5),(94,5),(82,20),(70,10),(13,6)],100,[(41,13),(76,67),(81,17),(82,33),(83,100),(87,2),(91,67),(94,33),(95,33)]⟩,⟨1177,6,40445974162544758303386830209558525406509439400591576,1,[(85,1)],1,[(81,1)]⟩,⟨5418,6,53448981858485503344543647934089995691156595901004112,100,[(41,13),(76,67),(81,17),(82,33),(83,100),(87,2),(91,67),(94,33),(95,33)],1,[(92,1)]⟩,⟨4394,7,5117290182671221597750525000231939660919799698803632,1,[(94,1)],1,[(82,2),(92,1)]⟩,⟨2709,6,58500765780153988562034164852660892106309480870678584,1,[(92,1)],100,[(41,13),(76,67),(81,17),(82,33),(83,100),(87,2),(91,67),(94,33),(95,33)]⟩,⟨4390,6,16316687413383519381741645599275503708588902543512776,1,[(81,1)],1,[(92,1)]⟩],[(13,[(29,2777024077801519282936081299452049062112060128513088),(70,33750859360974654925120347861066773881004765248017360),(79,212147896199117612999780945177140709707403015157039600),(43,9074923291227488943283669784352747927550782091845696),(93,63983697032002989245882802110180165119469327337360),(91,188772465728249919867295408121425487504077240366167300)]),(14,[(79,101226895207054186689453440286393732719911349703998640)]),(16,[(95,246354342530240109612031072226955758846439785770495440),(29,63610788421769992863811576002600018210938205299450736),(96,45123706061713564068816298105841449599801926864665560)]),(21,[(91,56681604847853702783922081589475676604086499528856940)]),(25,[(95,30045800577231459279476965340878187399416209319779840),(91,81810384981919237740912374859432259903745310851267160)]),(29,[(29,15376776242954299011527999841389619198213172487578344),(92,108863225908859648363053962984468769078201046733495480),(71,504194331309685486812140683498661535282541451937395410)]),(30,[(91,1084961682600122441846221546941889483566239405010000)]),(31,[(31,2685126707467512688347995445917843339917375238950224),(91,243384686466423641181453471763278220298402074002211560),(92,47654072730551289492189015475703864463614141098436040),(50,15213822576506701186038570267320554152214142088609648),(83,249310750615300508886494786050574030093461800533687760),(71,130259708054361172666398999299050414204307328840325680),(81,19565734352645140096268149525590118366635440036954160)]),(37,[(71,27367854032513333576777490965718577673794307513655770),(91,1119396647484848695099340515533017135405747971670640)]),(38,[(81,4413977373477975455922920033781066881103313298790840),(71,178044207744395926678616741540028576847744222949803200)]),(41,[(95,13240064650202486612054338027966776869223441670915800),(91,33950650667389963233283075872640780715945710522918680),(82,168301070781649981653384685608069740736703859702799120)]),(43,[(92,46134119823869092156669932910852380111539125929474480),(82,254830175647181486546179887060678534348698728123561680),(77,18649165516993175766928570598178567883994689199549760),(79,15911076857226466379726553626279070410198372245921200)]),(46,[(71,147197991420906292888497592450370569519187310606324370)]),(48,[(71,65861733443996296093555446774623871373294689437928400)]),(51,[(71,163964627921915855168301914734609515977378988417771810)]),(65,[(70,301496942679687867749301748078878044322572151316983600)]),(70,[(95,26447242973286697869011360520274896466919939137144800),(89,65664404057469166367448076603430843962823609668245360)]),(71,[(81,437516814302298543488611303812224796426820007801016925),(89,110591412704127311418358481868625350867829645496145630),(96,292186878172376239006704722630319415927457655918250100),(92,165076474839308335159878403331460806267402624334984275),(80,359084561011980032754502533381286594712131421052602400),(79,1134941303276022721480655244977769431120701437643445750)]),(77,[(96,128584356997372025334445132971224285276718243964663800)]),(79,[(83,310893039725074274394456693654938536322550702389059200)]),(80,[(83,98422417075476438365359002225273536168130886223718000)]),(82,[(92,257168713994744050668890265942448570553436487929327600),(83,272508361677991963177594830455114840013816530926990800)]),(83,[(86,19463339593805713917686923765929629087575969649382960),(94,3938064961423505367248683578147363249630458835028800)]),(86,[(95,42438863528879453975232168756202894117346041345957260)]),(89,[(91,74201755952258084198867534234935202612037131723693820),(95,120478376045999323969521968530496260016616725924993220),(93,3229407892412935840237924675668638551049041717242720)]),(91,[(93,109060212391689004521063835352831711565306547574631450),(95,275808561761781372939319707303656466828187189931499600),(94,561636794346433973069366243897826603603609793129576350)]),(92,[(93,170301921393817485578845285227995151310140020479735500),(96,111777750165050052001281080551079519890869850426242300)]),(94,[(95,486318342191163976431749977696861504809178975440889800)]),(95,[(96,146578911521464137144712853077908368513923064856969000)])],[(⟨16,-14,14,14,9,-6,8,16,-28,5,-3,10,-30⟩,995247190763917378985434536576159556404461109353400),(⟨-26,14,21,-20,5,19,10,-26,30,-10,-23,-7,15⟩,783268944355806511692350462493404069101860077622000),(⟨-8,18,-11,8,-22,27,-13,-8,-4,2,12,-30,24⟩,255100572981805379881137340137297138096293020365600),(⟨50,-36,-132,-65,-25,-109,80,50,-14,-60,150,-76,-62⟩,14069667187917820694705007235419913624392353233200),(⟨4,-17,-6,-14,10,-30,7,4,25,11,12,17,-8⟩,363758755282518017386338356358819098641578477593400),(⟨84,-26,-45,130,-49,34,-54,84,-77,150,-130,61,-108⟩,12405575130722457267168414429509857097382912447600),(⟨30,-24,-13,23,-5,2,-17,30,-21,18,-21,14,-21⟩,108003361963871610731176863288990424345663960027200),(⟨-5,14,-9,19,-5,6,10,-5,-8,-3,1,-30,-1⟩,2177661942070657730892901099942596672050430663594600),(⟨-6,22,-6,24,11,2,7,-6,-23,-9,-7,-30,2⟩,32994268960403390460716893782724893250014995035200),(⟨63,-54,46,150,0,-19,-8,63,-96,46,-35,51,-86⟩,3025172765840712752770114456624045297425904410600),(⟨3,-8,13,-18,0,-8,7,3,2,8,5,30,-18⟩,387294926609326147271744213426728013620954205480400)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_69 : checkLeaf (((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,1,1,1,-1,1,-1⟩]) ++ [⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩]) cert_69 = true := by decide +kernel
private def cert_70 : LeafCert := ⟨[⟨2709,6,177010072485030686128539789783512,1,[(92,1)],200,[(41,40),(76,200),(81,25),(82,50),(83,250),(86,10),(87,3),(91,100)]⟩,⟨2466,12,60088002964628951982597062243416,1,[(80,1)],1,[(92,1),(82,2)]⟩,⟨1613,12,147585577256188571319752194014380,100,[(16,13),(70,67),(81,17),(82,100),(83,100),(87,2),(92,67)],1,[(80,1)]⟩,⟨4394,7,88119312499259618732291868223928,100,[(41,27),(65,67),(79,67),(83,133),(86,7),(91,33)],1,[(82,2),(92,1)]⟩,⟨4390,6,52543952665165715578287161310036,1,[(81,1)],1,[(92,1)]⟩,⟨1689,6,41435693017020724093844075478620,1,[(92,1)],1,[(81,1)]⟩,⟨4932,0,19276292697483760512246847721396,1,[(90,1)],1,[(91,1)]⟩,⟨5418,6,97848308141685364345598449345988,200,[(41,40),(76,200),(81,25),(82,50),(83,250),(86,10),(87,3),(91,100)],1,[(92,1)]⟩],[(0,[(82,514572396104594661297269307053000)]),(9,[(91,1572754125396157450996093871600)]),(13,[(79,492569985517794044012781926301800),(82,667302220168628535868033247390040),(31,67534124751130361078296749364784),(91,170853933359625363167864700747900),(94,13450826979565361341372347994420),(43,71723810022321999172369889608368)]),(14,[(70,60450426301377292351619404574520)]),(17,[(83,78090367389438617402309586059880),(79,279551353478984311704246043046920)]),(18,[(94,152449329668328892695818890863920)]),(24,[(91,88337597964111479806974903235970)]),(25,[(94,12899485343418578923362282770000)]),(29,[(70,565549367321918462898776100428000),(91,150950534434547740295065161437070),(81,269361192985847338476293079327340),(92,1035698381837888485968447119895300),(38,74069257907475561744939651742528),(79,163560605083770051297072677783560),(71,339439524016936370215173911258520),(29,41900251601201682551400297612720),(43,62458649687607775399110737206616)]),(30,[(70,183768648392005246969710803142400),(77,8356550678560101562437085360880)]),(31,[(91,277267311828266553684893695554860),(43,32241504335807469089565348563240),(92,105199027485504423159238799404340)]),(32,[(82,138505918287944296311555676336440),(94,1265941753612634949164879047440)]),(37,[(71,104923596255539370385004671400080),(65,13583537050609100578183465342680)]),(38,[(83,186746178108986132811071762811560),(94,226736631939434032314172898455860),(38,9915015946956331337020668459592),(71,738998973813382669141744453998040)]),(40,[(79,267696601864658267959392810333440),(65,244500869368741193789857159509160)]),(41,[(89,54227981863108771306292745647512),(91,76672408067103899637098684993270),(41,45452915027598661293839075904976)]),(43,[(79,146677760383729149603436247042280),(71,1224802554978630160248503609408000),(86,78964351913547086976155354282832),(81,213746682104357407716363001303380),(82,366109543267445643905149669739400)]),(44,[(83,47223618343778764441669261101280)]),(48,[(82,369884058405685474666272369563120)]),(50,[(79,56717231990883427706752931450680),(50,244937485967529814975086889000)]),(65,[(76,743594037962683925793882667843000),(83,1156946072414119695985839097018000),(89,529063389398079046876604255401840),(86,72896778994467323481933316174100)]),(70,[(94,702104251756566470405824407390100),(71,2540756751396592366152397102271800),(81,1332325319111185155846228480423400)]),(71,[(81,255573436498206893993187092386600),(93,408510941157635176858587885265500)]),(76,[(79,926328856718297272559030378453400),(91,2587192993835611812977476896985850)]),(77,[(91,38921338833494447846831506047100)]),(79,[(86,37978742754860433580596065982300),(89,195103415077480923630607303563240)]),(80,[(91,428837316101630032526200204496475),(94,510226897176012828917594953938650)]),(81,[(81,932890915491504575032749417010850)]),(82,[(91,847438712642476407861727333311200),(92,1066965661034603179877909343276700)]),(83,[(89,58172130171359651916427929786080),(92,186485269066231898809752425320300),(84,302227395739180168008455243007400)]),(86,[(91,142114997433990463108122067652495),(94,213763500575834252251581351458020)]),(90,[(94,244926301101665616832980351927950)]),(92,[(94,486990741142607316055405072514000)])],[(⟨6,-10,-13,-3,-8,30,6,6,11,-7,-29,-6,-10⟩,152021896333096931784417667200),(⟨-2,-4,30,-8,14,9,-2,-2,1,-6,-7,17,-4⟩,749450696336438414096856011400),(⟨12,-16,6,15,-12,-18,12,12,-21,30,-20,16,-16⟩,424301429027426377948385910400),(⟨-3,8,13,30,1,16,-3,-3,-27,-8,-5,-18,8⟩,896195426780508176960081066600)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_70 : checkLeaf (((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩]) ++ [⟨-1,1,-1,1,1,1,-1,-1,1,1,-1,1,1⟩]) cert_70 = true := by decide +kernel
private def cert_71 : LeafCert := ⟨[⟨6560,1,10814619984153830578430310,2,[(38,1),(79,4),(91,2),(95,2)],1,[(93,1)]⟩,⟨1613,12,461942687823310816198350124,1,[(93,1)],1,[(80,1)]⟩,⟨1450,12,159234729804654705282665630,1,[(91,1)],1,[(93,1)]⟩,⟨589,7,826933903396315286050994694,1,[(93,1)],5,[(95,5),(86,1),(38,2),(79,10),(65,10),(91,5)]⟩,⟨597,7,245810957116903305697413710,1,[(93,1)],5,[(79,10),(83,10),(95,5),(91,5),(65,10),(38,2),(86,1)]⟩,⟨5418,7,84595201902144207041039830,100,[(18,30),(65,150),(71,50),(79,150),(81,25),(83,100),(86,15),(87,2),(91,75),(92,25),(95,75)],1,[(93,1)]⟩,⟨1177,6,765562167185607855034388914,1,[(85,1)],1,[(81,1)]⟩,⟨2705,1,1175107487039970667117490810,5,[(71,10),(38,2),(86,1)],100,[(17,10),(18,10),(71,100),(79,200),(81,25),(83,50),(87,3),(91,100),(93,100),(95,150)]⟩,⟨2693,6,822264332450801687075476654,25,[(18,3),(29,3),(38,9),(71,25),(83,15),(88,5),(89,1),(93,25),(95,30)],5,[(76,10),(86,1),(18,2),(91,5),(95,5)]⟩,⟨4932,0,417010232523184730762509282,1,[(90,1)],1,[(91,1)]⟩,⟨2697,12,2371769901345588168736426,100,[(18,13),(29,4),(38,27),(76,44),(83,89),(86,2),(91,22),(93,22)],1,[(93,1),(95,1),(91,1)]⟩,⟨1673,1,109519624671162651047054190,100,[(17,10),(18,30),(71,200),(81,25),(83,50),(86,10),(87,3)],1,[(79,2),(95,1),(93,1),(80,1)]⟩],[(2,[(91,920292710072174281914348110)]),(5,[(92,82852583165309704800968930)]),(11,[(91,743846907056426477257429420)]),(13,[(87,22906850520930303662037058)]),(17,[(89,144323352313312100889641952)]),(18,[(92,6012240720719496874882366810),(93,1464788581172591113944660410),(87,117663621322925963303161400)]),(19,[(91,834947686260472938432978550)]),(20,[(91,168332728317025732552268820),(93,3179318321651008747043422050)]),(25,[(91,1645830070726903934876759980),(90,612022919743531799028552250),(88,280781216340859810741238892),(84,1351009675994535849107455140),(92,3662520060700068212647563390)]),(26,[(93,2755477557920792209293926110)]),(28,[(93,734363017357936655136212980)]),(29,[(88,376913434483195404485622480),(91,1943052157179976223355645780),(90,1918071897886775065157888050)]),(31,[(83,1292007663465497563995322380)]),(32,[(95,1509805506026957602990902240)]),(33,[(89,3024513566743715906595520)]),(37,[(95,835203343074661562830377410)]),(40,[(93,188198404205090317254358340)]),(43,[(86,98707082114437224804873976)]),(44,[(83,318707514341512368377329540)]),(47,[(83,4216472620444977869314749160)]),(48,[(95,551145306536300240671246530),(91,4168820650166948491616083910),(86,168559803763714452557037856),(92,1047778146927366477151658850),(90,668245576017728788238172340),(84,1591505499644481796017513140),(88,286641753626844173404849464)]),(50,[(90,1079059244102722073450369390),(83,3276592748547074405338842140)]),(51,[(84,198210567323429019280783460)]),(65,[(94,2770522952625469992303753300),(90,1335252212052951996062834500)]),(66,[(92,305059416285141888464628300)]),(68,[(92,2760001745810229575746325550)]),(70,[(84,5700526154858505820437952100)]),(71,[(90,3468863966691242601545514450),(94,1741991629954315595358599400),(83,22482983349451233701512536800),(85,16216828062831170474053743400)]),(74,[(95,14888531042970023655155008700)]),(77,[(91,6538236191053306169598177550),(93,6878011072655898616357066450)]),(78,[(95,7052244998318138068260107900),(91,6517911353435405903225477000)]),(79,[(83,6507948187730396721782155100),(90,7827759473747986101770809800),(92,21268847176268147783033266700),(84,20763184348978583531078127300),(94,1847015301750313328202502200),(85,9365145170202529391380808550),(87,254977054879814430960968200)]),(81,[(94,6158596651575061230847104525),(92,3253399358099115798602511200),(88,681185813248337348566965070),(90,967118491102796939357990875)]),(84,[(91,6947560133639573207931682700)]),(85,[(89,1400835921015359834834838320),(95,24372175831296168137019950500)]),(86,[(92,906462955505245358731557140),(87,8788475464181484069663350)]),(87,[(91,255040725203650034407849045)]),(90,[(92,1174249949016071201360413200)]),(91,[(91,1534296608166646395532655875),(92,11550746989504809290240360400)]),(92,[(95,23124677102917886380896650925)]),(93,[(95,23695342234742837040502695575)]),(95,[(95,16057838896389166477056812500)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_71 : checkLeaf ((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) cert_71 = true := by decide +kernel
private def cert_72 : LeafCert := ⟨[⟨3225,1,7120157171966050120,1,[(95,1)],1,[(96,1)]⟩,⟨434,12,207371825536641676,1,[(80,1)],1,[(93,1)]⟩,⟨2645,7,461846525242086800,1,[(93,1)],25,[(40,2),(41,6),(50,2),(65,10),(83,40),(86,1),(89,2),(91,5),(96,10)]⟩,⟨597,12,3331828520023611052,1,[(93,1)],1,[(91,1)]⟩,⟨4390,7,87465084390880832,1,[(81,1)],1,[(93,1)]⟩,⟨4390,6,901614667884860588,1,[(81,1)],1,[(95,1)]⟩,⟨4394,7,216396256320293924,100,[(41,27),(76,67),(83,133),(86,7),(91,33)],1,[(93,1)]⟩,⟨1450,12,37202563333389548,1,[(91,1)],1,[(93,1)]⟩,⟨1613,12,3413921220124452124,1,[(93,1)],1,[(80,1)]⟩,⟨2225,1,589614404105272976,5,[(29,2),(14,2),(0,2),(96,5)],1,[(83,2),(96,1)]⟩,⟨5418,7,2394575969837881856,25,[(40,2),(41,6),(50,2),(65,10),(83,40),(86,1),(89,2),(91,5),(96,10)],1,[(93,1)]⟩,⟨3217,1,678933800293724716,1,[(95,1)],1,[(83,2),(96,1)]⟩,⟨2226,0,887985580000394484,1,[(80,1)],1,[(83,2),(96,1)]⟩,⟨1681,1,86278563673149804,1,[(95,1)],1,[(83,2),(96,1)]⟩,⟨1689,6,2741067634923540164,1,[(95,1)],1,[(81,1)]⟩],[(0,[(87,269584897898627684),(93,2717723720753249980),(91,2419689287990814980),(96,6048637632189511900),(86,2451359402784480556)]),(13,[(93,11155301624941179860),(94,2333330161264425520)]),(14,[(93,176247887670107540),(96,912416403473640560)]),(15,[(92,6255953329678405010)]),(16,[(95,6392102417220785520),(91,1636585831953997400)]),(18,[(96,3925884856682356660),(83,60062561389468493520),(87,6311806329118428)]),(19,[(92,3280805526259977560)]),(24,[(89,499866474419319272)]),(29,[(93,11371571265901248260),(94,720037091350173960)]),(30,[(92,8257651983255299790),(88,4175905246890370000)]),(31,[(91,4056275119944812380),(94,680138291944290580)]),(32,[(83,14591020923970905240)]),(35,[(83,370062065382771200),(92,1268100503459246800)]),(36,[(83,315942377857571120)]),(38,[(91,1636585831953997400)]),(40,[(83,15348856649195848160)]),(43,[(96,6537953456796638240),(95,1464611920944272340),(86,1853368444967663848),(83,22572225273874037920),(91,4056275119944812380),(90,493691583409479120)]),(48,[(88,321828596662140968),(92,11938577756427848040)]),(50,[(96,2419689287990814980),(89,1313181198690525608),(90,1526547028601678320)]),(65,[(90,4995812223931069000)]),(66,[(92,2720242179483558050)]),(71,[(85,1442806919378365900),(94,16973532745090015700),(90,29238685682170471500),(84,49991866441221739800)]),(78,[(89,10780623901294340160)]),(79,[(89,7534895086029637920),(83,65358332496609323000),(92,53077829109294134550)]),(81,[(92,16092361196942639200),(94,35204715266886953900),(95,21049846300178968450),(96,20801059960703459550),(90,18203295742622985650),(91,8114322038161755600),(83,79847027548420968700),(84,56513834868886535600),(88,1518487285351916180)]),(83,[(92,21441455247312793350),(84,10164970024172591400)]),(86,[(89,433633220185484672)]),(90,[(92,20942296027751663975)]),(91,[(92,41666688942757551350)]),(92,[(93,39816733616439410950),(92,14123610673458964725)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_72 : checkLeaf (((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨1,1,-1,1,-1,-1,-1,1,-1,-1,-1,-1,-1⟩]) cert_72 = true := by decide +kernel
private def cert_73 : LeafCert := ⟨[⟨4932,0,260789608566908921252,1,[(90,1)],1,[(91,1)]⟩,⟨2466,12,227267977588783080276,1,[(80,1)],1,[(93,1)]⟩,⟨3234,0,107134954161367902388,1,[(91,1)],1,[(97,1),(76,2)]⟩,⟨5418,7,204077736361671600316,1000,[(41,133),(76,1000),(81,167),(83,1333),(86,67),(87,13),(91,500),(92,167)],1,[(93,1)]⟩,⟨4390,6,45624946954369075520,1,[(81,1)],1,[(95,1)]⟩,⟨2645,7,197618951970767392944,1,[(93,1)],1000,[(41,133),(76,1000),(81,167),(83,1333),(86,67),(87,13),(91,500),(92,167)]⟩,⟨2226,0,344068713032297489112,1,[(80,1)],250,[(46,30),(50,10),(65,250),(71,200),(79,300),(81,50),(83,250),(87,4),(92,50),(97,225)]⟩,⟨1177,6,284526263229118060728,1,[(85,1)],1,[(81,1)]⟩,⟨597,12,71522936389326097828,1,[(93,1)],1,[(91,1)]⟩,⟨1613,12,231795009692550362736,1,[(93,1)],1,[(80,1)]⟩,⟨3234,12,90704095780533102688,1,[(91,1)],1,[(97,1)]⟩,⟨4452,1,134837678197100645776,1,[(94,1)],1,[(95,1)]⟩,⟨1689,6,212644996791608430184,1,[(95,1)],1,[(81,1)]⟩],[(11,[(97,628024648678837294830)]),(13,[(13,269675356394201291552)]),(14,[(38,6686799578697323856)]),(15,[(92,168874341801935330060),(71,552704293198548700480)]),(16,[(96,490628607964480913520)]),(18,[(83,1817625916161940986600),(96,858788470067609773540)]),(29,[(88,47959103201593318328),(86,54014203638958965504),(91,43843213873799191100),(71,764130175208811207680)]),(30,[(65,274693386512948848160),(87,716532641536989444)]),(31,[(31,339214657106033100888),(91,652734272884350675740)]),(38,[(83,153228923204654935040)]),(40,[(92,941583508226933407600)]),(41,[(79,930937929063915169920),(97,206638283214615545530)]),(43,[(86,46819033638504964988),(88,50868790212247238264),(91,288366389408327520180),(97,1059106309115955919020)]),(44,[(92,239899630867516753620)]),(45,[(79,590868224385207127280)]),(46,[(92,261555815827494244640)]),(48,[(97,110877436402103621610),(65,2986842467941862480)]),(50,[(76,479222858857518380840),(92,781894577264908682640),(50,207514198958595272912),(91,273992594417424900920),(97,113671860804776632910),(89,46750409197533430296)]),(61,[(81,499131009647262391600)]),(66,[(92,362673992193974230500)]),(71,[(90,1298329938173805840200),(88,325278964078959976300),(96,15223375080595637490600),(92,2885050944741643988900),(84,1451023162454524873200),(76,1774309736832886774200),(89,324338531732378606460)]),(76,[(79,3561523950161816404800)]),(77,[(96,221273282504912924400)]),(79,[(96,6017545894799571640300),(94,1694793839411711982900),(97,1522468089010880351950),(85,1842757136533883031000),(81,1167316576770649913100),(90,8716102890711335279200),(91,2849140398680906640300)]),(81,[(81,1782797709519873565200),(94,1367893838565249093100),(96,2737022789329751648100),(92,1001711636254094565900),(93,1880146372069264906550),(84,1530796484959059347300),(91,866674997700779632850)]),(83,[(97,1059057408994784100950),(96,3999030266020202214600),(89,158150435305292079600)]),(86,[(96,1169281121233178987450),(97,177435812774156015270)]),(87,[(96,31302385248570458650),(91,29595577930099538440)]),(89,[(97,191645399486711678620)]),(90,[(97,2550915171801420193325)]),(91,[(91,834031566829189539850)]),(92,[(96,2587365966748321031500),(94,1150665360792882935200),(97,3218862737291846170000)]),(96,[(97,1336036120632413820975)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_73 : checkLeaf ((((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,-1,1,1,1,-1,1,1,1,1,1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,-1,1⟩]) cert_73 = true := by decide +kernel
private def cert_74 : LeafCert := ⟨[⟨4390,6,10957224671959656652,1,[(81,1)],1,[(95,1)]⟩,⟨5418,7,8399511665109993366,1000,[(50,57),(76,571),(79,286),(81,286),(83,1429),(86,86),(87,6),(91,571),(92,286),(97,143)],1,[(93,1)]⟩,⟨3225,1,37244749888624913364,1,[(95,1)],1,[(98,1)]⟩,⟨2645,7,11882819889290345078,1,[(93,1)],1000,[(50,57),(76,571),(79,286),(81,286),(83,1429),(86,86),(87,6),(91,571),(92,286),(97,143)]⟩,⟨3226,0,2923298526492831132,1,[(91,1)],1,[(98,1)]⟩,⟨1613,12,21295682059342476580,1,[(93,1)],1,[(80,1)]⟩,⟨597,12,9927494592936865324,1,[(93,1)],1,[(91,1)]⟩,⟨4684,0,9900495385653425098,5,[(46,1),(76,5),(83,5),(93,2)],1,[(91,1)]⟩,⟨4452,1,2969209525128318474,1,[(94,1)],1,[(95,1)]⟩,⟨1689,6,18414919421161125762,1,[(95,1)],1,[(81,1)]⟩],[(5,[(96,757260176467803850)]),(13,[(93,101532200003982671400),(97,43362787452629788580),(94,14846047625641592370)]),(14,[(97,5123976654928875060)]),(16,[(91,42074437932228154200)]),(18,[(97,23878570742584385690),(96,7307271811111558290)]),(19,[(91,13316698305604052720)]),(24,[(89,4293873201471608080)]),(25,[(97,11945412892317740980),(91,42933915518757199130)]),(29,[(89,1867339528824079904),(87,559163954413138960),(93,118164143627894807440),(91,62395113655551129910),(98,8256853755544955620)]),(30,[(88,6042075839528503916),(97,40632329198470145080)]),(31,[(89,9396002499944219672),(91,37399174569341531840),(86,2252053416953343306),(93,36901290701091856990)]),(32,[(92,29817543330154028280)]),(37,[(92,13608601057023792620)]),(40,[(92,65880751472208818510),(88,5052869626729756496)]),(43,[(98,56907090796482797200),(91,48843097385406913310),(97,40650375734731735650),(86,11510575008599768722),(88,616003162152616368)]),(47,[(97,5348469084978855280)]),(48,[(92,47491967095602389200)]),(65,[(90,102083271401078323650)]),(70,[(97,52172893681538424600)]),(71,[(93,259089601425578607500),(94,61640391145513069850),(92,398296387959286049550),(90,32772731284604063000),(95,87433444336104437500)]),(76,[(88,24620381980262113540)]),(79,[(96,99874739774914840100),(97,198763479450501445450),(95,112212506112564206250),(92,22139695794616201700),(90,104900276330915939450),(87,1899340127324642020),(94,15913884712587092900)]),(80,[(91,11003279882969952800)]),(81,[(94,11509203051802400200),(90,37703817626861488125),(93,476168449074615052600),(91,195526908345330077550),(88,13261277424563718480),(97,319960556834159733225),(95,2729988884389891250),(96,232829663174918304800),(92,38785463653833198125),(98,339223663750618644875)]),(83,[(92,368375671921830488250),(95,768098121159730925150),(98,324777951894648232300),(96,469551744729418992800)]),(86,[(87,1368911762542135031)]),(88,[(91,61643322594822873480)]),(90,[(91,33195162151113938400)]),(91,[(92,318486544745174871600)]),(92,[(92,6500579173574087275),(94,16479253694320213550),(93,271628020233926563275)]),(93,[(96,68780906463590405625)]),(95,[(96,24578712580498376100)]),(96,[(98,8401188146013379100)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_74 : checkLeaf (((((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,-1,1,1,1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩]) cert_74 = true := by decide +kernel
private def cert_75 : LeafCert := ⟨[⟨1613,12,3602063228319169004664,1,[(93,1)],1,[(80,1)]⟩,⟨2466,12,1526535011373870233736,1,[(80,1)],1,[(93,1)]⟩,⟨1689,6,951004385047086912360,1,[(95,1)],1,[(81,1)]⟩,⟨2645,7,1506724374343840843464,1,[(93,1)],200,[(71,250),(79,150),(81,125),(83,350),(86,30),(87,1),(91,75),(92,125),(98,75)]⟩,⟨5700,0,1050243674256952038864,1,[(90,1)],1,[(91,1)]⟩,⟨4932,0,180716889786688238256,1,[(90,1)],1,[(91,1)]⟩,⟨4452,1,1377534374712812101968,1,[(94,1)],1,[(95,1)]⟩,⟨1171,12,102937571288355251448,1,[(98,1)],100,[(16,73),(71,67),(79,200),(81,67),(83,100),(91,200),(92,67),(93,83)]⟩],[(11,[(91,1256009276458035551556)]),(13,[(13,1084330436871767812272)]),(15,[(29,946414591675901712),(71,4014743904587728625040),(81,6215511810146421510)]),(18,[(83,1529946530791336803600)]),(19,[(98,558291268941951036888)]),(21,[(98,8595736090079936931132)]),(29,[(91,12409231784669999216028),(96,450293550432235342560),(93,4525072161903204682680),(88,75928066635660207696),(71,2080032416307028113840),(90,7437146094944207656560),(44,1294883069535767471760),(97,5472033408251408751480)]),(30,[(76,63343617523760868840),(81,1032010594612269456366),(70,6455092881658966501320)]),(31,[(90,221680161266182032960),(87,2947463580331572120)]),(33,[(98,879621203840255260636)]),(38,[(95,3725053556917920383520),(87,1085655043089489600),(98,5698917525916465016640)]),(40,[(79,1678933234633694766636)]),(43,[(43,180716889786688238256),(93,5951257568995103983800),(96,678995449118487348120)]),(47,[(98,3238992006343792988308)]),(48,[(79,4160542509755830041480)]),(50,[(93,412308929948131288800)]),(51,[(91,1990676929363841268576)]),(65,[(94,719808946333874888400)]),(68,[(81,14964446033607420334530)]),(71,[(98,61194137984151906761820),(97,16013969603558454528000),(95,12748037692633117056000),(92,104849981151901102353600)]),(73,[(91,11830182395948771400)]),(76,[(91,54331987585213602545580)]),(77,[(91,5821541506143876572280),(83,9743621998929586840800)]),(79,[(90,49989396496571585562600),(97,41660220269312018875410),(85,12587433082508769099615),(88,2634939064522459539390),(93,56775274638952812158580),(98,4831317140523285551200),(95,4529752427063154727800),(86,699489122366976109623),(92,17051506135839108777480)]),(81,[(90,15341409817873301385405),(97,16474172481954792439380),(93,19931561613780524703450),(92,15051715738231956220710),(96,17928631019845668696210),(95,5371622545817092894875),(88,2046304905619646007882)]),(82,[(86,1480726865438218321560)]),(83,[(98,48201038379826753928840),(92,92684496204780894250200),(95,44255554405637369886000),(87,677597173775161632720),(91,27704635045768131431760)]),(84,[(91,13045028732995450698000)]),(86,[(98,6051857648003410868992),(92,8439012425945904648300)]),(87,[(91,557501892128557562862),(87,5343872389639160832),(93,504253359478526488740)]),(88,[(91,3899384123845124803356)]),(90,[(92,16101955799354026274400),(98,4911716255010235955520)]),(91,[(93,8873706665499325724880),(91,12164584905675786310740)]),(92,[(98,4209609263367504378330),(92,4820191210133726181300),(95,5356083766291726841100)]),(97,[(98,8713970073379063142890)]),(98,[(98,7688288388645988792370)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_75 : checkLeaf (((((((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,-1,1,1,1,-1,1,1,1,1,1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩]) cert_75 = true := by decide +kernel
private def cert_76 : LeafCert := ⟨[⟨3234,0,155658851612180431936687406,1,[(91,1)],5,[(93,5),(13,4),(16,4),(83,10),(94,15),(43,2),(79,30),(71,10),(92,10),(91,15),(81,10)]⟩,⟨2629,12,242537065696921558821565784,1,[(93,1)],1,[(91,1)]⟩,⟨6182,7,234969148918234056639998,1,[(81,1)],20,[(13,2),(16,6),(43,26),(77,90),(81,10),(83,10),(86,1),(91,20),(92,30),(93,10),(94,90)]⟩,⟨4908,6,13275856500744037686378036,100,[(13,40),(16,53),(71,67),(79,400),(81,167),(83,200),(91,200),(92,67),(93,33),(94,100)],1,[(94,1)]⟩,⟨4692,0,69876974095984026794390272,2,[(13,1),(70,4),(79,4),(81,2),(94,2)],1,[(91,1)]⟩,⟨589,12,560035143802232326990057512,1,[(93,1)],1,[(91,1)]⟩,⟨2404,12,111385363580960768035675202,5,[(16,2),(31,1),(43,3),(77,10),(81,2),(91,5),(92,2),(93,2),(94,5)],1,[(94,1)]⟩,⟨2179,6,31271509575838258278044200,1,[(94,1)],1,[(93,1),(91,1),(81,1),(79,2)]⟩,⟨1698,12,358291808848521123281317240,50,[(13,20),(70,50),(71,150),(77,100),(81,75),(83,50),(87,3),(92,50),(94,100)],5,[(16,4),(79,20),(43,2),(94,10),(13,4),(83,10),(92,5),(81,5),(91,15)]⟩,⟨6948,6,47781890046835650165319288,1,[(81,1)],1,[(94,1)]⟩,⟨341,5,44674498991335214150874752,10,[(78,10),(41,2),(43,2),(94,5),(13,4),(91,5),(16,2)],100,[(13,20),(66,100),(71,200),(79,200),(81,75),(83,150),(87,3),(92,125),(93,25),(94,200)]⟩,⟨6468,0,338616956076094547170128984,5,[(13,1),(16,1),(31,1),(43,3),(79,10),(81,2),(91,5),(92,2),(93,2),(94,5)],2,[(91,1),(70,2),(77,2),(81,1),(94,2)]⟩,⟨1179,6,308254497372907055830326746,1,[(94,1)],1,[(81,1)]⟩,⟨1318,12,559515476561266166453642972,50,[(13,20),(71,100),(81,75),(83,50),(87,3),(91,50),(92,25),(93,25)],5,[(71,10),(83,10),(43,6),(13,4),(81,5),(94,30),(77,30),(92,10)]⟩,⟨4390,6,120849155520603495647753000,1,[(81,1)],1,[(94,1)]⟩,⟨1109,7,254301209664530154282919308,1,[(93,1)],5,[(13,2),(16,3),(70,3),(79,20),(81,8),(83,10),(91,10),(92,7),(94,10)]⟩,⟨1109,12,407048632601147785205607728,1,[(93,1)],5,[(94,10),(14,2),(91,15),(92,5),(81,5),(43,2),(79,20),(16,6)]⟩],[(9,[(91,424377553305312738149132780)]),(11,[(81,2995887986406569333423346000)]),(13,[(90,884133542511349596930202930),(84,2239946545942499073314909440),(93,1458764120249275045098649040)]),(14,[(85,60379442761965805399206280)]),(15,[(87,174811502090991813410246)]),(16,[(87,43350844909183294557105514)]),(17,[(83,2739221523810082220470174420)]),(18,[(87,33852465138798069682656340),(93,276411105599265666264291370)]),(19,[(81,1904963743773548328814490350)]),(20,[(94,2089261665686795201316374660),(86,225481723057831298938047288)]),(23,[(86,8918833389573395761774484)]),(24,[(93,491264543891221007829203680)]),(26,[(86,148533162738065426848599016),(94,714292685948291419344656500),(91,203799750513123476426004850)]),(30,[(91,1402330572777451762767813390)]),(31,[(84,118314674432301936836816520),(85,1212199733012042852409586820)]),(32,[(87,72513353742761409226623334)]),(33,[(81,875018323945845303750351030)]),(35,[(83,2109415250598942037893211780)]),(36,[(83,65232481430251458369527760)]),(38,[(93,493695929560914921601476310)]),(40,[(86,41319982306630502891907522)]),(43,[(90,1857014224710796509664455190),(86,314175153931871931608393088)]),(44,[(94,712832046518114303713993800)]),(48,[(83,576630228125467372522068380),(92,1392983991555637431417605720),(94,728777233984205952471882120)]),(49,[(91,1491399967344048692703502890)]),(50,[(87,9141134919261769656295822)]),(51,[(83,2145962370530164425302595420)]),(66,[(92,2837535014042358013631076600)]),(67,[(92,3485081939041873457272718600),(94,6608300243577043069155774800)]),(70,[(81,4490084057695448659688775650),(91,3797475859050822079362159600)]),(71,[(90,10683718411075184547665265750),(85,17497178721455380233860977850),(92,6714673898361838250581487450)]),(74,[(94,7781821288661794353482837250)]),(75,[(92,1320494073007834264582625200)]),(77,[(92,7299228718377984477044387300),(85,7033251919809511987791417550),(93,2683631049720562484409456650)]),(78,[(93,8873934431405126334373204850),(91,4394068643682732011762994100),(81,683873548630771399877824300)]),(79,[(92,6470673720170649157447046300),(85,17434188743964184822094027000),(90,13534834221755091139317745900),(93,13234118529150847292847162800),(81,18339438619789722223620824350),(83,5858702709150848791418172600)]),(81,[(93,907968236553614297047314500),(90,776185490080696553213553475),(81,661444739789326385559636100),(91,4985372268511330738365987675)]),(83,[(90,1074561116543630083541170100),(85,2577884811525416562827950800)]),(85,[(92,2290166768821201953246682525)]),(90,[(91,991996458461956869072229950),(92,6420394746383284425797314425),(94,7526987344146848878728432750)]),(91,[(91,330324824241597136447020950)]),(92,[(92,817756100576441617432412425)]),(94,[(94,3181702235168104854244491325)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_76 : checkLeaf (((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩]) ++ [⟨-1,-1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩]) cert_76 = true := by decide +kernel
private def cert_77 : LeafCert := ⟨[⟨1689,6,1362342089460,5,[(71,10),(86,1),(18,2)],1,[(81,1)]⟩,⟨4684,0,742700346762,40,[(46,4),(65,20),(66,30),(13,6),(81,5),(18,4),(86,1),(83,30),(79,20),(47,8)],1,[(91,1)]⟩,⟨1613,12,19805655682494,5,[(86,1),(16,2),(71,10),(83,10)],1,[(80,1)]⟩,⟨597,12,383549561208,5,[(86,1),(16,2),(71,10)],1,[(91,1)]⟩,⟨1113,7,10265972288088,100,[(13,11),(47,11),(82,143),(83,57),(86,3),(89,17),(91,29)],1,[(81,1)]⟩],[(13,[(70,12095432192800),(79,5078418916120),(71,23212830776960),(38,718659018000),(81,43623946187030),(29,3182604543448)]),(16,[(93,1773902939820)]),(18,[(81,27015404815080),(92,90103018060),(29,712076212056),(30,3520090950904),(93,18428659969280)]),(19,[(91,121168855980)]),(25,[(81,24504950378920)]),(29,[(86,15231471524654),(71,282547342871640),(83,143665754347500),(84,17282855481980),(88,2134312443956)]),(30,[(48,227380353156),(81,13924549935780),(66,7830838836040),(83,16201493269720)]),(31,[(76,3402469906220),(86,5093148893580),(93,1493673651690)]),(32,[(81,3081024094830)]),(38,[(83,5283180463880),(91,4763639103260),(81,10650928293610),(79,14848034834600)]),(40,[(79,32422085336520),(81,3081024094830)]),(43,[(86,3127755237948)]),(49,[(65,30620388416200)]),(50,[(93,1493673651690),(79,1136901765780),(86,1965393655632)]),(65,[(92,39309012410800),(90,8506174765550),(70,282625811820000)]),(66,[(93,108034617007900)]),(70,[(91,122564083149950)]),(71,[(93,461042208113300),(92,71636076633550),(81,162505664649350),(79,179509186332300)]),(76,[(91,164076704114700),(79,76468685966200)]),(77,[(91,18224116087550),(82,3353450433300)]),(78,[(82,3353450433300)]),(79,[(87,266510189880),(90,86719133692400),(82,314955370383500),(81,132464690618150),(83,84065566833600)]),(81,[(81,135440708789650),(93,37611148583800),(91,72654460391100)]),(82,[(89,9653854237940)]),(83,[(91,92108553223000),(86,6811710447300),(93,165886021117850),(83,366519447907800),(92,150391002017850)]),(84,[(91,53807980924800)]),(86,[(93,26181448480000),(92,7415946375145)]),(87,[(91,1311761838005)]),(88,[(92,1423211037710)]),(90,[(91,9414980183725)]),(91,[(92,23040553494600),(91,31677328229675)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_77 : checkLeaf ((((extra_c3 ++ [⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩]) ++ [⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩]) cert_77 = true := by decide +kernel
private def cert_78 : LeafCert := ⟨[⟨1240,0,109028135931566251884,100,[(17,13),(43,13),(70,133),(71,200),(83,67),(86,13),(89,13),(90,33)],1,[(81,1)]⟩,⟨589,7,16223281111738622064,20,[(16,4),(13,2),(46,2),(86,1),(15,2),(73,10),(83,30),(90,5),(18,2)],5,[(51,2),(71,10),(86,1),(90,5),(81,5)]⟩,⟨5456,0,12702882605586474048,10,[(70,10),(86,1),(79,10),(80,5),(51,2)],5,[(71,20),(83,10),(90,5),(16,2),(81,5),(86,1)]⟩,⟨1673,6,159571454689205858112,100,[(18,30),(71,100),(73,50),(83,50),(86,5),(87,3)],5,[(71,10),(81,5),(86,1),(90,5),(43,2)]⟩,⟨597,7,33916589167599005736,5,[(86,1),(16,2),(71,10)],5,[(71,10),(90,5),(83,10),(51,2),(86,1),(81,5)]⟩,⟨5460,0,35975954716483322904,5,[(86,1),(71,10),(43,2)],100,[(18,20),(70,150),(71,50),(73,100),(81,75),(83,50),(87,3),(90,100)]⟩,⟨5444,9,66204832465391216784,100,[(43,40),(70,50),(71,150),(81,25),(83,50),(86,10),(87,3)],1,[(90,1)]⟩],[(9,[(90,367278148466924537040)]),(11,[(81,317065975188734130)]),(13,[(78,12173153024619110040)]),(15,[(81,15722611605260689500)]),(16,[(84,46156466938249351200),(81,473015211943694337780),(85,547395866610533289360),(78,282180795554315056080),(77,159568720129623794880)]),(19,[(79,23677050781857747120),(82,224455172872529140080)]),(24,[(81,427823646308143451790)]),(28,[(81,73830346888492200240)]),(35,[(86,184035748360827000)]),(36,[(90,226098060379622241360),(82,446862565876270403640)]),(38,[(83,62841139673045636760),(87,2905301070840584988),(77,48537473085451091280),(79,117962104846685301840),(85,10812741270080789160)]),(39,[(78,44367348069278245440)]),(41,[(86,10405186320807335904)]),(43,[(78,88864842432395628720),(84,183861953458790853840),(80,140847533612961943680),(86,107871239251993741128),(83,496730133341185790640)]),(45,[(78,29001388000031314560)]),(46,[(82,516957615761299294560)]),(48,[(79,18553396828903973520)]),(50,[(86,24321565248950256276),(79,491830342275516385680),(83,1115704484170456348080),(80,488635937167239253920)]),(51,[(79,118043789744820659280),(86,100329513581281338156),(77,253853774194451349600)]),(65,[(83,386736957784966252200)]),(66,[(82,2017805449300174597800),(78,1055224212058700263800)]),(68,[(81,1325486588004823324050)]),(70,[(82,3414854421923557641600),(87,25618451010311191560),(80,1564288570579149551400)]),(71,[(81,4591866033248753398800),(85,7092055389985744031700),(80,1750422388321357786200),(82,4866750782647343865000),(79,3319240808720428930800)]),(74,[(79,958713103317334147200),(87,80527350184672608360)]),(75,[(90,712621849234865103600)]),(76,[(83,863410442868314576400)]),(77,[(90,1957481103581417469000),(81,449353017295179886950)]),(78,[(87,24793563828552264240),(79,730532271671546942400),(81,34879014827058714000),(78,767051793843481660800)]),(79,[(87,21812470109559098640),(81,664319122068862626600)]),(80,[(83,448726761233186756100),(80,3930108420925496700),(86,116718715366870740750)]),(81,[(81,868260044092289551425),(82,1687039894248055616850),(90,249147178446751323765)]),(83,[(90,371192910782012107140)]),(84,[(90,1930056107304804993140)]),(86,[(90,164408457683371496848),(86,34133484207762635718)]),(87,[(90,61187869573499416594)]),(88,[(90,7631093560303162752)]),(90,[(90,618626179485767158200)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_78 : checkLeaf (extra_c3 ++ [⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,-1,1⟩]) cert_78 = true := by decide +kernel
theorem solve_c3 (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hctx : ∀ v ∈ caseForms 7 6 4 3, 0 ≤ evalV v w) : Sol w := by
  rw [← extra_c3_eq] at hctx
  refine split_lin_pos _ ⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
  ·
    refine split_lin_pos _ ⟨-1,1,-1,1,1,1,-1,1,1,-1,1,1,-1⟩ ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
    ·
      refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
      ·
        refine split_lin_pos _ ⟨-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩ ⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
        ·
          exact leaf_sound _ cert_51 w hnn hsum hbase hctx check_leaf_51
        ·
          refine split_lin_pos _ ⟨-1,-1,1,1,-1,1,1,-1,1,1,-1,-1,1⟩ ⟨1,1,-1,-1,1,-1,-1,1,-1,-1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_52 w hnn hsum hbase hctx check_leaf_52
          ·
            exact leaf_sound _ cert_53 w hnn hsum hbase hctx check_leaf_53
      ·
        refine split_lin_pos _ ⟨-1,-1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ ⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
        ·
          exact leaf_sound _ cert_54 w hnn hsum hbase hctx check_leaf_54
        ·
          refine split_lin_pos _ ⟨-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1⟩ ⟨1,-1,1,-1,-1,-1,1,-1,1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_55 w hnn hsum hbase hctx check_leaf_55
          ·
            refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
            ·
              refine split_lin_pos _ ⟨1,-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩ ⟨-1,1,-1,1,1,1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
              ·
                refine split_lin_pos _ ⟨-1,1,1,-1,1,1,-1,-1,1,-1,1,1,1⟩ ⟨1,-1,-1,1,-1,-1,1,1,-1,1,-1,-1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                ·
                  refine split_lin_pos _ ⟨1,1,-1,1,-1,-1,-1,1,-1,-1,-1,1,-1⟩ ⟨-1,-1,1,-1,1,1,1,-1,1,1,1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                  ·
                    exact leaf_sound _ cert_56 w hnn hsum hbase hctx check_leaf_56
                  ·
                    exact leaf_sound _ cert_57 w hnn hsum hbase hctx check_leaf_57
                ·
                  exact leaf_sound _ cert_58 w hnn hsum hbase hctx check_leaf_58
              ·
                exact leaf_sound _ cert_59 w hnn hsum hbase hctx check_leaf_59
            ·
              refine split_lin_pos _ ⟨1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1⟩ ⟨-1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
              ·
                refine split_lin_pos _ ⟨1,-1,1,-1,1,-1,1,-1,1,-1,-1,-1,-1⟩ ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                ·
                  exact leaf_sound _ cert_60 w hnn hsum hbase hctx check_leaf_60
                ·
                  refine split_lin_pos _ ⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩ ⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                  ·
                    exact leaf_sound _ cert_61 w hnn hsum hbase hctx check_leaf_61
                  ·
                    refine split_lin_pos _ ⟨1,-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1⟩ ⟨-1,1,1,-1,1,1,-1,-1,1,-1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                    ·
                      exact leaf_sound _ cert_62 w hnn hsum hbase hctx check_leaf_62
                    ·
                      exact leaf_sound _ cert_63 w hnn hsum hbase hctx check_leaf_63
              ·
                exact leaf_sound _ cert_64 w hnn hsum hbase hctx check_leaf_64
    ·
      refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
      ·
        refine split_lin_pos _ ⟨1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,-1⟩ ⟨-1,1,1,1,1,1,-1,-1,1,1,1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
        ·
          refine split_lin_pos _ ⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            exact leaf_sound _ cert_65 w hnn hsum hbase hctx check_leaf_65
          ·
            exact leaf_sound _ cert_66 w hnn hsum hbase hctx check_leaf_66
        ·
          refine split_lin_pos _ ⟨1,-1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1⟩ ⟨-1,1,-1,1,1,1,-1,-1,1,1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            refine split_lin_pos _ ⟨1,-1,1,-1,-1,-1,1,-1,-1,-1,1,-1,1⟩ ⟨-1,1,-1,1,1,1,-1,1,1,1,-1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
            ·
              exact leaf_sound _ cert_67 w hnn hsum hbase hctx check_leaf_67
            ·
              refine split_lin_pos _ ⟨-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,1,-1,1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
              ·
                exact leaf_sound _ cert_68 w hnn hsum hbase hctx check_leaf_68
              ·
                exact leaf_sound _ cert_69 w hnn hsum hbase hctx check_leaf_69
          ·
            exact leaf_sound _ cert_70 w hnn hsum hbase hctx check_leaf_70
      ·
        refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
        ·
          refine split_lin_pos _ ⟨1,1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩ ⟨-1,-1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
          ·
            refine split_lin_pos _ ⟨1,-1,-1,1,1,-1,-1,1,-1,1,1,1,-1⟩ ⟨-1,1,1,-1,-1,1,1,-1,1,-1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
            ·
              exact leaf_sound _ cert_71 w hnn hsum hbase hctx check_leaf_71
            ·
              refine split_lin_pos _ ⟨1,1,-1,1,-1,-1,-1,1,-1,-1,-1,-1,-1⟩ ⟨-1,-1,1,-1,1,1,1,-1,1,1,1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
              ·
                exact leaf_sound _ cert_72 w hnn hsum hbase hctx check_leaf_72
              ·
                refine split_lin_pos _ ⟨-1,1,-1,-1,-1,1,-1,1,-1,-1,-1,-1,1⟩ ⟨1,-1,1,1,1,-1,1,-1,1,1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                ·
                  exact leaf_sound _ cert_73 w hnn hsum hbase hctx check_leaf_73
                ·
                  refine split_lin_pos _ ⟨1,1,-1,1,1,-1,-1,1,-1,-1,1,-1,-1⟩ ⟨-1,-1,1,-1,-1,1,1,-1,1,1,-1,1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
                  ·
                    exact leaf_sound _ cert_74 w hnn hsum hbase hctx check_leaf_74
                  ·
                    exact leaf_sound _ cert_75 w hnn hsum hbase hctx check_leaf_75
          ·
            exact leaf_sound _ cert_76 w hnn hsum hbase hctx check_leaf_76
        ·
          exact leaf_sound _ cert_77 w hnn hsum hbase hctx check_leaf_77
  ·
    exact leaf_sound _ cert_78 w hnn hsum hbase hctx check_leaf_78

theorem valid_c4 : ValidOrder1241 3 4 6 7 := valid_base
def extra_c4 : List Vec13 := [⟨0,0,0,1,-1,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,1,-1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,-1,0,0,0,0,0,0⟩,⟨-1,1,1,-1,1,1,-1,-1,1,1,-1,1,1⟩,⟨-9,1,1,11,1,1,-9,1,1,1,-9,1,1⟩,⟨-39,11,11,11,11,11,11,11,11,11,-39,11,11⟩,⟨-1,-1,-1,-1,9,-1,-1,4,-1,-1,-1,-1,-1⟩,⟨-6,4,4,-6,4,4,-6,-1,4,4,-6,4,4⟩]
theorem extra_c4_eq : extra_c4 = caseForms 3 4 6 7 := by rfl
private def cert_79 : LeafCert := ⟨[⟨5290,8,901984949189643377618604,5,[(86,1),(83,10),(67,10),(40,2)],1,[(90,1)]⟩,⟨2645,8,2884314810352003226032428,1,[(90,1)],5,[(86,1),(83,10),(67,10),(40,2)]⟩,⟨1225,4,2082573444482786665944666,1,[(85,1)],1,[(81,1)]⟩,⟨5226,8,4333299296948690217497964,5,[(67,10),(40,2),(86,1)],1,[(90,1),(83,2)]⟩,⟨6438,4,154089281041471872069336,1,[(81,1)],5,[(18,2),(86,1),(67,10)]⟩,⟨1737,4,5478399097993335585800520,5,[(18,2),(86,1),(67,10)],1,[(81,1)]⟩],[(2,[(81,2333705993544595166483250)]),(11,[(81,2671704726049507374656100)]),(12,[(81,2863085115644619098163480)]),(13,[(80,5417190978836460836070960),(86,1050662232800807851708638),(82,4379749696357163231206620),(77,6987866653218543987810960),(40,601783198497746707621608)]),(14,[(78,1158520213602880032104640)]),(15,[(40,39982159062092692347408),(67,18545379841102191647148480),(83,11581066921817934928838460)]),(17,[(67,20107247657872234720239720),(78,1982614492353851144644680),(84,57277701575595226634040),(86,1493108010818898301544912)]),(18,[(86,1359720529226162500225348),(18,1925253940321495879557264),(83,8761494887689214857585280),(79,121000586953731668639280),(90,5336816669107108868422080)]),(25,[(67,1802661783593351169626280)]),(26,[(89,197820566020860004134000),(43,646101934011277075920456),(28,359139522373779094196832),(65,5502184508994294820149000),(75,3120242178417323332622040),(86,2545116314158209170714544),(81,3367763514784080497776020),(80,2573039142930167938911060)]),(28,[(86,2994865849243406368838190),(65,2303909058124594181154960),(83,9769572503701133275343620),(80,6214270863492600771560940),(82,8680137909960184794382740)]),(29,[(82,3880211748884532871997220),(78,937719104853469128917760)]),(32,[(86,2022020328196583783544762),(80,97382429558041721413320),(67,15355776187607149339705440),(77,6831740847284849945457360)]),(33,[(67,7822483844639796560061240)]),(40,[(86,2327008244170188842912484),(83,11642894406468728278819240),(67,36614810605278979243344240),(65,265672798430429375619480),(80,14211613890364965049077300)]),(43,[(81,6364470131084739653383470),(82,17791843371566018314978440),(83,3106661534507742138841960),(77,4151991574781399871811080)]),(47,[(83,2633968257376978782583200)]),(48,[(80,2781755293797172347187500),(67,10763895701006812952216640)]),(65,[(78,4751782876739014303710600)]),(67,[(85,85859118670436806527201600),(87,2786922508982623108614000)]),(68,[(81,23900199234917637256618950)]),(70,[(78,77717120686958691842428800)]),(71,[(82,43002232601701302454585500),(83,30819410727735652294436800)]),(77,[(83,5216670947537035183226700),(81,16425670339694941389076650)]),(78,[(80,39587122426398143410400400),(84,5415944175553556684754000),(89,4140490720893715146079440),(86,8091308091693456776420010)]),(80,[(81,30733025535297212240615700),(83,111757731282948632019379450)]),(81,[(84,26818186277122922814889350),(83,45202826322345952411869150),(86,2405882957271540259937820),(90,22504008343045873556603625),(85,4947682091946637662185325)]),(82,[(83,10971682538257089975831600),(89,10583288832057220257824340),(86,1128532697956254094233840)])],[(⟨1,-6,-10,1,1,6,9,9,-6,30,-21,3,-16⟩,112481045283043837422000),(⟨13,-6,5,13,-30,0,-1,-1,-6,9,8,-11,11⟩,132883257159468637192800),(⟨2,-4,2,2,1,20,-4,-4,-4,-30,1,0,15⟩,42668751781452875225400)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_79 : checkLeaf (extra_c4 ++ [⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩]) cert_79 = true := by decide +kernel
private def cert_80 : LeafCert := ⟨[⟨2133,9,528356473113428784,5,[(86,1),(28,2),(67,10)],1,[(90,1)]⟩,⟨1225,4,183886308248628432,1,[(85,1)],1,[(81,1)]⟩,⟨1737,4,43293029054985216,5,[(18,2),(86,1),(67,10)],1,[(81,1)]⟩],[(11,[(90,190109038371454350)]),(12,[(81,29248194385155000)]),(13,[(79,1256391813294720),(86,108043251855328404),(80,75579641434465520),(84,404517447517817160)]),(14,[(77,1327104861721440),(79,354577730139360)]),(17,[(78,8299452528012720),(87,37826328869139582),(79,511615265884284000),(84,4345617509107182660),(80,65146431310698020),(81,435306913436848080),(85,691831072825561830),(77,9927162084119280)]),(18,[(80,254664781191105420),(88,44958437202898140),(78,99485171817985680),(77,98672399291177040),(90,758793075981531300)]),(19,[(78,945540613704960)]),(26,[(86,33035207164545360)]),(28,[(80,515061798822115680),(86,49179779107347588),(79,836549368950099360),(84,531314552228268840),(82,2337741660342090840)]),(29,[(83,325492084260940440),(87,23070238575391224)]),(30,[(87,6936546775960584),(82,876899790331441080)]),(31,[(90,625418065075479750),(82,684984228467901720)]),(32,[(80,21214558954613840)]),(34,[(83,18277455364614120),(82,267640233073515720)]),(38,[(83,1074488103244214760),(81,632532371578749420)]),(39,[(77,130603584407040)]),(40,[(80,41956347602375200)]),(43,[(82,684760254322169400),(90,627460913124481950)]),(47,[(83,443980962659902800)]),(48,[(88,85832540721043104)]),(51,[(77,1103130715989120)]),(53,[(77,3016869456297600)]),(58,[(78,2954814417828000)]),(66,[(90,1738986540659877150)]),(67,[(85,16996705903780567200),(80,2892998470584690000),(81,442713423548851500),(79,178282586595451800)]),(68,[(79,3733866592792717800)]),(70,[(81,5652594148025397300),(82,21257174568565173600),(90,1251252756160752600)]),(74,[(81,4924330016869385400)]),(75,[(78,6624701796160800),(82,1562201408080407000),(87,148857344633225760),(83,448115775271435800)]),(77,[(90,5061534401541000),(86,280305809766622800),(81,405920948929789200)]),(78,[(86,115786038619665120),(81,403852578837309600),(80,103708943238806800)]),(79,[(90,2075858810069160000),(81,605455879818981000)]),(80,[(81,834373680585439400),(90,1228960191127424800)]),(81,[(85,242672816455227300),(90,1534993189939978050)]),(82,[(89,1054352798442031200)]),(83,[(86,1238266259562267030),(85,601477920522078750)]),(86,[(86,67389839361744576),(90,1060405849029784125)]),(90,[(90,471082947650713575)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_80 : checkLeaf (extra_c4 ++ [⟨1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1⟩]) cert_80 = true := by decide +kernel
theorem solve_c4 (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hctx : ∀ v ∈ caseForms 3 4 6 7, 0 ≤ evalV v w) : Sol w := by
  rw [← extra_c4_eq] at hctx
  refine split_lin_pos _ ⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩ ⟨1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
  ·
    exact leaf_sound _ cert_79 w hnn hsum hbase hctx check_leaf_79
  ·
    exact leaf_sound _ cert_80 w hnn hsum hbase hctx check_leaf_80

theorem valid_c5 : ValidOrder1241 3 4 7 6 := valid_base.swap_a
def extra_c5 : List Vec13 := [⟨0,0,0,1,-1,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,-1,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,-1,0,0,0,0,0⟩,⟨-1,1,1,-1,1,1,-1,-1,1,1,-1,1,1⟩,⟨-9,1,1,11,1,1,1,-9,1,1,-9,1,1⟩,⟨-39,11,11,11,11,11,11,11,11,11,-39,11,11⟩,⟨-1,-1,-1,-1,9,-1,4,-1,-1,-1,-1,-1,-1⟩,⟨-6,4,4,-6,4,4,-1,-6,4,4,-6,4,4⟩]
theorem extra_c5_eq : extra_c5 = caseForms 3 4 7 6 := by rfl
private def cert_81 : LeafCert := ⟨[⟨1737,4,21953758913004960,5,[(67,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨2645,7,19286380319348880,1,[(90,1)],1,[(91,1)]⟩,⟨1225,4,46812222099496368,1,[(85,1)],1,[(81,1)]⟩,⟨5418,7,2608889904157536,1,[(91,1)],1,[(90,1)]⟩,⟨2645,8,20262195459089280,1,[(90,1)],5,[(86,1),(67,10),(40,2)]⟩,⟨6438,4,7650438486589872,1,[(81,1)],5,[(67,10),(17,2),(86,1)]⟩,⟨5290,8,4547237291362944,5,[(86,1),(67,10),(40,2)],1,[(90,1)]⟩],[(2,[(81,21643065802824350)]),(3,[(67,238587705492485760)]),(4,[(81,29154139693876480)]),(8,[(67,81036354628848960)]),(9,[(81,2330668508297040)]),(12,[(67,101612114586479520)]),(13,[(80,12525997547671200),(68,2919086892125280),(79,76038297469115040),(83,245629102516156800)]),(14,[(79,3963132891073440)]),(17,[(67,44472203154714240),(83,192969155048379840),(65,41626714687655040)]),(18,[(88,5583492090327744),(71,49194136383976800),(67,17367841411980480),(72,56329093631534400),(86,36543354525218016),(83,316782879861916800),(79,49058920869844320),(18,43907517826009920),(80,13106107072672560),(75,72805119656143680)]),(25,[(67,37158532835703840)]),(26,[(86,3872555705489760)]),(28,[(80,33623732039470560),(30,1343574925441056),(82,41843566132948800),(86,22138934214995568),(79,56714423887595520)]),(32,[(89,1010674876939776),(32,209927540866464),(78,1519098072104160),(91,9360479447083440),(80,2440038415983120)]),(38,[(81,62115411276212990)]),(40,[(80,25637231888385120),(79,2102648379652800),(43,513747155287296)]),(42,[(67,17699831491530240)]),(43,[(82,136477036236515040)]),(45,[(65,16799573726553600)]),(48,[(86,1694865096265824)]),(52,[(67,406482489407311200)]),(65,[(90,371879837677890000),(91,1063955588364320400)]),(67,[(80,121995775019412000),(89,163884482725599360)]),(68,[(84,612503590130373600),(89,76617885431210400)]),(70,[(82,992505585127543200),(81,542121806723008600)]),(74,[(81,154733786691847150)]),(75,[(82,562347304424798400)]),(76,[(77,32623153104038400)]),(77,[(79,43172585235813600),(81,40269022071952500)]),(78,[(81,190200650498493300),(83,396954292399920000),(80,56501805574177200),(89,34426247913904320),(91,21043944629352000)]),(79,[(87,1702685646209520),(81,110618011195136100),(91,846623321623731600)]),(80,[(91,279985453379616600),(82,207048395237788800),(80,23902850698804800)]),(81,[(81,54534788535201725),(91,37893214464544025),(83,157585986982466200),(84,188301676851608450)]),(82,[(86,36614097638377200)]),(83,[(91,478996990742588400)]),(86,[(91,66482795564208000)]),(89,[(91,32757994842429600)]),(91,[(91,13691808203286600)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_81 : checkLeaf ((extra_c5 ++ [⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩]) ++ [⟨1,-1,1,-1,1,-1,1,1,-1,1,-1,1,-1⟩]) cert_81 = true := by decide +kernel
private def cert_82 : LeafCert := ⟨[⟨1737,4,154728958418256,5,[(67,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨6438,4,62185005153744,1,[(81,1)],5,[(67,10),(17,2),(86,1)]⟩,⟨2645,8,114818341062120,1,[(90,1)],5,[(86,1),(40,2),(67,10)]⟩,⟨5162,8,289470783459600,100,[(40,40),(67,200),(81,25),(82,50),(83,50),(86,10),(87,3)],1,[(91,1)]⟩,⟨1225,4,146760776978904,1,[(85,1)],1,[(81,1)]⟩],[(0,[(81,174741153018060)]),(9,[(81,140285785023340)]),(11,[(81,222078700132520)]),(13,[(40,60116229090480),(86,45678976591704),(80,128114878230960),(77,383446595910960),(83,1108935958703040),(78,94591173099060),(79,444178266408960),(81,114841568020840)]),(14,[(68,141758614007520),(40,60806853267120)]),(17,[(83,811618678497120),(67,480683422943280)]),(18,[(26,55109424219048),(86,53192676327462),(83,704478988808040),(73,1039680524352780),(18,101521811965956),(91,511905653808720),(87,14662511161698),(77,194035343284080)]),(22,[(78,258085596829280)]),(26,[(32,2055584246160),(67,675588057461520),(50,35748771139440),(26,12055905902016),(91,560087925926040),(78,38017567795520),(83,699355867024080),(86,106286345987688),(48,8157566756304)]),(27,[(67,146705868605760)]),(28,[(86,115729334553648),(79,1462742679840),(83,140643776796960)]),(32,[(87,18965091489840),(83,306449370433920),(82,575545080646560),(77,304888624577520)]),(33,[(67,1129436100726720)]),(34,[(78,94372242155960)]),(39,[(67,188761113872160)]),(40,[(80,189569558392920),(40,89303317562832),(78,375275427074880)]),(41,[(78,543429332122240)]),(42,[(67,471999124710720)]),(43,[(82,1116612341249520)]),(48,[(67,685117049859360),(86,30541353922080)]),(49,[(78,149530531576520)]),(53,[(67,2145029985307200)]),(66,[(78,245491472690100)]),(67,[(85,1379309656318200),(87,120877351008720)]),(68,[(72,84581023567200)]),(69,[(78,1788528383654800)]),(77,[(81,279991419785600),(91,1863419490748200)]),(78,[(80,97598260625800),(81,1803127805755550),(85,916558786980100),(86,303897225779410)]),(80,[(81,164028197660900),(82,1550641013155800),(80,320287195577400)]),(81,[(91,593847359533400),(82,1025900595976850),(81,347373096082425),(83,2372183446415250),(86,9641915564865),(84,3143045573570950)]),(82,[(88,71146016104320),(91,1372190682891000)]),(83,[(91,188921492565000)]),(87,[(91,7881332989140)]),(91,[(91,374631958408800)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_82 : checkLeaf ((extra_c5 ++ [⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩]) ++ [⟨-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1⟩]) cert_82 = true := by decide +kernel
private def cert_83 : LeafCert := ⟨[⟨2644,0,12344023360941078380231944,40,[(29,2),(86,1),(81,5),(17,4),(70,50),(83,10),(28,14),(13,2),(73,60)],1,[(90,1)]⟩,⟨2693,3,3390822427111578156489440,5,[(36,2),(67,10),(86,1)],1,[(82,2),(83,2),(90,1)]⟩,⟨1225,4,6228768085070923105264440,1,[(85,1)],1,[(81,1)]⟩,⟨2693,4,1541501900198733730086288,5,[(36,2),(67,10),(86,1)],1,[(83,2),(90,1)]⟩,⟨2197,9,4934585107251727990693112,5,[(67,10),(28,2),(86,1)],1,[(83,2),(90,1)]⟩],[(0,[(90,188939123703767658092240)]),(13,[(87,166016033987627577914280),(83,15808483318975027425124560)]),(14,[(79,151987577275138424969280),(85,614203105887768892005520),(80,59519051338574995297260)]),(15,[(79,39725985934311908128360)]),(16,[(81,12293452014446427176026830)]),(17,[(90,9246602634564222132015760)]),(18,[(84,122266761550331952170842000),(85,39278716754577408285024360),(83,80490579507852118369468640),(81,4605396623231736823080970),(80,16846564653506132778841620),(79,32669632406490115864533640),(87,1035760605915331811893596)]),(26,[(84,7362887945463956061348600),(79,712995153501197639226160),(81,1444556198285630435990580),(80,643689628361455876279020),(83,10406691198579572886743400),(87,1777727142109304110224)]),(28,[(79,32629906420555803956405280),(80,16846564653506132778841620),(84,43109750497898582722008880),(87,456470531239646383342264),(89,1828355149355382708042048)]),(30,[(87,458994412930753761444392)]),(31,[(82,86756608808441214413685520)]),(32,[(89,1573646084669346178484760)]),(35,[(82,1733926980912461022429760)]),(38,[(81,26093004234363151012122230)]),(40,[(83,7096794556696235212823240),(79,1243296502492723794696640),(85,3673788226844985900245300),(80,1485869331268685559409280)]),(41,[(83,68222665357676822972819360),(86,3507292085133352767353176)]),(42,[(83,54207746966936774039744640)]),(43,[(87,43214148759670876501244),(82,91162150716697382752382880)]),(47,[(86,1261614694558768814520136)]),(48,[(81,424174312086890431986090),(84,2695908863363140961099680),(88,428675209352783879014856)]),(51,[(90,1320596516696339854178480)]),(66,[(87,2999622184241825067121360),(77,6876398197686840947264400),(78,3860134479904373953774800)]),(67,[(85,688773137629684821622874500),(82,459683175998899319359547600),(80,34894570750972553020361700),(81,513775220412209830221945050),(79,84819318619852436322854000)]),(68,[(82,121053666649005720318213600)]),(69,[(77,973617628371468134969600)]),(70,[(83,248175518749909656473194800)]),(71,[(81,33429331151929090339571250)]),(73,[(78,3860134479904373953774800),(77,6876398197686840947264400)]),(75,[(82,153586335456833521291650600),(86,4817676459881113428787420),(77,6082577754629531453650000),(78,12083301579305111244435600)]),(77,[(90,6259454419118128773666200),(79,808870255381525963095800),(81,4454070891798520630816650),(86,7974773794757849201492740)]),(78,[(81,5244782758672999402214350),(86,4470267882555565843837900),(90,159182455266840668355400)]),(79,[(90,75667831532500878018026100)]),(80,[(90,38451395788011507933741300)]),(81,[(81,99510497187349970054292225),(85,113855135036790081879239925)]),(83,[(85,147745883785999068275421200),(86,59533759054753474219002040)]),(84,[(90,185144951044626130362830700)]),(86,[(86,3547149332931054520762178)]),(90,[(90,40532793160900178398955000)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_83 : checkLeaf (extra_c5 ++ [⟨1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1⟩]) cert_83 = true := by decide +kernel
theorem solve_c5 (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hctx : ∀ v ∈ caseForms 3 4 7 6, 0 ≤ evalV v w) : Sol w := by
  rw [← extra_c5_eq] at hctx
  refine split_lin_pos _ ⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩ ⟨1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
  ·
    refine split_lin_pos _ ⟨1,-1,1,-1,1,-1,1,1,-1,1,-1,1,-1⟩ ⟨-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
    ·
      exact leaf_sound _ cert_81 w hnn hsum hbase hctx check_leaf_81
    ·
      exact leaf_sound _ cert_82 w hnn hsum hbase hctx check_leaf_82
  ·
    exact leaf_sound _ cert_83 w hnn hsum hbase hctx check_leaf_83

theorem valid_c6 : ValidOrder1241 4 3 6 7 := valid_base.swap_c
def extra_c6 : List Vec13 := [⟨0,0,0,-1,1,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,1,-1,0,0,0,0,0⟩,⟨0,0,0,0,1,0,-1,0,0,0,0,0,0⟩,⟨-1,1,1,1,-1,1,-1,-1,1,1,-1,1,1⟩,⟨-9,1,1,1,11,1,-9,1,1,1,-9,1,1⟩,⟨-39,11,11,11,11,11,11,11,11,11,-39,11,11⟩,⟨-1,-1,-1,9,-1,-1,-1,4,-1,-1,-1,-1,-1⟩,⟨-6,4,4,4,-6,4,-6,-1,4,4,-6,4,4⟩]
theorem extra_c6_eq : extra_c6 = caseForms 4 3 6 7 := by rfl
private def cert_84 : LeafCert := ⟨[⟨5474,3,148415215503587213500781627721628012264,5,[(41,2),(86,1),(68,10)],1,[(90,1),(83,2)]⟩,⟨2645,8,1616218313401853934187413620928058406690,1,[(90,1)],5,[(68,10),(40,2),(83,10),(86,1)]⟩,⟨5290,8,744450515164590019583574292030410353244,5,[(68,10),(40,2),(83,10),(86,1)],1,[(90,1)]⟩,⟨6438,4,780976238632617373700135852546414257782,1,[(81,1)],5,[(18,2),(68,10),(86,1)]⟩,⟨5226,8,2323081704364868052627112905786379705298,5,[(40,2),(68,10),(86,1)],1,[(90,1),(83,2)]⟩,⟨1233,3,423928222957003902513401997966728896852,1,[(85,1)],1,[(81,1)]⟩,⟨1737,4,4047030970907895984016964215963301203458,5,[(18,2),(68,10),(86,1)],1,[(81,1)]⟩],[(12,[(83,3679141933017649271161150747348946101820)]),(13,[(81,8410672274665312009608362992822624597180),(80,3679325767018002771801494851890552257020),(26,95755436402303188053449596215918728700),(88,996489082915192019744035930829451041496),(86,170103826368641785979563666216569705404),(79,4174593964860223379856487585424344551100),(77,7030473390685852278419396878772717244180)]),(15,[(77,2084451491242246612565845493279950338540),(40,21967268460106579430962457356160919688),(83,4006365318487002822748698269857993550820)]),(17,[(81,2474943570978554973363817868095416388940),(86,839071231769699304773095441040863934888)]),(18,[(90,3875638907997850946578937971260997065920),(18,166117032823171134851215228950109103916)]),(26,[(80,4536261678022224948642091074277899963820),(86,285370455524570995079268100813414403694),(32,19758000614583897693898518773042439124),(84,6602469199884842959972359368099642711060),(76,7558672023282648202459918965954815159540),(90,1956258345471009028251968597713570613290),(65,1929549009577935231479158473123831440320)]),(28,[(88,776308815529073285929386600123993694920),(86,1628130100674884095879232940167816114498),(68,13943245570613671983764898628170670284220),(80,3702856863219207445361755378623923622180),(83,5074983070478864413062351594010583975260)]),(30,[(81,647190654508477907657001309377070815940)]),(32,[(81,620640223612609969299388882242219553800),(86,1721507776596739307416944044733860510602),(68,22559249979852199616804187679489284748440),(77,3939283669201169636533215253627288035160)]),(35,[(68,3359620579621486915076284643155016165260)]),(40,[(82,3983525111237102462213393703018595988160),(65,226637220720026795275370256521676593960),(86,1017579408734201257433283702583876730538),(83,1693024453555249898580809175135872993100),(80,6454085158357228817157969131785162677610),(68,13530663016405623056775991159164125046380),(72,1891668357599886524673323332533122817000)]),(43,[(68,8572166772003192212609054910442369169920),(81,2473142733108866162456237434417355173470)]),(44,[(83,2796880454850735367757452012321457168180)]),(45,[(83,2199684973596006904748031662151991652060),(82,11653534891302415071360040313909027915440),(65,2820663913644176843811328104256274026820)]),(47,[(68,835751422139278724898643814507233883360)]),(48,[(68,1481962462175259203199941658694126433940)]),(58,[(68,27862963069246379403690044489561268855500)]),(65,[(87,512516926757218862480149592266063373000),(78,12545271920536454695265660744570451970100)]),(66,[(79,4316869175876756631424882032592690317300)]),(67,[(86,6386082735853054502991350391417440612200),(77,9239248810694863738295800153262997634900)]),(68,[(80,16081516466865799349937403463145223154250),(82,80391881531224918761462466036930371201200)]),(69,[(79,4598297041976615286286807176303586584500)]),(71,[(83,18287182001399956221316183139457160071700)]),(76,[(77,44694601824131459481629832298200176472100)]),(77,[(79,1115738843870325836771448763024200001100)]),(78,[(89,5595113443581235431592048948982376810660),(86,7455388741338358565201353948321226349950),(80,19315876477681124057029929757371094675100)]),(79,[(81,48536573816644450668621509033368559875550),(80,8002077922503523678943265179339617300300)]),(80,[(81,38723156487325449967038443660092150803500),(83,68771964795588802407182550390284184221850)]),(81,[(90,2578769026264231284910327420547092464925),(81,16197205000104711874697683717145686242225),(83,20252449594267126873336017817041281616000),(82,1638041331266960400670022697278482113900),(86,5533355772258667007851231025466644740610)]),(82,[(83,65352487662065101243601687376613004584000),(86,3827757335275147462069862726396363673880)]),(83,[(90,3700585899757048689222116492323572816350)])],[(⟨-1,-4,-12,2,-1,-15,3,3,0,30,-6,5,-5⟩,25909802594824880674650170179142445000),(⟨1,-5,-14,9,1,30,1,1,-5,-20,-25,-8,10⟩,19512239836532484410320434862541401900),(⟨-20,-15,-1,30,-20,11,7,7,27,1,1,-20,0⟩,7087793598195083424157521306751736500),(⟨-21,-16,11,30,-21,-1,8,8,-15,24,6,-20,28⟩,7443591098222878150390025329570363600),(⟨-4,-12,-1,7,-4,-4,6,6,-3,30,-12,-8,-3⟩,66453445502880163644440853959282428300),(⟨-1,5,10,-3,-1,-6,-7,-7,5,-30,21,-7,24⟩,54014900483955625041081819719324690100),(⟨-19,15,-5,30,-19,1,0,0,2,-2,11,-4,-2⟩,24374482315553090173586405737694775100)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_84 : checkLeaf (extra_c6 ++ [⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩]) cert_84 = true := by decide +kernel
private def cert_85 : LeafCert := ⟨[⟨2133,9,1018139674290433328640,1,[(91,1)],1,[(90,1)]⟩,⟨4712,0,462157901618930343408,5,[(45,2),(68,10),(86,1)],1,[(65,2),(83,2),(91,1)]⟩,⟨1233,3,122231989428567423340,1,[(85,1)],1,[(81,1)]⟩,⟨4266,9,394735776183915970728,1,[(90,1)],1,[(91,1)]⟩,⟨1225,4,921380065983117704516,20,[(13,2),(18,2),(29,2),(67,30),(83,10),(86,3),(89,2),(90,5)],1,[(81,1)]⟩,⟨4712,1,228108144444566773752,5,[(45,2),(68,10),(86,1)],1,[(91,1),(83,2)]⟩,⟨5290,9,350937339276483613392,1,[(90,1)],1,[(91,1)]⟩],[(13,[(88,30778495293220487568),(89,182561424275552266944),(80,1006221577309665389760),(86,85229797735587131472),(84,1267485701335395022080)]),(17,[(85,457581362248345097880),(78,2050801050178905953280),(84,8276889763188248343840),(87,58180242540275031336),(79,3528557413699277859120)]),(18,[(91,2490018061990811358840),(83,4798226070041169990000),(80,2366454665432822141160),(82,373959007701031628880)]),(21,[(79,715864916366345688960),(81,2731115248969170546120)]),(23,[(90,309045076629400635980)]),(25,[(81,2669902630829349038740),(90,229097085597343248380)]),(26,[(85,577659684879897105240),(84,5516186689000072003680),(83,1242377150571191649600)]),(28,[(80,1217153965413552426480)]),(29,[(90,653059299739451166900),(79,95684906859733027200)]),(30,[(87,68468756877334289976),(80,66406757140720799160),(91,1461054575026641560280)]),(32,[(89,127008261814290540144),(90,858477410874185553080),(83,1169272501994970874320)]),(35,[(83,3240363742193341961760)]),(36,[(83,353083329651686217120)]),(39,[(80,18564303710854285560),(83,37838874505714408080)]),(40,[(79,742125830643244730400),(90,138939382738295420960),(84,1696628748440973420480),(89,167254118625732972336),(80,178397642138643092520)]),(41,[(81,385051093184086106575),(89,219602661125265192624)]),(43,[(91,467574151833499226520)]),(48,[(83,1036816876475213272560),(87,7284258628673102784)]),(50,[(91,14897527496935183680)]),(51,[(80,31914737856125894520)]),(65,[(82,18302649347528457232800),(87,20442117680701251960)]),(67,[(80,1777464250761036100200)]),(68,[(82,26877567766249681746000),(79,4189053687514888788000),(80,5272600661186361057600),(91,4968539159772120270600),(81,2394956296379732684800),(85,36260767331163756334200)]),(70,[(81,15191508310227610729600)]),(71,[(83,13329033892200879750000)]),(73,[(78,3058624969535628445200)]),(75,[(90,3076637125527021030500)]),(77,[(86,1121076305643047930640),(79,7814907976208908753200),(78,2220941915516608479600),(81,1213447252328442398825)]),(78,[(86,203120290910981631840),(81,4986184809823170098225)]),(79,[(81,14472544889862271044425),(91,5600818005493729544400)]),(80,[(80,1228054255041535534500),(81,6990207001912848477300)]),(81,[(81,7261598654395428305600)]),(83,[(86,4138891103056195307040)]),(84,[(90,3892414779530765102200)]),(85,[(91,940580585673298835700)]),(86,[(86,133554099638422532472),(90,643188504047353216350)]),(90,[(91,3703531756348630302600),(90,3135691021974302858500)]),(91,[(91,6867665334984510348600)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_85 : checkLeaf ((extra_c6 ++ [⟨1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1⟩]) ++ [⟨-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1⟩]) cert_85 = true := by decide +kernel
private def cert_86 : LeafCert := ⟨[⟨1737,4,5779670111001177492,5,[(18,2),(68,10),(86,1)],1,[(81,1)]⟩,⟨3157,8,16569922396819339840,5,[(28,2),(68,10),(86,1)],1,[(91,1)]⟩,⟨2133,9,33238262123462187544,5,[(86,1),(28,2),(68,10)],1,[(90,1)]⟩,⟨1225,4,22617359427390496706,20,[(13,2),(18,2),(29,2),(67,30),(83,10),(86,3),(89,2),(90,5)],1,[(81,1)]⟩],[(2,[(91,17120796889970992720)]),(8,[(80,1506925180435235980)]),(10,[(91,1125647454775579420)]),(13,[(84,28929072024310901200),(79,18580104293108030920),(66,11395101981930292000),(89,4341471062308755680),(80,14981149487033904660)]),(17,[(78,3698870207507632700),(84,229857644758575825236),(39,9154448955212192656)]),(18,[(67,98745968353627561320),(83,133650419466461079164),(86,10417322122009346986),(84,28938562893172652484),(78,8203636104688677660)]),(19,[(90,14163977969603951370)]),(26,[(84,137249104566465537800),(73,12815736545115498840),(87,244984323603950960),(75,25141169606764589840)]),(28,[(80,35448144820978705800),(82,74521319270895649520),(68,74775112140521627880),(79,48598705930845435400)]),(29,[(85,3497465622454250800),(77,16035328079087854600),(83,134587960317010339332)]),(31,[(81,3812408290227191554)]),(32,[(69,13187591861192831360),(83,20171971195596628520),(45,2619917706389127336),(48,2782415451263438784)]),(37,[(79,12375103136821274120),(89,89311604624654392)]),(38,[(81,16179572054327287776)]),(40,[(91,6538478701803716140),(75,18753125748237980320)]),(41,[(79,11762464141604408320)]),(43,[(68,12415474055042287840)]),(45,[(82,54633009806257649500),(84,60741044495913240700)]),(47,[(83,48556445873956862200)]),(50,[(89,203242782488327080)]),(58,[(79,45661019098094300800)]),(66,[(90,58319708585589006450),(80,40759377849562469400)]),(68,[(81,47117630161388667750),(91,679243940177391319500),(85,657619595724900764050),(80,124205919246990472600),(82,827623426236044990000),(78,874860825409610013600)]),(71,[(81,469016875321328845380)]),(73,[(90,40134823534442134800)]),(75,[(83,148188822886175012260),(90,126396206985086254800)]),(77,[(81,84447162030349099610),(91,33025557473827589400),(80,8107248293006034900),(86,24079491799496216430)]),(78,[(80,4804799475224174200),(90,46701679296616644150)]),(79,[(91,22497345584238141700),(81,51531159979524902530),(86,25849058668088011910)]),(80,[(90,16985938155542225975),(87,2733098752385853010),(81,41875740249598619625)]),(81,[(83,86244820894870670590),(91,43571536658288261035),(81,191061748621093514160),(85,153389636179349493185)]),(82,[(83,518017262456504364860)]),(83,[(86,32677351109924525178),(90,219187374071780021760)]),(84,[(90,574810782083815793100)]),(85,[(88,858120886571104010)]),(86,[(91,8094921493146619010),(90,21407642329310458735)]),(89,[(91,11341465253156693300)]),(90,[(90,71273725852690542625)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_86 : checkLeaf ((extra_c6 ++ [⟨1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1⟩]) ++ [⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1⟩]) cert_86 = true := by decide +kernel
theorem solve_c6 (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hctx : ∀ v ∈ caseForms 4 3 6 7, 0 ≤ evalV v w) : Sol w := by
  rw [← extra_c6_eq] at hctx
  refine split_lin_pos _ ⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩ ⟨1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
  ·
    exact leaf_sound _ cert_84 w hnn hsum hbase hctx check_leaf_84
  ·
    refine split_lin_pos _ ⟨-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1⟩ ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
    ·
      exact leaf_sound _ cert_85 w hnn hsum hbase hctx check_leaf_85
    ·
      exact leaf_sound _ cert_86 w hnn hsum hbase hctx check_leaf_86

theorem valid_c7 : ValidOrder1241 4 3 7 6 := valid_base.swap_c.swap_a
def extra_c7 : List Vec13 := [⟨0,0,0,-1,1,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,-1,1,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,-1,0,0,0,0,0⟩,⟨-1,1,1,1,-1,1,-1,-1,1,1,-1,1,1⟩,⟨-9,1,1,1,11,1,1,-9,1,1,-9,1,1⟩,⟨-39,11,11,11,11,11,11,11,11,11,-39,11,11⟩,⟨-1,-1,-1,9,-1,-1,4,-1,-1,-1,-1,-1,-1⟩,⟨-6,4,4,4,-6,4,-1,-6,4,4,-6,4,4⟩]
theorem extra_c7_eq : extra_c7 = caseForms 4 3 7 6 := by rfl
private def cert_87 : LeafCert := ⟨[⟨2645,8,299343628056,1,[(90,1)],5,[(40,2),(86,1),(68,10)]⟩,⟨1233,3,560838545064,1,[(85,1)],1,[(81,1)]⟩,⟨5290,8,3628387536,5,[(40,2),(86,1),(68,10)],1,[(90,1)]⟩,⟨1737,4,64900889832,5,[(68,10),(17,2),(86,1)],1,[(81,1)]⟩],[(10,[(92,258092805160)]),(13,[(86,137322865344),(83,1646789700720)]),(17,[(86,263460194904)]),(18,[(86,768175368),(92,502880728760)]),(20,[(79,18531820530)]),(22,[(80,190624365810),(79,197520953790)]),(24,[(80,65845977870)]),(25,[(82,1165670202480)]),(26,[(79,406540900200),(80,218755291170)]),(28,[(84,1771626142560),(83,532654112640),(79,901111682070),(80,406951352880)]),(29,[(86,152168665296),(90,526956372600)]),(30,[(81,121220220960)]),(32,[(90,18141937680)]),(38,[(82,23851402080)]),(40,[(92,178376279600),(80,503976821760),(86,84104421984)]),(41,[(86,54475755828)]),(43,[(92,178376279600),(82,7195924800)]),(48,[(80,69442842270),(84,98955418320),(79,415818178770)]),(50,[(82,116982846960)]),(65,[(91,1220964823725),(87,161626961280)]),(66,[(91,126144637800),(80,321637032000),(79,30924261900)]),(67,[(81,3241220353500),(82,7964090794800)]),(68,[(85,10794886822200),(89,1691708792400),(82,4281744765600),(91,1279523281800),(81,7350597217800),(84,11542723851600)]),(69,[(82,2461556200800)]),(70,[(92,1989676378200),(81,2712044613300)]),(71,[(81,1721588124000)]),(73,[(82,5527689595200)]),(76,[(91,1812090742275),(82,1889323293600)]),(77,[(83,1077207120000),(86,54850313580),(80,10115048400),(79,2048166631950)]),(78,[(82,1840662342000),(81,90709688400),(79,15462130950),(83,1077207120000),(80,1436222701350),(85,90709688400),(91,90709688400),(86,475372423500)]),(79,[(92,2268241336125)]),(80,[(92,1624137597200),(80,160818516000),(81,202060774200)]),(81,[(90,362767088400),(81,1338468856950),(86,922962719250),(92,591480622500)]),(83,[(83,2733484362000),(92,6264416646000)]),(84,[(92,4751573698800)]),(86,[(86,88228361940)]),(90,[(92,4935924853700),(90,2424404419200)]),(91,[(91,702833959800)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_87 : checkLeaf (((extra_c7 ++ [⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩]) ++ [⟨1,-1,1,-1,1,-1,1,1,-1,1,1,1,-1⟩]) ++ [⟨1,-1,1,-1,1,-1,1,1,-1,-1,1,1,-1⟩]) cert_87 = true := by decide +kernel
private def cert_88 : LeafCert := ⟨[⟨6438,4,319032707149008437507570154415133311988841975332421461517416,1,[(81,1)],5,[(68,10),(17,2),(86,1)]⟩,⟨4394,9,229046589886301736987648294787287598356280943599092556321864,1,[(91,1)],1,[(92,1)]⟩,⟨1240,0,4634422812553516459218733277442190231889889818236527780696,10,[(67,20),(68,10),(83,10),(86,1),(89,2)],1,[(81,1)]⟩,⟨5290,8,598655282151442551876097625618016429702318855802481129829624,5,[(40,2),(86,1),(68,10)],1,[(90,1)]⟩,⟨4394,4,8261624765191261236553035330231096995577301550470423883368,1,[(91,1)],10,[(73,10),(81,5),(92,10),(86,1),(17,2)]⟩,⟨1737,4,1824477129788434703819189401196078216349383608179962432923296,5,[(68,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨2645,8,369803951464946782985639022580862692074096242835619954391272,1,[(90,1)],5,[(40,2),(86,1),(68,10)]⟩],[(13,[(77,1188798071864460836786659219604735880744871296201976195585840),(81,2284232396508418758670586853899300254525887110118843695976080),(78,760659308213894634604720230568796963928758861548103278094480),(79,2861812393630002201604600726626074361181679259303301205843360),(68,3853037452136920681799420559423530932954822037274231710117800),(80,634645415453723241340734341055045951740648356948202469245600),(83,4024570741888540585513900502495068190183189938574698829007200)]),(18,[(86,85516007271416603754716410744728954822644371558118330120944),(83,3030748927647007694606288798414676231803712429917390874643440)]),(23,[(68,175914691148969566321722595154653781151092169325038539805240)]),(26,[(32,239500723848075930558696471626998563262570841622282670405424),(92,3581749422133063751990205558480140994066397009194917150443040),(76,3697164409609207960559541139415082635799302930082510780291120),(29,61000870931676658626697361608672925243630994287987482410864),(86,10252575048409036441962882946093388704481449515559668543168),(80,362669690521560422536807633325784445666428907177882818242120)]),(28,[(81,885443289504343973736304301793334855257964031647814748651500),(79,30742792164333811509755357636150765180366544589513688254160),(83,4246156587471660946154746320559670302785948818653875031938800),(86,1288533110465801400460468870774674940499462419683235886071960),(68,8504658600432684911511477502817344261092862525555185600793520),(80,161880693838974619522373700348790488882556708070047674128480),(92,461438442082409622388525238922837390709552777897642598563400)]),(32,[(78,149082629749402730410126401188297202156411671798322380798080),(77,3118179126648814269069839509386286065833731019256280232318720)]),(37,[(83,8569261097665703787860299216027072259496159569196633150240),(78,25910439485382686123489437344210231254302271218185886037600)]),(38,[(82,16508390094608474658498852271378470248198712761027560823280)]),(40,[(78,835708331453335802146097760176687388291863046751442370555040),(92,1527360528021810853273325351994357700014232768740995814710240)]),(41,[(81,5358832773660573050710366818461311924114043346620482983278145)]),(43,[(77,406744020116156504613162710174740396959099821387268926796320)]),(44,[(68,1877517754275923153186616731148039133866376087046170829928720)]),(48,[(80,188012870481635507916543465847265350632178265624518151568280)]),(50,[(81,1127933780790768677439914179025871612563385914392402168729940)]),(51,[(68,1402197251431676411130378666621354316967906144747291387583120)]),(67,[(79,5333762272809861489127942011498278830754653737684985640326800),(89,240842321241241186550892591327633254717951710278540045539360)]),(68,[(79,10352128855340027824015540137542464188554897150103533627098200),(80,13148827848607323545389322103368355216885030851738901473552300),(87,271619918792146412713337220308955743085045775601011938002020),(90,7824350342801343811048028569045725743772804850912997594620500),(86,1528556043436299857673115181120162930982947659441596622497840),(91,39741845886042630168915666568791246195144167188329554393949400),(92,15643376647920209893970514077309056337560484357264972777357300)]),(77,[(79,3546860309851801833875357663458672916664839095664320824108800),(82,9490544809672149795323120156318932779753757087546306934845200),(81,2003627821979480924479331825249238701053221666264626354120075)]),(78,[(87,102902076185771528848886342564042089915948643287072433266360),(81,6958028503255555275397405468263937589740809027281673342090975),(92,1222778277729213326984658056356394083742850818754084414238200),(89,2174459849856896938248378766000577909436192985686640614477920),(90,214179237450240325619507392938068862943326466299677656072600),(86,890452556413429257546108707946694136246311480733182517014960),(83,12079795427649346316059956602582928879930159328627126554281600)]),(79,[(83,4864982890611383778409019368560093632917766226785109766899600),(80,948207936273871913262746414499472905378751847723413057943000),(92,1229170708710405297297934379513401367254797427014158541005400),(81,11421267197407996769395603651213286048632816899153754084962975)]),(80,[(91,730227961507807838123516258850217804514997621246963840249900),(81,7465676241298321251314305325897238322375287657925943518233700)]),(81,[(92,9352050738425867062380374983269988960510513500504076818376350),(83,16069127391290772145990658448343226960069600426447686409463700)]),(82,[(83,5872240609413248512879741438788972050474032709107666487503200),(88,2449953106242857748653589875454768368839327345984646654287680)]),(86,[(91,1833578604597787150003920554741658092644784408729511614815320)])],[(⟨0,5,-12,6,0,-17,2,-4,7,30,-13,-2,-19⟩,9600022050779882834375256809076980695975126432726150196600),(⟨1,10,-17,-8,1,3,-27,30,9,18,-14,-20,-19⟩,3677355136540617943785939777370856923104082168169057767200),(⟨3,10,-1,-11,3,5,-10,-4,10,-30,13,-8,9⟩,35258328275113949969999963049738112280471418781897597463400),(⟨2,-11,8,-1,2,-12,8,-6,-4,30,-2,4,-10⟩,6799575463702410062263330294167598497498755265924075728400),(⟨-1,-2,4,9,-1,-8,-2,1,-2,30,-9,-1,-24⟩,2241009682129865183061909549050344052044291172235240102200),(⟨4,0,-2,2,4,-5,20,-30,0,-2,-8,-3,6⟩,5070310348404043126289754822776623978373663874970852882600),(⟨-17,0,-5,30,-17,4,5,1,0,6,4,-7,8⟩,15461385037900953887985817468783541482264337619185982065600),(⟨-21,13,-17,30,-21,-4,2,-10,13,6,23,-16,9⟩,14489748628317893623507470817156164058529877796911913369000),(⟨-2,-2,1,-3,-2,-2,12,7,-2,30,-11,-17,-9⟩,1968149645892601596155862097230815555013191924765455363600),(⟨-19,2,0,22,-19,4,-21,29,2,9,30,4,1⟩,6085417945181328674854963834267604489220295669724332354400),(⟨-15,20,-26,27,-15,8,15,-18,20,-6,-10,-30,-2⟩,6402858369429632002354957276951651438820863055112816119000),(⟨-10,-11,7,10,-10,2,-16,30,-3,15,11,3,2⟩,28810527887101559649325755462949806099160562834739747438200),(⟨-1,-4,0,2,-1,-15,1,-4,-4,30,-3,-9,-3⟩,15782665406796285975603316817132082220144198390227743152400),(⟨17,-22,26,-30,17,-6,4,5,-7,13,-8,8,-6⟩,2477211014511980465025635050568090155678100655826937965200)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_88 : checkLeaf (((extra_c7 ++ [⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩]) ++ [⟨1,-1,1,-1,1,-1,1,1,-1,1,1,1,-1⟩]) ++ [⟨-1,1,-1,1,-1,1,-1,-1,1,1,-1,-1,1⟩]) cert_88 = true := by decide +kernel
private def cert_89 : LeafCert := ⟨[⟨4386,4,169928098603670859378344,1,[(81,1)],1,[(82,2),(91,1)]⟩,⟨6186,8,36635335031839584895884,20,[(32,6),(40,18),(78,20),(79,10),(80,5),(81,5),(82,20),(83,10),(86,1),(91,30)],1,[(91,1)]⟩,⟨1737,4,1679682255438990961728,10,[(67,10),(17,2),(91,5),(86,1)],1,[(81,1)]⟩,⟨2354,12,51845013064435856570898,1,[(80,1)],1,[(91,1),(82,2)]⟩,⟨4202,8,254480769810590489506548,5,[(40,2),(86,1),(68,10),(83,10)],1,[(91,1)]⟩,⟨2346,12,23104068717686819485776,1,[(83,2),(82,2),(80,1)],1,[(91,1)]⟩,⟨5162,8,101857119687051511025626,10,[(26,3),(40,10),(67,5),(78,15),(81,2),(83,5),(86,1),(91,15)],1,[(91,1)]⟩,⟨4266,0,68641116159569967965832,5,[(86,1),(68,10),(40,2)],5,[(26,1),(67,5),(78,5),(81,2),(83,5),(91,5)]⟩,⟨4390,4,1119788170292660641152,1,[(81,1)],1,[(91,1),(82,2)]⟩,⟨4266,8,49160946288136933475902,5,[(86,1),(68,10),(40,2)],1,[(91,1)]⟩,⟨2645,8,27608774860015070494064,1,[(90,1)],5,[(40,2),(86,1),(68,10)]⟩],[(0,[(81,64824945253022318734420)]),(8,[(91,2006215743063559113358110)]),(13,[(86,22472574357375683321704),(91,2799470425731651602880),(85,65932392029010916043390),(78,571583226737268967801600),(90,94992723993929478988690),(87,3774273069338366343778),(79,152988942877463780613300)]),(14,[(79,228828280832006485235660)]),(16,[(82,525739211800988202366860)]),(17,[(84,456236591109797915057560),(78,367387792443481959716160),(79,119395297768683961378740),(90,241435009571199786267650)]),(18,[(80,269739564161341743508290),(83,755694868245113132549680),(81,12869813495359623265120),(85,89763226546417205536760),(87,10945548674793084599088)]),(19,[(78,162240875867913935238120)]),(20,[(82,1465037866650750457116120)]),(24,[(81,293225658349082583478120)]),(26,[(88,23955735618272233551716),(87,3751534200417811018986),(79,315842954062757312777220),(80,77466098117755828325080),(83,488614654147867186152680),(78,7162151944381536207220)]),(28,[(80,286536386715731653125570),(83,475976630028616251878920),(88,13295682682714908793768),(85,81259130620853095276270),(87,200772801115122621394)]),(29,[(86,42347841985819205423442)]),(32,[(81,1298669340807666638720),(87,8069139372085807375966),(83,891584563787194151167500),(80,82951286530941077388650)]),(34,[(91,33764485707907970808300)]),(37,[(81,1297650785632840941420)]),(38,[(82,173251678622499596668460)]),(39,[(82,30296370886051739748620)]),(40,[(79,446211868332308164991820),(84,11283223161804024538980)]),(41,[(78,1942452358968133905819160),(86,6329777857366422812178)]),(43,[(83,222397254986848476160840),(82,299567367642054571413000)]),(47,[(78,53152440128799679258840)]),(48,[(80,93430710877659246346490),(83,655287822269643452504680)]),(49,[(78,522775752681805213670440)]),(50,[(91,571613571101634329124320)]),(51,[(78,680725655380007164942900)]),(67,[(80,1451932089438644214868000),(82,1915720215728233051456300)]),(68,[(79,191241897104872292701200),(90,991919296325269563930100),(85,3337979283953316516128850),(82,9251030839935746322207200)]),(70,[(91,840110272759886269120950)]),(77,[(90,1562730436221175009827550),(86,137291626076661496098010)]),(78,[(81,1377129546363653776097950),(80,1839773670505492003122450),(91,2024656601765276826264300)]),(79,[(83,3503627208699121446603700)]),(80,[(80,318656840560125080227900),(84,26228989119455264501700),(81,339167257922719659458125)]),(81,[(81,690780442163865383703125)]),(86,[(86,17736688161441353184095)]),(90,[(91,1502474712037896094235575)]),(91,[(91,2276669229196004376403750)])],[]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_89 : checkLeaf ((extra_c7 ++ [⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩]) ++ [⟨-1,1,-1,1,-1,1,-1,-1,1,-1,-1,-1,1⟩]) cert_89 = true := by decide +kernel
private def cert_90 : LeafCert := ⟨[⟨2197,9,13095767522512920473059164378,5,[(28,2),(86,1),(68,10)],1,[(83,2),(90,1)]⟩,⟨2133,9,11559968935737724323048141006,40,[(82,10),(29,12),(86,1),(66,30),(28,4),(81,5),(83,60),(13,6)],1,[(90,1)]⟩,⟨1737,4,21036488992161529594841255232,5,[(68,10),(17,2),(86,1)],1,[(81,1)]⟩,⟨1233,3,3619247466089115201266050152,1,[(85,1)],1,[(81,1)]⟩],[(13,[(28,3494008337520904860346520760),(13,2947748565660907953775738872),(29,4008946375620454390201278312),(79,731235863828127529161028560),(77,2648665470113149627502958480),(68,7948054240095408642291968040),(88,11235481094218746957947280660),(90,36083712151958140805740176480),(81,14864335034641404547387310430),(40,2384923711746000970693939632)]),(15,[(83,38537815521638936663027804540)]),(16,[(83,62163911978809166639346461660)]),(17,[(81,9665638806658257666491138070)]),(18,[(18,3969284418845478656458801320),(86,4599439489063632259221116484),(79,6779404707409399209306219360),(71,885635181750721876598082480),(73,24619284067644537679913673240)]),(21,[(90,92619211829448967640775728040)]),(26,[(80,1839991558184628556049132520),(79,511517065095128020909474800),(83,28550719121904345591070970110),(84,105182444960807647974206276160)]),(28,[(68,113534007310599603066165424440),(88,14501039006678312959065283056),(83,23070853982079364581710668170),(90,982345889720174542888733520),(79,1012013004607378559716465440)]),(29,[(89,11220312487477045531835099004)]),(30,[(83,11558616172010093605980044500),(90,28068903144112818729943035480),(81,31597442897248984626633776340)]),(31,[(81,5296154205534941774723212560)]),(32,[(40,264874618139358160869038448),(89,367349210447937459714619728),(77,4595910744004241161235429760)]),(34,[(83,34257501426629027974427491230)]),(37,[(68,491495983708474535437122120)]),(40,[(78,23081378525025821765540467440),(90,3629469722228755769027927880),(80,614746916907537093649322640)]),(41,[(83,9435649341433137953972797910)]),(43,[(81,8307883131106028664542513070),(68,36672381783664925199114427440)]),(44,[(83,67238191666392010317426695780)]),(45,[(65,39850721436676741087751753040),(84,69575144236833134563878576660),(82,12246094062458006101193314260),(86,1911778594881427963171033170)]),(48,[(83,23061533196110343581362520440)]),(50,[(83,17173693366794080374880525990),(68,13236549432808217732851480920)]),(55,[(68,175971799282044496547027738400)]),(66,[(83,74747080115969815165017227450),(90,115329158052746270849887492800)]),(68,[(85,311992036407561960382419699900),(90,133274739257190926770227225000),(80,106951111163939263213393157400)]),(70,[(81,146463361420382818084114362450)]),(77,[(79,75783585445243240561848049200)]),(78,[(89,4498570271359792392246043440),(79,25920969522728846600386158000)]),(79,[(81,173326838606572059813235483350),(80,3174499920774608098468482000),(90,113530254270291254801668404600)]),(80,[(89,218446094547578905955713800),(81,91555496672354340372618493050),(90,53732991910593520865200457400)]),(81,[(89,38081424301510953495295788690),(90,233738983540902404335257336675),(86,11992028741507373624027902550),(81,140103194758408905912532081275)]),(83,[(85,122379491687694907445233940700)]),(86,[(90,33587176628243736458484372540)]),(90,[(90,38028214108207361531258020500)])],[(⟨-8,-3,-20,8,-8,15,9,9,-25,30,-23,-16,7⟩,73103704540714279154068800),(⟨-8,-20,-5,20,-8,3,-2,-2,10,30,20,12,-11⟩,16643203928777554733738400),(⟨7,1,11,-6,7,15,-6,-6,1,-30,8,15,-9⟩,95788357473617541141051600),(⟨-8,-8,-6,10,-8,1,7,7,7,30,-8,-15,-8⟩,234787485448674548986002000)]⟩
set_option maxHeartbeats 2000000 in
private theorem check_leaf_90 : checkLeaf (extra_c7 ++ [⟨1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1⟩]) cert_90 = true := by decide +kernel
theorem solve_c7 (w : Fin 13 → ℝ) (hnn : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hbase : ∀ i < 82, 0 ≤ evalV (baseVec i) w)
    (hctx : ∀ v ∈ caseForms 4 3 7 6, 0 ≤ evalV v w) : Sol w := by
  rw [← extra_c7_eq] at hctx
  refine split_lin_pos _ ⟨-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1⟩ ⟨1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
  ·
    refine split_lin_pos _ ⟨1,-1,1,-1,1,-1,1,1,-1,1,1,1,-1⟩ ⟨-1,1,-1,1,-1,1,-1,-1,1,-1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
    ·
      refine split_lin_pos _ ⟨1,-1,1,-1,1,-1,1,1,-1,-1,1,1,-1⟩ ⟨-1,1,-1,1,-1,1,-1,-1,1,1,-1,-1,1⟩ rfl w hctx (fun hctx => ?_) (fun hctx => ?_)
      ·
        exact leaf_sound _ cert_87 w hnn hsum hbase hctx check_leaf_87
      ·
        exact leaf_sound _ cert_88 w hnn hsum hbase hctx check_leaf_88
    ·
      exact leaf_sound _ cert_89 w hnn hsum hbase hctx check_leaf_89
  ·
    exact leaf_sound _ cert_90 w hnn hsum hbase hctx check_leaf_90

end W60H2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2
  dsimp only
  intro w hnn hsum hatom hind hhall hsym0 hsym1 hmask
  have hind' : ∀ I : Finset (Fin 13), (∀ i ∈ I, ∀ j ∈ I, W60H2.adj i j = false) → 5 * (∑ i ∈ I, w i) ≤ 2 := by
    intro I hI; apply hind I; intro i hi j hj; rw [W60H2.adj_eq_orig]; exact hI i hi j hj
  have hhall' : ∀ i : Fin 13, w i ≤ ∑ j ∈ Finset.univ.filter (fun j => W60H2.adj i j = true), w j := by
    intro i
    have hEq : Finset.univ.filter (fun j => W60H2.adj i j = true) =
        Finset.univ.filter (fun j => ((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193] : Array ℕ)[i.val]?.getD 0).testBit j.val = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, W60H2.adj_eq_orig]
    rw [hEq]; exact hhall i
  have hsol : W60H2.Sol w → ∃ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ (∑ i, x i) = 1 / 2 ∧
      25 * (∑ i : Fin 13, ∑ j : Fin 13, if ((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193] : Array ℕ)[i.val]?.getD 0).testBit j.val then x i * x j else 0) ≤ 1 := by
    rintro ⟨x, h1, h2, h3⟩
    refine ⟨x, h1, h2, ?_⟩
    unfold W60H2.energy at h3
    simpa only [W60H2.adj_eq_orig] using h3
  apply hsol
  by_contra hbad
  have hbase : ∀ i < 82, 0 ≤ W60H2.evalV (W60H2.baseVec i) w :=
    W60H2.baseVec_nonneg w hsum hatom hind' hhall' hsym0 hsym1 hmask
  have h6950 : 2 * W60H2.mass 6950 w ≤ 1 := hmask 6950 (by simp)
  have run_case : ∀ (ch cl ah al : Fin 13), W60H2.ValidOrder1241 ch cl ah al →
      w cl ≤ w ch → w al ≤ w ah → w ah ≤ w ch →
      ((∀ v ∈ W60H2.caseForms ch cl ah al, 0 ≤ W60H2.evalV v w) → W60H2.Sol w) → False := by
    intro ch cl ah al hval hcl hal hah hsolve
    exact hbad (hsolve (W60H2.cut_1241_case ch cl ah al hval w hnn hsum hatom hind' hsym0 h6950 hcl hal hah hbad))
  rcases le_total (w 7) (w 6) with h76 | h67
  · rcases le_total (w 4) (w 3) with h43 | h34
    · rcases le_total (w 3) (w 6) with h36 | h63
      · exact run_case 6 7 3 4 W60H2.valid_c0 h76 h43 h36 (W60H2.solve_c0 w hnn hsum hbase)
      · exact run_case 3 4 6 7 W60H2.valid_c4 h43 h76 h63 (W60H2.solve_c4 w hnn hsum hbase)
    · rcases le_total (w 4) (w 6) with h46 | h64
      · exact run_case 6 7 4 3 W60H2.valid_c1 h76 h34 h46 (W60H2.solve_c1 w hnn hsum hbase)
      · exact run_case 4 3 6 7 W60H2.valid_c6 h34 h76 h64 (W60H2.solve_c6 w hnn hsum hbase)
  · rcases le_total (w 4) (w 3) with h43 | h34
    · rcases le_total (w 3) (w 7) with h37 | h73
      · exact run_case 7 6 3 4 W60H2.valid_c2 h67 h43 h37 (W60H2.solve_c2 w hnn hsum hbase)
      · exact run_case 3 4 7 6 W60H2.valid_c5 h43 h67 h73 (W60H2.solve_c5 w hnn hsum hbase)
    · rcases le_total (w 4) (w 7) with h47 | h74
      · exact run_case 7 6 4 3 W60H2.valid_c3 h67 h34 h47 (W60H2.solve_c3 w hnn hsum hbase)
      · exact run_case 4 3 7 6 W60H2.valid_c7 h34 h67 h74 (W60H2.solve_c7 w hnn hsum hbase)
