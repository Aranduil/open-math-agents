import OMAReductions.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H2_R1
import Mathlib
/- 所用外代数与 Pauli 框架改编自 Heming Xiao 的 rank-seven-stabilizer-entropy v5 。 -/

section
namespace RankSeven
open Lean.Grind
namespace Pauli
inductive Axis where
  | identity | x | y | z
  deriving DecidableEq
def Basis : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Basis n
inductive Word : Nat → Type where
  | empty : Word 0
  | cons : Axis → Word n → Word (n + 1)
variable {C : Type} [Lean.Grind.CommRing C]
def entry (i : C) : Axis → Bool → Bool → C
  | .identity, false, false | .identity, true, true => 1
  | .x, false, true | .x, true, false => 1
  | .y, false, true => -i
  | .y, true, false => i
  | .z, false, false => 1
  | .z, true, true => -1
  | _, _, _ => 0
def axisSign : Axis → C
  | .y => -1
  | _ => 1
theorem entryTranspose (i : C) (axis : Axis) (u v : Bool) :
    entry i axis v u = axisSign axis * entry i axis u v := by
  cases axis <;> cases u <;> cases v <;> simp [entry, axisSign] <;> grind
def wordEntry (i : C) : {n : Nat} → Word n → Basis n → Basis n → C
  | _, .empty, _, _ => 1
  | _, .cons axis rest, (u, us), (v, vs) =>
    entry i axis u v * wordEntry i rest us vs
def wordSign : {n : Nat} → Word n → C
  | _, .empty => 1
  | _, .cons axis rest => axisSign axis * wordSign rest
theorem wordSignSquare {n : Nat} (w : Word n) : (wordSign w : C) ^ 2 = 1 := by
  induction w with
  | empty => simp [wordSign] <;> grind
  | cons axis rest ih =>
    have signSquare : (axisSign axis : C) ^ 2 = 1 := by
      cases axis <;> simp [axisSign] <;> grind
    simp only [wordSign]
    grind
theorem wordEntryTranspose {n : Nat} (i : C) (w : Word n) (u v : Basis n) :
    wordEntry i w v u = wordSign w * wordEntry i w u v := by
  induction w with
  | empty => simp [wordEntry, wordSign] <;> grind
  | cons axis rest ih =>
    rcases u with ⟨u, us⟩
    rcases v with ⟨v, vs⟩
    simp only [wordEntry, wordSign, entryTranspose i axis u v, ih us vs]
    grind
def words : (n : Nat) → List (Word n)
  | 0 => [.empty]
  | n + 1 => (words n).flatMap fun rest =>
    [.cons .identity rest, .cons .x rest, .cons .y rest, .cons .z rest]
section CoefficientMatrix
variable {α β : Type}
def sumOver {ι : Type} (indices : List ι) (term : ι → C) : C :=
  (indices.map term).sum
theorem sumOverCongr {ι : Type} (indices : List ι) {f g : ι → C}
    (h : ∀ a, f a = g a) : sumOver indices f = sumOver indices g := by
  unfold sumOver
  rw [List.map_congr_left (fun a _ => h a)]
theorem sumOverAdd {ι : Type} (indices : List ι) (f g : ι → C) :
    sumOver indices (fun a => f a + g a) = sumOver indices f + sumOver indices g := by
  induction indices with
  | nil => simp [sumOver] <;> grind
  | cons a rest ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at *
    grind
theorem sumOverMulRight {ι : Type} (indices : List ι) (f : ι → C) (z : C) :
    sumOver indices f * z = sumOver indices (fun a => f a * z) := by
  induction indices with
  | nil => simp [sumOver] <;> grind
  | cons a rest ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at *
    grind
theorem sumOverSwap (left : List α) (right : List β) (f : α → β → C) :
    sumOver left (fun a => sumOver right (f a)) =
      sumOver right (fun b => sumOver left (fun a => f a b)) := by
  induction left with
  | nil =>
    have zeros (indices : List β) : sumOver indices (fun _ => (0 : C)) = 0 := by
      induction indices with
      | nil => rfl
      | cons b rest ih =>
        simp only [sumOver, List.map_cons, List.sum_cons] at *
        grind
    exact (zeros right).symm
  | cons a rest ih =>
    change sumOver right (f a) + sumOver rest (fun a => sumOver right (f a)) =
      sumOver right (fun b => f a b + sumOver rest (fun a => f a b))
    rw [sumOverAdd, ih]
end CoefficientMatrix
end Pauli
section PairedComparison
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem squareNonnegative (a : R) : 0 ≤ a ^ 2 := by
  by_cases sign : 0 ≤ a
  · have h := Lean.Grind.OrderedRing.mul_nonneg sign sign
    grind
  · have opposite : 0 ≤ -a := by grind
    have h := Lean.Grind.OrderedRing.mul_nonneg opposite opposite
    grind
end PairedComparison
end RankSeven
end
section
namespace RankSeven.Pauli
open Lean.Grind
variable {C α β γ δ : Type} [Lean.Grind.CommRing C]
def productIndices (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)
def tensor (A : α → β → C) (B : γ → δ → C) (i : α × γ) (j : β × δ) : C :=
  A i.1 j.1 * B i.2 j.2
private theorem sumOverAppend (xs ys : List α) (f : α → C) :
    sumOver (xs ++ ys) f = sumOver xs f + sumOver ys f := by
  induction xs with
  | nil => simp [sumOver] <;> grind
  | cons x rest ih =>
    simp only [sumOver, List.cons_append, List.map_cons, List.sum_cons] at *
    grind
private theorem sumOverProductIndices (xs : List α) (ys : List β) (f : α × β → C) :
    sumOver (productIndices xs ys) f = sumOver xs (fun x => sumOver ys (fun y => f (x, y))) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    unfold productIndices
    rw [List.flatMap_cons, sumOverAppend]
    change sumOver (ys.map (fun y => (x, y))) f + sumOver (productIndices rest ys) f =
      sumOver ys (fun y => f (x, y)) + sumOver rest (fun x => sumOver ys (fun y => f (x, y)))
    rw [ih]
    simp [sumOver, List.map_map, Function.comp_def]
theorem sumOverMulLeft (xs : List α) (f : α → C) (z : C) :
    z * sumOver xs f = sumOver xs (fun a => z * f a) := by
  rw [Lean.Grind.CommSemiring.mul_comm z, sumOverMulRight]
  apply sumOverCongr
  intro a
  exact Lean.Grind.CommSemiring.mul_comm _ _
theorem factorProductSum (xs : List α) (ys : List β) (f : α → C) (g : β → C) :
    sumOver (productIndices xs ys) (fun p => f p.1 * g p.2) =
      sumOver xs f * sumOver ys g := by
  rw [sumOverProductIndices, sumOverMulRight]
  apply sumOverCongr
  intro x
  exact (sumOverMulLeft ys g (f x)).symm
abbrev Four (α : Type) := (α × α) × (α × α)
def fourIndices (xs : List α) : List (Four α) :=
  productIndices (productIndices xs xs) (productIndices xs xs)
def tensorFour (A : α → β → C) : Four α → Four β → C :=
  tensor (tensor A A) (tensor A A)
section OperatorSum
variable {ι κ : Type}
end OperatorSum
def qubitIndices : (n : Nat) → List (Basis n)
  | 0 => [()]
  | n + 1 => productIndices [false, true] (qubitIndices n)
theorem qubitIndicesComplete {n : Nat} (a : Basis n) : a ∈ qubitIndices n := by
  induction n with
  | zero => cases a; exact List.mem_cons_self
  | succ n ih =>
    rcases a with ⟨bit, rest⟩
    apply List.mem_flatMap.mpr
    refine ⟨bit, ?_, List.mem_map.mpr ⟨rest, ih rest, rfl⟩⟩
    cases bit <;> simp
def unnormalizedTwirl {n : Nat} (i : C) (u v : Four (Basis n)) : C :=
  sumOver (words n) (fun word => tensorFour (wordEntry i word) u v)
theorem sumOverFlatMap {ι κ : Type} (keys : List ι) (parts : ι → List κ) (f : κ → C) :
    sumOver (keys.flatMap parts) f = sumOver keys (fun key => sumOver (parts key) f) := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    rw [List.flatMap_cons, sumOverAppend, ih]
    rfl
end RankSeven.Pauli
end
section
namespace RankSeven.ExteriorOccupation
abbrev Point := Fin 8
def points : List Point := List.finRange 8
def active (m : Nat) : List Point := points.filter (fun x => m.testBit x.val)
open Lean.Grind
open RankSeven.Pauli
end RankSeven.ExteriorOccupation
end
section
namespace RankSeven.ExteriorOperators
open RankSeven.Pauli RankSeven.ExteriorOccupation Lean.Grind
local instance {C : Type} [Lean.Grind.CommRing C] : IntCast C := Lean.Grind.Ring.intCast
structure ScalarConjugation (C : Type) [Lean.Grind.CommRing C] where
  star : C → C
  involutive : ∀ t, star (star t) = t
  fixesInteger : ∀ (n : Int), star (Int.cast n) = Int.cast n
  mapAdd : ∀ a b, star (a+b) = star a + star b
  mapMul : ∀ a b, star (a*b) = star a * star b
end RankSeven.ExteriorOperators
end

section
namespace RankSeven
open Lean.Grind
structure ComplexScalar (R : Type) where
  re : R
  im : R
namespace ComplexScalar
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
omit [Lean.Grind.CommRing R] in
theorem ext {z w : ComplexScalar R} (real : z.re = w.re) (imag : z.im = w.im) : z = w := by
  cases z
  cases w
  congr
def ofReal (a : R) : ComplexScalar R := ⟨a, 0⟩
private def add (z w : ComplexScalar R) : ComplexScalar R :=
  ⟨z.re + w.re, z.im + w.im⟩
private def neg (z : ComplexScalar R) : ComplexScalar R := ⟨-z.re, -z.im⟩
private def sub (z w : ComplexScalar R) : ComplexScalar R :=
  ⟨z.re - w.re, z.im - w.im⟩
private def mul (z w : ComplexScalar R) : ComplexScalar R :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
private def power (z : ComplexScalar R) : Nat → ComplexScalar R
  | 0 => ofReal 1
  | n + 1 => mul (power z n) z
instance : Lean.Grind.CommRing (ComplexScalar R) where
  add := add
  mul := mul
  neg := neg
  sub := sub
  natCast := ⟨fun n => ofReal (Nat.cast n)⟩
  ofNat n := ⟨ofReal (OfNat.ofNat n)⟩
  intCast := ⟨fun n => ofReal (Int.cast n)⟩
  nsmul := ⟨fun n z => mul (ofReal (Nat.cast n)) z⟩
  zsmul := ⟨fun n z => mul (ofReal (Int.cast n)) z⟩
  npow := ⟨power⟩
  add_zero z := by
    change add z (ofReal 0) = z
    apply ext <;> simp only [add, ofReal] <;> grind
  add_comm z w := by
    change add z w = add w z
    apply ext <;> simp only [add] <;> grind
  add_assoc z w u := by
    change add (add z w) u = add z (add w u)
    apply ext <;> simp only [add] <;> grind
  mul_comm z w := by
    change mul z w = mul w z
    apply ext <;> simp only [mul] <;> grind
  mul_assoc z w u := by
    change mul (mul z w) u = mul z (mul w u)
    apply ext <;> simp only [mul] <;> grind
  mul_one z := by
    change mul z (ofReal 1) = z
    apply ext <;> simp only [mul, ofReal] <;> grind
  one_mul z := by
    change mul (ofReal 1) z = z
    apply ext <;> simp only [mul, ofReal] <;> grind
  left_distrib z w u := by
    change mul z (add w u) = add (mul z w) (mul z u)
    apply ext <;> simp only [mul, add] <;> grind
  right_distrib z w u := by
    change mul (add z w) u = add (mul z u) (mul w u)
    apply ext <;> simp only [mul, add] <;> grind
  zero_mul z := by
    change mul (ofReal 0) z = ofReal 0
    apply ext <;> simp only [mul, ofReal] <;> grind
  mul_zero z := by
    change mul z (ofReal 0) = ofReal 0
    apply ext <;> simp only [mul, ofReal] <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply ext
    · exact Lean.Grind.Semiring.ofNat_succ n
    · change (0 : R) = 0 + 0
      grind
  ofNat_eq_natCast n := by
    apply ext
    · exact Lean.Grind.Semiring.ofNat_eq_natCast n
    · rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel z := by
    change add (neg z) z = ofReal 0
    apply ext <;> simp only [add, neg, ofReal] <;> grind
  sub_eq_add_neg z w := by
    change sub z w = add z (neg w)
    apply ext <;> simp only [sub, add, neg] <;> grind
  neg_zsmul i z := by
    change mul (ofReal (Int.cast (-i))) z = neg (mul (ofReal (Int.cast i)) z)
    rw [Lean.Grind.Ring.intCast_neg]
    apply ext <;> simp only [mul, neg, ofReal] <;> grind
  zsmul_natCast_eq_nsmul n z := by
    change mul (ofReal (Int.cast (Int.ofNat n))) z = mul (ofReal (Nat.cast n)) z
    have castEq : (Int.cast (Int.ofNat n) : R) = (Nat.cast n : R) :=
      (Lean.Grind.Ring.intCast_ofNat n).trans (Lean.Grind.Semiring.ofNat_eq_natCast n)
    rw [castEq]
  intCast_ofNat n := by
    apply ext
    · exact Lean.Grind.Ring.intCast_ofNat n
    · rfl
  intCast_neg i := by
    apply ext
    · exact Lean.Grind.Ring.intCast_neg i
    · change (0 : R) = -0
      grind
@[simp] theorem re_zero : (0 : ComplexScalar R).re = 0 := rfl
@[simp] theorem im_zero : (0 : ComplexScalar R).im = 0 := rfl
@[simp] theorem re_one : (1 : ComplexScalar R).re = 1 := rfl
@[simp] theorem im_one : (1 : ComplexScalar R).im = 0 := rfl
@[simp] theorem re_ofReal (a : R) : (ofReal a).re = a := rfl
@[simp] theorem im_ofReal (a : R) : (ofReal a).im = 0 := rfl
@[simp] theorem re_add (z w : ComplexScalar R) : (z + w).re = z.re + w.re := rfl
@[simp] theorem im_add (z w : ComplexScalar R) : (z + w).im = z.im + w.im := rfl
@[simp] theorem re_neg (z : ComplexScalar R) : (-z).re = -z.re := rfl
@[simp] theorem im_neg (z : ComplexScalar R) : (-z).im = -z.im := rfl
@[simp] theorem re_sub (z w : ComplexScalar R) : (z - w).re = z.re - w.re := rfl
@[simp] theorem im_sub (z w : ComplexScalar R) : (z - w).im = z.im - w.im := rfl
@[simp] theorem re_mul (z w : ComplexScalar R) :
    (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem im_mul (z w : ComplexScalar R) :
    (z * w).im = z.re * w.im + z.im * w.re := rfl
def star (z : ComplexScalar R) : ComplexScalar R := ⟨z.re, -z.im⟩
@[simp] theorem re_star (z : ComplexScalar R) : (star z).re = z.re := rfl
@[simp] theorem im_star (z : ComplexScalar R) : (star z).im = -z.im := rfl
@[simp] theorem star_star (z : ComplexScalar R) : star (star z) = z := by
  apply ext <;> simp <;> grind
@[simp] theorem star_add (z w : ComplexScalar R) : star (z + w) = star z + star w := by
  apply ext <;> simp <;> grind
@[simp] theorem star_mul (z w : ComplexScalar R) : star (z * w) = star z * star w := by
  apply ext <;> simp <;> grind
@[simp] theorem star_ofReal (a : R) : star (ofReal a) = ofReal a := by
  apply ext <;> simp <;> grind
def scalarConjugation : ExteriorOperators.ScalarConjugation (ComplexScalar R) where
  star := star
  involutive := star_star
  fixesInteger i := star_ofReal (Int.cast i)
  mapAdd := star_add
  mapMul := star_mul
def imaginaryUnit : ComplexScalar R := ⟨0, 1⟩
@[simp] theorem re_imaginaryUnit : (imaginaryUnit (R := R)).re = 0 := rfl
@[simp] theorem im_imaginaryUnit : (imaginaryUnit (R := R)).im = 1 := rfl
theorem imaginaryUnit_sq : (imaginaryUnit (R := R)) ^ 2 = -1 := by
  rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_mul]
  apply ext <;> simp <;> grind
theorem imaginaryUnit_fourth : (imaginaryUnit (R := R)) ^ 4 = 1 := by
  have square := imaginaryUnit_sq (R := R)
  grind
def normSq (z : ComplexScalar R) : R := z.re ^ 2 + z.im ^ 2
@[simp] theorem normSq_zero : normSq (0 : ComplexScalar R) = 0 := by
  unfold normSq
  simp only [re_zero, im_zero]
  grind
theorem normSq_ofReal (a : R) : normSq (ofReal a) = a ^ 2 := by
  unfold normSq
  simp only [re_ofReal, im_ofReal]
  grind
theorem normSq_star (z : ComplexScalar R) : normSq (star z) = normSq z := by
  unfold normSq
  simp only [re_star, im_star]
  grind
theorem normSq_mul (z w : ComplexScalar R) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq
  simp only [re_mul, im_mul]
  grind
theorem star_mul_self (z : ComplexScalar R) : star z * z = ofReal (normSq z) := by
  apply ext <;> simp [normSq] <;> grind
@[simp] theorem re_star_mul_self (z : ComplexScalar R) :
    (star z * z).re = normSq z := by
  rw [star_mul_self, re_ofReal]
@[simp] theorem im_star_mul_self (z : ComplexScalar R) :
    (star z * z).im = 0 := by
  rw [star_mul_self, im_ofReal]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem squarePosOfNeZero (a : R) (nonzero : a ≠ 0) : 0 < a ^ 2 := by
  by_cases positive : 0 < a
  · have product := Lean.Grind.OrderedRing.mul_pos positive positive
    grind
  · have opposite : 0 < -a := by grind
    have product := Lean.Grind.OrderedRing.mul_pos opposite opposite
    grind
theorem normSq_nonnegative (z : ComplexScalar R) : 0 ≤ normSq z := by
  unfold normSq
  have realNonnegative := squareNonnegative z.re
  have imagNonnegative := squareNonnegative z.im
  grind
theorem normSq_positive (z : ComplexScalar R) (nonzero : z ≠ 0) : 0 < normSq z := by
  unfold normSq
  by_cases realZero : z.re = 0
  · have imagNonzero : z.im ≠ 0 := by
      intro imagZero
      exact nonzero (ext (realZero.trans re_zero.symm) (imagZero.trans im_zero.symm))
    have imagPositive := squarePosOfNeZero z.im imagNonzero
    have := squareNonnegative z.re
    grind
  · have realPositive := squarePosOfNeZero z.re realZero
    have imagNonnegative := squareNonnegative z.im
    grind
theorem normSq_eq_zero_iff (z : ComplexScalar R) : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro value
    by_cases zero : z = 0
    · exact zero
    · have positive := normSq_positive z zero
      grind
  · intro zero
    rw [zero, normSq_zero]
theorem mul_ne_zero (z w : ComplexScalar R) (nonzeroZ : z ≠ 0) (nonzeroW : w ≠ 0) :
    z * w ≠ 0 := by
  intro zero
  have realPositive := Lean.Grind.OrderedRing.mul_pos (normSq_positive z nonzeroZ) (normSq_positive w nonzeroW)
  have value := normSq_mul z w
  rw [zero, normSq_zero] at value
  grind
end ComplexScalar
end RankSeven
end
section
namespace RankSeven.Pauli
open Lean.Grind
variable {C : Type} [Lean.Grind.CommRing C]
def firstBits {n : Nat} (u : Four (Basis (n+1))) : Four Bool :=
  ((u.1.1.1, u.1.2.1), (u.2.1.1, u.2.2.1))
def remainingBits {n : Nat} (u : Four (Basis (n+1))) : Four (Basis n) :=
  ((u.1.1.2, u.1.2.2), (u.2.1.2, u.2.2.2))
def allowedBit (u v : Four Bool) : Bool :=
  let flip := Bool.xor u.1.1 v.1.1
  (flip == Bool.xor u.1.2 v.1.2) && (flip == Bool.xor u.2.1 v.2.1) &&
    (flip == Bool.xor u.2.2 v.2.2) &&
    !(Bool.xor (Bool.xor u.1.1 u.1.2) (Bool.xor u.2.1 u.2.2))
def allowedTwirlEntry : (n : Nat) → Four (Basis n) → Four (Basis n) → Bool
  | 0, _, _ => true
  | n+1, u, v => allowedBit (firstBits u) (firstBits v) &&
      allowedTwirlEntry n (remainingBits u) (remainingBits v)
set_option maxHeartbeats 1600000 in
theorem sumSingleQubitAxes (i : C) (unitFourth : i ^ 4 = 1) (u v : Four Bool) :
    tensorFour (entry i .identity) u v + tensorFour (entry i .x) u v +
      tensorFour (entry i .y) u v + tensorFour (entry i .z) u v =
      if allowedBit u v then 2 else 0 := by
  rcases u with ⟨⟨u₀, u₁⟩, ⟨u₂, u₃⟩⟩
  rcases v with ⟨⟨v₀, v₁⟩, ⟨v₂, v₃⟩⟩
  cases u₀ <;> cases u₁ <;> cases u₂ <;> cases u₃ <;>
    cases v₀ <;> cases v₁ <;> cases v₂ <;> cases v₃ <;>
    simp [allowedBit, tensorFour, tensor, entry] <;> grind
private theorem fourWordCons {n : Nat} (i : C) (a : Axis) (w : Word n)
    (u v : Four (Basis (n+1))) :
    tensorFour (wordEntry i (.cons a w)) u v =
      tensorFour (entry i a) (firstBits u) (firstBits v) *
        tensorFour (wordEntry i w) (remainingBits u) (remainingBits v) := by
  simp only [tensorFour, tensor, firstBits, remainingBits]
  change
    ((entry i a u.1.1.1 v.1.1.1 * wordEntry i w u.1.1.2 v.1.1.2) *
      (entry i a u.1.2.1 v.1.2.1 * wordEntry i w u.1.2.2 v.1.2.2)) *
    ((entry i a u.2.1.1 v.2.1.1 * wordEntry i w u.2.1.2 v.2.1.2) *
      (entry i a u.2.2.1 v.2.2.1 * wordEntry i w u.2.2.2 v.2.2.2)) = _
  grind
private theorem twirlEntryStep {n : Nat} (i : C) (unitFourth : i ^ 4 = 1)
    (u v : Four (Basis (n+1))) :
    unnormalizedTwirl i u v =
      (if allowedBit (firstBits u) (firstBits v) then 2 else 0) *
        unnormalizedTwirl i (remainingBits u) (remainingBits v) := by
  unfold unnormalizedTwirl
  rw [words, sumOverFlatMap, sumOverMulLeft]
  apply sumOverCongr
  intro w
  let axisEntry a := tensorFour (entry i a) (firstBits u) (firstBits v)
  let tail := tensorFour (wordEntry i w) (remainingBits u) (remainingBits v)
  simp only [sumOver, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fourWordCons]
  change axisEntry .identity * tail +
      (axisEntry .x * tail + (axisEntry .y * tail + (axisEntry .z * tail + 0))) =
    (if allowedBit (firstBits u) (firstBits v) then 2 else 0) * tail
  have head := sumSingleQubitAxes i unitFourth (firstBits u) (firstBits v)
  calc
    _ = (axisEntry .identity + axisEntry .x + axisEntry .y + axisEntry .z) * tail := by grind
    _ = _ := by rw [head]
theorem unnormalizedTwirlEntry {n : Nat} (i : C) (unitFourth : i ^ 4 = 1)
    (u v : Four (Basis n)) :
    unnormalizedTwirl i u v = if allowedTwirlEntry n u v then (2 : C)^n else 0 := by
  induction n with
  | zero =>
    simp [unnormalizedTwirl, words, tensorFour, tensor, wordEntry, sumOver, allowedTwirlEntry]
    grind
  | succ n ih =>
    rw [twirlEntryStep i unitFourth, ih]
    rw [allowedTwirlEntry, Lean.Grind.Semiring.pow_succ]
    cases allowedBit (firstBits u) (firstBits v) <;>
      cases allowedTwirlEntry n (remainingBits u) (remainingBits v) <;>
      simp <;> grind
theorem normalizedTwirlEntry {n : Nat} (i half : C) (unitFourth : i ^ 4 = 1)
    (unitHalf : 2*half = 1) (u v : Four (Basis n)) :
    half ^ (n+n) * unnormalizedTwirl i u v =
      if allowedTwirlEntry n u v then half ^ n else 0 := by
  have scale (k : Nat) : half ^ (k+k) * (2 : C)^k = half ^ k := by
    induction k with
    | zero => grind
    | succ k ih =>
      have exponents : k+1+(k+1) = (k+k)+1+1 := by omega
      rw [exponents, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ,
        Lean.Grind.Semiring.pow_succ (2 : C) k, Lean.Grind.Semiring.pow_succ half k]
      calc
        _ = (half^(k+k) * (2 : C)^k) * (2*half) * half := by grind
        _ = _ := by rw [ih, unitHalf]; grind
  rw [unnormalizedTwirlEntry i unitFourth]
  cases allowedTwirlEntry n u v <;> simp <;> first | exact scale n | grind
def xorBasis : (n : Nat) → Basis n → Basis n → Basis n
  | 0, _, _ => ()
  | n+1, a, b => (Bool.xor a.1 b.1, xorBasis n a.2 b.2)
def affinePlaneFrame {n : Nat} (origin a b : Basis n) : Four (Basis n) :=
  ((origin, xorBasis n origin a),
    (xorBasis n origin b, xorBasis n (xorBasis n origin a) b))
private theorem parallelBits (x y a b : Bool) :
    allowedBit ((x, Bool.xor x a), (Bool.xor x b, Bool.xor (Bool.xor x a) b))
      ((y, Bool.xor y a), (Bool.xor y b, Bool.xor (Bool.xor y a) b)) = true := by
  cases x <;> cases y <;> cases a <;> cases b <;> decide
theorem parallelPlaneAllowed {n : Nat} (x y a b : Basis n) :
    allowedTwirlEntry n (affinePlaneFrame x a b) (affinePlaneFrame y a b) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (allowedBit ((x.1, Bool.xor x.1 a.1), (Bool.xor x.1 b.1, Bool.xor (Bool.xor x.1 a.1) b.1))
      ((y.1, Bool.xor y.1 a.1), (Bool.xor y.1 b.1, Bool.xor (Bool.xor y.1 a.1) b.1)) &&
      allowedTwirlEntry n (affinePlaneFrame x.2 a.2 b.2) (affinePlaneFrame y.2 a.2 b.2)) = true
    rw [parallelBits, ih]
    rfl
end RankSeven.Pauli
end
section
namespace RankSeven.ExteriorPauliBase
open RankSeven.Pauli RankSeven.ExteriorOccupation Lean.Grind
abbrev Permutation := Four (Fin 4)
def fourMasks : List Nat :=
  (List.range 256).filter (fun m => (active m).length == 4)
def distinct (p : Permutation) : Bool :=
  p.1.1 != p.1.2 && p.1.1 != p.2.1 && p.1.1 != p.2.2 &&
    p.1.2 != p.2.1 && p.1.2 != p.2.2 && p.2.1 != p.2.2
def permutations : List Permutation := (fourIndices (List.finRange 4)).filter distinct
def oddPermutation (p : Permutation) : Bool :=
  let inversions := [(p.1.1 > p.1.2 : Bool), (p.1.1 > p.2.1 : Bool),
    (p.1.1 > p.2.2 : Bool), (p.1.2 > p.2.1 : Bool),
    (p.1.2 > p.2.2 : Bool), (p.2.1 > p.2.2 : Bool)]
  inversions.count true % 2 == 1
theorem complete_basis_counts :
    fourMasks.length = 70 ∧ fourMasks.Nodup ∧
    permutations.length = 24 ∧ permutations.Nodup := by decide +kernel
end RankSeven.ExteriorPauliBase
end
section
namespace RankSeven.ExteriorPauliBase
open RankSeven.Pauli RankSeven.ExteriorOccupation Lean.Grind
variable {C : Type} [Lean.Grind.CommRing C]
theorem sumOnIndex {α : Type} [DecidableEq α] (xs : List α) (i : α) (f : α → C)
    (distinct : xs.Nodup) (present : i ∈ xs) :
    sumOver xs (fun j => if i = j then f j else 0) = f i := by
  have zeros (ys : List α) : sumOver ys (fun _ => (0 : C)) = 0 := by
    induction ys with
    | nil => rfl
    | cons a rest ih =>
      change 0 + sumOver rest (fun _ => (0 : C)) = 0
      rw [ih]
      grind
  induction xs with
  | nil => cases present
  | cons j rest ih =>
    rcases List.nodup_cons.mp distinct with ⟨fresh, tailDistinct⟩
    by_cases eq : i = j
    · subst j
      have tail :
          sumOver rest (fun j => if i = j then f j else 0) = 0 := by
        have entry : (rest.map (fun j => if i = j then f j else 0)) = rest.map (fun _ => (0 : C)) := by
          apply List.map_congr_left
          intro j member
          have ne : ¬ i = j := fun h => fresh (h ▸ member)
          rw [if_neg ne]
        unfold sumOver
        rw [entry]
        exact zeros rest
      change (if i = i then f i else 0) + sumOver rest (fun j => if i = j then f j else 0) = f i
      rw [if_pos rfl, tail]
      grind
    · have tailPresent : i ∈ rest := by
        rcases List.mem_cons.mp present with h | restMember
        · exact False.elim (eq h)
        · exact restMember
      change (if i = j then f j else 0) + sumOver rest (fun j => if i = j then f j else 0) = f i
      rw [if_neg eq, ih tailDistinct tailPresent]
      grind
end RankSeven.ExteriorPauliBase
end

section
namespace RankSeven.Compression
open Lean.Grind
open Pauli (sumOver sumOverCongr sumOverAdd sumOverMulLeft sumOverMulRight sumOverSwap)
variable {R α : Type} [Lean.Grind.CommRing R]
theorem sumOverSub (indices : List α) (f g : α → R) :
    sumOver indices (fun i => f i - g i) = sumOver indices f - sumOver indices g := by
  induction indices with
  | nil => simp [sumOver] <;> grind
  | cons i rest ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at *
    grind
structure HermitianEntries (α R : Type) [Neg R] where
  realPart : α → α → R
  imagPart : α → α → R
  realSymmetric : ∀ i j, realPart i j = realPart j i
  imagSkew : ∀ i j, imagPart i j = -imagPart j i
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem sumOverNonnegative (indices : List α) (f : α → R)
    (nonnegative : ∀ i ∈ indices, 0 ≤ f i) : 0 ≤ sumOver indices f := by
  induction indices with
  | nil => simp [sumOver] <;> grind
  | cons i rest ih =>
    have head := nonnegative i (List.mem_cons_self)
    have tail := ih (fun j member => nonnegative j (List.mem_cons_of_mem i member))
    change 0 ≤ f i + sumOver rest f
    grind
end Order
end RankSeven.Compression
end
section
namespace RankSeven.ComplexExterior
open Lean.Grind
open Pauli (sumOver sumOverCongr)
open ExteriorOccupation (Point)
open ComplexScalar (star normSq ofReal)
variable {R : Type} [Lean.Grind.CommRing R]
theorem starSumOver {α : Type} (indices : List α) (f : α → ComplexScalar R) :
    star (sumOver indices f) = sumOver indices (fun i => star (f i)) := by
  induction indices with
  | nil =>
    change star (ofReal (0 : R)) = ofReal 0
    exact ComplexScalar.star_ofReal 0
  | cons i rest ih =>
    unfold sumOver at *
    simp only [List.map_cons, List.sum_cons, ComplexScalar.star_add, ih]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.ComplexExterior
end
section
namespace RankSeven.Pauli
open Lean.Grind
variable {C α β γ δ : Type} [Lean.Grind.CommRing C]
def matMul (middle : List β) (A : α → β → C) (B : β → γ → C) (a : α) (c : γ) : C :=
  sumOver middle fun b => A a b * B b c
def transpose (A : α → β → C) (b : β) (a : α) : C := A a b
def trace (indices : List α) (A : α → α → C) : C := sumOver indices fun a => A a a
theorem matMulAssoc (middle₁ : List β) (middle₂ : List γ)
    (A : α → β → C) (B : β → γ → C) (D : γ → δ → C) :
    matMul middle₂ (matMul middle₁ A B) D = matMul middle₁ A (matMul middle₂ B D) := by
  funext a d
  unfold matMul
  simp only [sumOverMulRight, sumOverMulLeft]
  rw [sumOverSwap middle₂ middle₁]
  apply sumOverCongr
  intro b
  apply sumOverCongr
  intro c
  grind
theorem transposeMatMul (middle : List β) (A : α → β → C) (B : β → γ → C) :
    transpose (matMul middle A B) = matMul middle (transpose B) (transpose A) := by
  funext c a
  unfold transpose matMul
  apply sumOverCongr
  intro b
  grind
theorem traceMatMulSwap (first : List α) (second : List β) (A : α → β → C) (B : β → α → C) :
    trace first (matMul second A B) = trace second (matMul first B A) := by
  unfold trace matMul
  rw [sumOverSwap first second]
  apply sumOverCongr
  intro b
  apply sumOverCongr
  intro a
  grind
theorem tensorMatMul {α' β' γ' : Type} (middle : List β) (middle' : List β')
    (A : α → β → C) (B : β → γ → C) (A' : α' → β' → C) (B' : β' → γ' → C) :
    tensor (matMul middle A B) (matMul middle' A' B') =
      matMul (productIndices middle middle') (tensor A A') (tensor B B') := by
  funext a c
  unfold tensor matMul
  rw [← factorProductSum middle middle']
  apply sumOverCongr
  intro b
  grind
theorem fourMatMul (middle : List β) (A : α → β → C) (B : β → γ → C) :
    tensorFour (matMul middle A B) =
      matMul (fourIndices middle) (tensorFour A) (tensorFour B) := by
  simp only [tensorFour, fourIndices, tensorMatMul]
theorem fourTranspose (A : α → β → C) :
    tensorFour (transpose A) = transpose (tensorFour A) := rfl
end RankSeven.Pauli
end
section
namespace RankSeven.ComplexPauliMoment
open Lean.Grind Pauli
open ComplexScalar (star ofReal imaginaryUnit normSq)
open ComplexExterior (starSumOver)
variable {R α β γ : Type} [Lean.Grind.CommRing R]
def conjugate (A : α → β → ComplexScalar R) : α → β → ComplexScalar R := fun a b => star (A a b)
theorem conjugateMatMul (indices : List β) (A : α → β → ComplexScalar R) (B : β → γ → ComplexScalar R) :
    conjugate (matMul indices A B) = matMul indices (conjugate A) (conjugate B) := by
  funext a c
  simp only [conjugate, matMul, starSumOver, ComplexScalar.star_mul]
theorem axisHermitian (p : Axis) (a b : Bool) :
    star (entry (imaginaryUnit (R := R)) p a b) = entry imaginaryUnit p b a := by
  cases p <;> cases a <;> cases b <;> apply ComplexScalar.ext <;> simp [entry] <;> grind
theorem wordHermitian {n : Nat} (p : Word n) (a b : Basis n) :
    star (wordEntry (imaginaryUnit (R := R)) p a b) = wordEntry imaginaryUnit p b a := by
  induction p with
  | empty =>
    change star (ofReal (1:R)) = ofReal 1
    exact ComplexScalar.star_ofReal _
  | cons axis w ih =>
    rcases a with ⟨a, as⟩
    rcases b with ⟨b, bs⟩
    change ComplexScalar.star (entry imaginaryUnit axis a b * wordEntry imaginaryUnit w as bs) = _
    rw [ComplexScalar.star_mul, axisHermitian, ih]
    rfl
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.ComplexPauliMoment
end
section
namespace RankSeven.HyperplaneIncidence
open RankSeven.Pauli
def zero : (n : Nat) → Basis n
  | 0 => ()
  | n+1 => (false, zero n)
private theorem twoHeadNodup {α : Type} (xs : List α) (h : xs.Nodup) :
    (productIndices [false,true] xs).Nodup := by
  simp only [productIndices,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nodup_append]
  refine ⟨List.Pairwise.map _ (fun a b ne he => ne (congrArg Prod.snd he)) h,
    List.Pairwise.map _ (fun a b ne he => ne (congrArg Prod.snd he)) h,?_⟩
  intro x hx y hy he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact Bool.noConfusion (congrArg Prod.fst he)
theorem normalsNodup (n : Nat) : (qubitIndices n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | succ n ih => exact twoHeadNodup _ ih
private theorem xorCancelBit (a b : Bool) : (a ^^ (a ^^ b)) = b := by revert a b; decide
theorem xorCancelLeft (n : Nat) (a b : Basis n) : xorBasis n a (xorBasis n a b) = b := by
  induction n with
  | zero => cases b; rfl
  | succ n ih =>
    rcases a with ⟨a,x⟩; rcases b with ⟨b,y⟩
    simp only [xorBasis,xorCancelBit,ih]; rfl
end RankSeven.HyperplaneIncidence
end

section
namespace RankSeven.ExteriorCuts
open Lean.Grind RankSeven.Pauli
variable {R ι : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] [DecidableRel (α := R) (· ≤ ·)]
structure Wedge7 where
  i : Fin 7
  j : Fin 7
  k : Fin 7
  m : Fin 7
  ij : i < j
  jk : j < k
  km : k < m
  deriving DecidableEq
def wedges : List Wedge7 := Id.run do
  let labels := List.ofFn fun i : Fin 7 => i
  return labels.flatMap fun i => labels.flatMap fun j =>
    labels.flatMap fun k => labels.flatMap fun m =>
      if h : i < j ∧ j < k ∧ k < m then [⟨i,j,k,m,h.1,h.2.1,h.2.2⟩] else []
end RankSeven.ExteriorCuts
end
section
namespace RankSeven.HyperplaneInduction
open Lean.Grind RankSeven.Pauli RankSeven.HyperplaneIncidence
open ExteriorPauliBase (sumOnIndex)
def cubeDecEq : (n : Nat) → DecidableEq (Basis n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    letI : DecidableEq (Basis n) := cubeDecEq n
    inferInstanceAs (DecidableEq (Bool × Basis n))
variable {R α β : Type} [Lean.Grind.CommRing R]
theorem pairMember {xs : List α} {x y : α} (hx : x∈xs) (hy : y∈xs) :
    (x,y) ∈ productIndices xs xs := List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
theorem pairsNodup (xs : List α) (ys : List β) (hx : xs.Nodup) (hy : ys.Nodup) :
    (productIndices xs ys).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hx
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun _ _ ne e => ne (congrArg Prod.snd e)) hy,ih nd,?_⟩
    intro u hu v hv eq
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨c,hc,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
    have ac := congrArg Prod.fst eq
    change a=c at ac
    exact fresh (ac ▸ hc)
def sourceSite (w : ExteriorCuts.Wedge7) (j : Fin 4) : Fin 7 :=
  match j.val with | 0 => w.i | 1 => w.j | 2 => w.k | _ => w.m
def minor4 {C S : Type} [Lean.Grind.CommRing C] (A : S → Fin 7 → C) (row : Fin 4 → S)
    (w : ExteriorCuts.Wedge7) : C := sumOver ExteriorPauliBase.permutations fun perm =>
  let v := A (row 0) (sourceSite w perm.1.1) * A (row 1) (sourceSite w perm.1.2) *
           A (row 2) (sourceSite w perm.2.1) * A (row 3) (sourceSite w perm.2.2)
  if ExteriorPauliBase.oddPermutation perm then -v else v
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.HyperplaneInduction
end
section
namespace RankSeven.PhysicalPairedReduction
open Lean.Grind Pauli ComplexPauliMoment
open ComplexScalar (star ofReal imaginaryUnit normSq)
open ComplexExterior (starSumOver)
variable {R α β γ : Type} [Lean.Grind.CommRing R]
private theorem realEmbeddingMul (a b : R) : ofReal (a*b) = ofReal a * ofReal b := by
  apply ComplexScalar.ext <;> simp <;> grind
theorem realEmbeddingPow (a : R) (n : Nat) : ofReal (a^n) = (ofReal a)^n := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero]; rfl
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, realEmbeddingMul, ih]
def frameTwirl {n : Nat} (U : Basis n → α → ComplexScalar R) :
    Four α → Four α → ComplexScalar R :=
  let xs := fourIndices (qubitIndices n)
  matMul xs (matMul xs (transpose (tensorFour (conjugate U))) (unnormalizedTwirl imaginaryUnit))
    (tensorFour U)
def dagger (A : α → β → ComplexScalar R) : β → α → ComplexScalar R :=
  transpose (conjugate A)
theorem daggerProduct (middle : List β) (A : α → β → ComplexScalar R)
    (B : β → γ → ComplexScalar R) :
    dagger (matMul middle A B) = matMul middle (dagger B) (dagger A) := by
  unfold dagger
  rw [conjugateMatMul, transposeMatMul]
theorem conjugateFour (A : α → β → ComplexScalar R) :
    conjugate (tensorFour A) = tensorFour (conjugate A) := by
  funext a b
  simp only [conjugate, tensorFour, tensor, ComplexScalar.star_mul]
def diagonal [DecidableEq α] (h : α → R) (a b : α) : ComplexScalar R :=
  if a = b then ofReal (h a) else 0
theorem diagonalAction [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (h : α → R) (A : α → β → ComplexScalar R) (a : α) (b : β) (ha : a ∈ xs) :
    matMul xs (diagonal h) A a b = ofReal (h a) * A a b := by
  unfold matMul
  have term (j : α) : diagonal h a j * A j b =
      if a = j then ofReal (h a) * A j b else 0 := by
    by_cases same : a = j <;> simp [diagonal, same, Lean.Grind.Semiring.zero_mul]
  rw [sumOverCongr _ term]
  exact ExteriorPauliBase.sumOnIndex xs a _ nd ha
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.PhysicalPairedReduction
end

section
namespace RankSeven.PlaneOrientation
open RankSeven.Pauli
def label : (n : Nat) → Basis n → Nat
  | 0, _ => 0
  | n+1, (b,v) => (if b then 2^n else 0) + label n v
theorem labelBound (n : Nat) (v : Basis n) : label n v < 2^n := by
  induction n with
  | zero => cases v; decide
  | succ n ih =>
    rcases v with ⟨b,v⟩
    have h := ih v
    cases b <;> simp [label,Nat.pow_succ] <;> omega
theorem labelInjective (n : Nat) (x y : Basis n) (eq : label n x = label n y) : x=y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    rcases x with ⟨b,x⟩; rcases y with ⟨c,y⟩
    have hx := labelBound n x
    have hy := labelBound n y
    cases b <;> cases c <;> simp [label] at eq
    all_goals first | exact congrArg (fun w => (_,w)) (ih x y eq) | omega
def inverted : (n : Nat) → Basis n → Basis n → Bool
  | 0, _, _ => false
  | n+1, (a,x), (b,y) => if a=b then inverted n x y else a
theorem inverted_iff (n : Nat) (x y : Basis n) :
    inverted n x y = true ↔ label n y < label n x := by
  induction n with
  | zero => simp [label,inverted]
  | succ n ih =>
    rcases x with ⟨b,x⟩; rcases y with ⟨c,y⟩
    have hx := labelBound n x
    have hy := labelBound n y
    cases b <;> cases c <;> simp [label,inverted,ih] <;> omega
def pivotFlip : (n : Nat) → Basis n → Basis n → Bool
  | 0, _, _ => false
  | n+1, (d,rest), (b,t) => if d then b else pivotFlip n rest t
theorem translatedComparison (n : Nat) (t x y : Basis n) :
    inverted n (xorBasis n t x) (xorBasis n t y) =
      (inverted n x y ^^ pivotFlip n (xorBasis n x y) t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨a,t⟩; rcases x with ⟨b,x⟩; rcases y with ⟨c,y⟩
    cases a <;> cases b <;> cases c <;> simp [xorBasis,inverted,pivotFlip,ih]
def translate {n : Nat} (t : Basis n) (u : Four (Basis n)) : Four (Basis n) :=
  ((xorBasis n t u.1.1,xorBasis n t u.1.2),(xorBasis n t u.2.1,xorBasis n t u.2.2))
def inversionCount {n : Nat} (u : Four (Basis n)) : Nat :=
  let a := label n u.1.1
  let b := label n u.1.2
  let c := label n u.2.1
  let d := label n u.2.2
  [(decide (b< a)),(decide (c< a)),(decide (d< a)),
    (decide (c< b)),(decide (d< b)),(decide (d< c))].count true
def parity {n : Nat} (u : Four (Basis n)) : Bool := inversionCount u % 2 == 1
private def six (a b c d e f : Bool) := a ^^ b ^^ c ^^ d ^^ e ^^ f
private theorem sixParity (a b c d e f : Bool) :
    ([a,b,c,d,e,f].count true % 2 == 1) = six a b c d e f := by
  revert a b c d e f; decide
private theorem decInverted (n : Nat) (a b : Basis n) :
    decide (label n b < label n a) = inverted n a b := by
  have h := inverted_iff n a b
  cases h' : inverted n a b <;> simp_all
private theorem parityFormula {n : Nat} (a b c d : Basis n) :
    parity ((a,b),(c,d)) = six (inverted n a b) (inverted n a c) (inverted n a d)
      (inverted n b c) (inverted n b d) (inverted n c d) := by
  simp only [parity,inversionCount,decInverted,sixParity]
private theorem cancelPairs (a b c d e f p q r : Bool) :
    six (a^^p) (b^^q) (c^^r) (d^^r) (e^^q) (f^^p) = six a b c d e f := by
  revert a b c d e f p q r; decide
def PlaneRelation {n : Nat} (u : Four (Basis n)) : Prop :=
  xorBasis n u.1.1 u.1.2 = xorBasis n u.2.1 u.2.2
private theorem opposite {n : Nat} (a b c d : Basis n)
    (h : xorBasis n a b = xorBasis n c d) :
    xorBasis n a c = xorBasis n b d ∧ xorBasis n a d = xorBasis n b c := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rcases a with ⟨a,x⟩; rcases b with ⟨b,y⟩; rcases c with ⟨c,z⟩; rcases d with ⟨d,w⟩
    have hd := congrArg Prod.fst h
    have tl := congrArg Prod.snd h
    change (a^^b)=(c^^d) at hd
    change xorBasis n x y = xorBasis n z w at tl
    obtain ⟨p,q⟩ := ih x y z w tl
    simp only [xorBasis,p,q]
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all <;> exact ⟨rfl,rfl⟩
theorem translationPreservesParity {n : Nat} (t : Basis n) (u : Four (Basis n))
    (plane : PlaneRelation u) : parity (translate t u) = parity u := by
  rcases u with ⟨⟨a,b⟩,c,d⟩
  change xorBasis n a b = xorBasis n c d at plane
  obtain ⟨second,third⟩ := opposite a b c d plane
  change parity ((xorBasis n t a,xorBasis n t b),(xorBasis n t c,xorBasis n t d)) =
    parity ((a,b),(c,d))
  rw [parityFormula,parityFormula]
  simp only [translatedComparison,←plane,←second,←third,cancelPairs]
def selectLabels {α : Type} (f : Fin 4 → α) (p : ExteriorPauliBase.Permutation) : Four α :=
  ((f p.1.1,f p.1.2),(f p.2.1,f p.2.2))
private theorem orderReflection {n : Nat} (f : Fin 4 → Basis n)
    (increasing : ∀ i j, i< j → label n (f i) < label n (f j)) (i j : Fin 4) :
    label n (f i) < label n (f j) ↔ i< j := by
  constructor
  · intro h
    by_cases hij : i=j
    · subst j; omega
    · by_cases hji : j< i
      · have := increasing _ _ hji; omega
      · omega
  · exact increasing i j
theorem parityFromIncreasingLabels {n : Nat} (f : Fin 4 → Basis n)
    (increasing : ∀ i j, i< j → label n (f i) < label n (f j))
    (p : ExteriorPauliBase.Permutation) :
    parity (selectLabels f p) = ExteriorPauliBase.oddPermutation p := by
  simp only [parity,inversionCount,selectLabels,ExteriorPauliBase.oddPermutation,
    orderReflection f increasing]
def Increasing {n : Nat} (u : Four (Basis n)) : Prop :=
  label n u.1.1 < label n u.1.2 ∧ label n u.1.2 < label n u.2.1 ∧ label n u.2.1 < label n u.2.2
theorem sortedParity {n : Nat} (u : Four (Basis n)) (ord : Increasing u) : parity u = false := by
  obtain ⟨ab,bc,cd⟩ := ord
  let a := label n u.1.1
  let b := label n u.1.2
  let c := label n u.2.1
  let d := label n u.2.2
  change a< b at ab
  change b< c at bc
  change c< d at cd
  change ([decide (b< a),decide (c< a),decide (d< a),decide (c< b),decide (d< b),decide (d< c)].count true % 2 == 1) = false
  have hba : ¬b< a := by omega
  have hca : ¬c< a := by omega
  have hda : ¬d< a := by omega
  have hcb : ¬c< b := by omega
  have hdb : ¬d< b := by omega
  have hdc : ¬d< c := by omega
  simp [hba,hca,hda,hcb,hdb,hdc]
theorem translatedSortedPermutationEven {n : Nat} (u : Four (Basis n))
    (sortedU : Increasing u) (plane : PlaneRelation u)
    (f : Fin 4 → Basis n) (increasingF : ∀ i j, i< j → label n (f i) < label n (f j))
    (p : ExteriorPauliBase.Permutation) (t : Basis n)
    (aligned : selectLabels f p = translate t u) : ExteriorPauliBase.oddPermutation p = false := by
  rw [←parityFromIncreasingLabels f increasingF,aligned,translationPreservesParity t u plane,
    sortedParity u sortedU]
end RankSeven.PlaneOrientation
end
section
namespace RankSeven.GenericExteriorKernel
open RankSeven.Pauli RankSeven.HyperplaneIncidence RankSeven.ExteriorPauliBase Lean.Grind
def position {α : Type} (u : Four α) (j : Fin 4) : α :=
  match j.val with
  | 0 => u.1.1
  | 1 => u.1.2
  | 2 => u.2.1
  | _ => u.2.2
def reorder {α : Type} (u : Four α) (p : Permutation) : Four α :=
  ((position u p.1.1, position u p.1.2), (position u p.2.1, position u p.2.2))
private theorem four_cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
def parity {n : Nat} (u : Four (Basis n)) : Basis n :=
  xorBasis n (xorBasis n u.1.1 u.1.2) (xorBasis n u.2.1 u.2.2)
def sameShift {n : Nat} (u v : Four (Basis n)) : Prop :=
  let t := xorBasis n u.1.1 v.1.1
  t = xorBasis n u.1.2 v.1.2 ∧ t = xorBasis n u.2.1 v.2.1 ∧ t = xorBasis n u.2.2 v.2.2
private theorem one_bit_support (a b c d e f g h : Bool) :
    allowedBit ((a,b),(c,d)) ((e,f),(g,h)) = true ↔
    ((a ^^ b) ^^ (c ^^ d)) = false ∧
    (a ^^ e) = (b ^^ f) ∧ (a ^^ e) = (c ^^ g) ∧ (a ^^ e) = (d ^^ h) := by
  revert a b c d e f g h; decide
theorem allowed_iff_parity_shift {n : Nat} (u v : Four (Basis n)) :
    allowedTwirlEntry n u v = true ↔ parity u = zero n ∧ sameShift u v := by
  induction n with
  | zero => simp [allowedTwirlEntry, parity, xorBasis, zero, sameShift]; rfl
  | succ n ih =>
    rw [allowedTwirlEntry, Bool.and_eq_true_iff, ih]
    change (allowedBit ((_,_),(_,_)) ((_,_),(_,_)) = true ∧ _) ↔ _
    rw [one_bit_support]
    simp only [parity, sameShift, remainingBits, xorBasis, zero]
    grind only
private theorem xor_self {n : Nat} (a : Basis n) : xorBasis n a a = zero n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorBasis,zero,ih]; rfl
private theorem xor_zero {n : Nat} (a : Basis n) : xorBasis n a (zero n) = a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih => simp [xorBasis,zero,ih]; rfl
private theorem xor_comm {n : Nat} (a b : Basis n) : xorBasis n a b = xorBasis n b a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorBasis, Bool.xor_comm a.1 b.1, ih a.2 b.2]; rfl
private theorem xor_eq_zero {n : Nat} (a b : Basis n) : xorBasis n a b = zero n ↔ a = b := by
  constructor
  · intro h
    have hc := congrArg (xorBasis n a) h
    simpa only [xorCancelLeft,xor_zero] using hc.symm
  · rintro rfl; exact xor_self _
theorem allowed_iff_translation {n : Nat} (u v : Four (Basis n)) :
    allowedTwirlEntry n u v = true ↔ parity u = zero n ∧
      ∃ t : Basis n, ∀ k : Fin 4, position v k = xorBasis n t (position u k) := by
  rw [allowed_iff_parity_shift]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    let t := xorBasis n u.1.1 v.1.1
    have fix (a b : Basis n) (h : t = xorBasis n a b) : b = xorBasis n t a := by
      rw [h, xor_comm _ a, xorCancelLeft]
    refine ⟨t, fun k => ?_⟩
    rcases four_cases k with h|h|h|h <;> subst k
    · exact fix _ _ rfl
    · exact fix _ _ h₁
    · exact fix _ _ h₂
    · exact fix _ _ h₃
  · rintro ⟨t,h⟩
    have atK (k : Fin 4) : xorBasis n (position u k) (position v k) = t := by
      rw [h, xor_comm t, xorCancelLeft]
    exact ⟨(atK 0).trans (atK 1).symm, (atK 0).trans (atK 2).symm, (atK 0).trans (atK 3).symm⟩
def indexXor (a b : Fin 4) : Fin 4 := Fin.ofNat 4 (a.val ^^^ b.val)
def shiftPermutation (k : Fin 4) : Permutation :=
  ((k, indexXor 1 k), (indexXor 2 k, indexXor 3 k))
private def paramBit (x a b : Bool) (i : Fin 4) : Bool :=
  position ((x, x ^^ a), (x ^^ b, (x ^^ a) ^^ b)) i
def planePoint : (n : Nat) → Basis n → Basis n → Basis n → Fin 4 → Basis n
  | 0, _, _, _, _ => ()
  | n+1, x, a, b, i => (paramBit x.1 a.1 b.1 i, planePoint n x.2 a.2 b.2 i)
private theorem param_bit_difference : ∀ (x y a b : Bool) (p q : Fin 4),
    (paramBit x a b p ^^ paramBit y a b q) = paramBit (x ^^ y) a b (indexXor p q) := by decide
theorem planePoint_difference {n : Nat} (x y a b : Basis n) (p q : Fin 4) :
    xorBasis n (planePoint n x a b p) (planePoint n y a b q) =
      planePoint n (xorBasis n x y) a b (indexXor p q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorBasis,planePoint,param_bit_difference,ih x.2 y.2 a.2 b.2]; rfl
private theorem coordinates {n : Nat} (x a b : Basis n) :
    planePoint n x a b 0 = x ∧ planePoint n x a b 1 = xorBasis n x a ∧
    planePoint n x a b 2 = xorBasis n x b ∧
    planePoint n x a b 3 = xorBasis n (xorBasis n x a) b := by
  induction n with
  | zero => cases x; exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := ih x.2 a.2 b.2
    simp only [planePoint,paramBit,position,xorBasis,h₀,h₁,h₂,h₃]
    exact ⟨rfl,rfl,rfl,rfl⟩
theorem position_planeFrame {n : Nat} (x a b : Basis n) (k : Fin 4) :
    position (affinePlaneFrame x a b) k = planePoint n x a b k := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := coordinates x a b
  rcases four_cases k with h|h|h|h <;> subst k
  · exact h₀.symm
  · exact h₁.symm
  · exact h₂.symm
  · exact h₃.symm
private theorem planePoint_injective {n : Nat} (x a b : Basis n)
    (ha : a ≠ zero n) (hb : b ≠ zero n) (hab : a ≠ b)
    (p q : Fin 4) (h : planePoint n x a b p = planePoint n x a b q) : p = q := by
  have hz : planePoint n (zero n) a b (indexXor p q) = zero n := by
    calc
      _ = planePoint n (xorBasis n x x) a b (indexXor p q) := by rw [xor_self]
      _ = xorBasis n (planePoint n x a b p) (planePoint n x a b q) := (planePoint_difference _ _ _ _ _ _).symm
      _ = zero n := by rw [h, xor_self]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := coordinates (zero n) a b
  have za : xorBasis n (zero n) a = a := (xor_comm _ _).trans (xor_zero _)
  have zb : xorBasis n (zero n) b = b := (xor_comm _ _).trans (xor_zero _)
  rw [za] at h₁ h₃
  rw [zb] at h₂
  have ind : indexXor p q = 0 := by
    rcases four_cases (indexXor p q) with c|c|c|c
    · exact c
    · rw [c,h₁] at hz; contradiction
    · rw [c,h₂] at hz; contradiction
    · rw [c,h₃] at hz; exact False.elim (hab ((xor_eq_zero a b).mp hz))
  have cancel : ∀ (i j : Fin 4), indexXor i j = 0 → i=j := by decide
  exact cancel p q ind
private theorem indexConditions (p : Permutation) :
    ((indexXor 0 p.1.1 = indexXor 1 p.1.2) ∧
     (indexXor 0 p.1.1 = indexXor 2 p.2.1) ∧
     (indexXor 0 p.1.1 = indexXor 3 p.2.2)) ↔ p = shiftPermutation p.1.1 := by
  rcases p with ⟨⟨w,x⟩,y,z⟩; revert w x y z; decide
theorem parallel_permutation_iff {n : Nat} (x y a b : Basis n)
    (ha : a ≠ zero n) (hb : b ≠ zero n) (hab : a ≠ b) (p : Permutation) :
    allowedTwirlEntry n (affinePlaneFrame x a b) (reorder (affinePlaneFrame y a b) p) = true ↔
      p = shiftPermutation p.1.1 := by
  have hp := ((allowed_iff_parity_shift _ _).mp (parallelPlaneAllowed x x a b)).1
  rw [allowed_iff_parity_shift, and_iff_right hp, ← indexConditions]
  have inj (k l : Fin 4) : planePoint n (xorBasis n x y) a b k = planePoint n (xorBasis n x y) a b l ↔ k = l :=
    ⟨planePoint_injective _ _ _ ha hb hab _ _, fun e => e ▸ rfl⟩
  let dif (k l : Fin 4) := xorBasis n (position (affinePlaneFrame x a b) k) (position (affinePlaneFrame y a b) l)
  change (dif 0 p.1.1 = dif 1 p.1.2 ∧ dif 0 p.1.1 = dif 2 p.2.1 ∧ dif 0 p.1.1 = dif 3 p.2.2) ↔ _
  have delta (k l : Fin 4) : dif k l = planePoint n (xorBasis n x y) a b (indexXor k l) := by
    dsimp [dif]; rw [position_planeFrame,position_planeFrame,planePoint_difference]
  simp only [delta,inj]
def signed {C : Type} [Lean.Grind.CommRing C] (b : Bool) (x : C) : C := if b then -x else x
def wordMinor {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i : C) (w : Word n) (u v : Four (Basis n)) : C :=
  sumOver permutations fun p =>
    signed (oddPermutation p) (tensorFour (wordEntry i w) u (reorder v p))
def exteriorKernel {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i half : C) (u v : Four (Basis n)) : C :=
  half^(n+n) * sumOver (words n) (fun w => wordMinor i w u v)
private theorem sumSigned {C α : Type} [Lean.Grind.CommRing C] (b : Bool) (xs : List α) (f : α → C) :
    sumOver xs (fun a => signed b (f a)) = signed b (sumOver xs f) := by
  induction xs with
  | nil => cases b <;> simp [sumOver,signed] <;> grind
  | cons x xs ih =>
    cases b <;> simp [sumOver,signed] at * <;> grind
theorem kernel_as_signed_translations {C : Type} [Lean.Grind.CommRing C] {n : Nat}
    (i half : C) (hi : i^4=1) (hhalf : 2*half=1) (u v : Four (Basis n)) :
    exteriorKernel i half u v = sumOver permutations (fun p =>
      if allowedTwirlEntry n u (reorder v p) then signed (oddPermutation p) (half^n) else 0) := by
  unfold exteriorKernel wordMinor
  rw [sumOverSwap (words n) permutations, sumOverMulLeft]
  apply sumOverCongr
  intro p
  rw [sumSigned]
  have normalize := normalizedTwirlEntry i half hi hhalf u (reorder v p)
  unfold unnormalizedTwirl at normalize
  cases h : allowedTwirlEntry n u (reorder v p) <;> cases oddPermutation p <;>
    simp [h,signed] at * <;> grind
def isShift (p : Permutation) : Bool := p == shiftPermutation p.1.1
theorem four_even_shifts :
    permutations.filter isShift = [shiftPermutation 0,shiftPermutation 1,shiftPermutation 2,shiftPermutation 3] ∧
    ∀ k : Fin 4, oddPermutation (shiftPermutation k) = false := by decide
private theorem sumIndicator {C α : Type} [Lean.Grind.CommRing C] (xs : List α) (b : α → Bool) (f : α → C) :
    sumOver xs (fun x => if b x then f x else 0) = sumOver (xs.filter b) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : b x <;> simp [h,sumOver] at * <;> grind
private theorem sumOnShifts {C : Type} [Lean.Grind.CommRing C] (q : C) :
    sumOver permutations (fun p => if isShift p then signed (oddPermutation p) q else 0) = 4*q := by
  rw [sumIndicator, four_even_shifts.1]
  simp only [sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,four_even_shifts.2,signed]
  grind
theorem parallel_exterior_kernel {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i half : C)
    (hi : i^4=1) (hhalf : 2*half=1) (x y a b : Basis n)
    (ha : a ≠ zero n) (hb : b ≠ zero n) (hab : a≠b) :
    exteriorKernel i half (affinePlaneFrame x a b) (affinePlaneFrame y a b) = 4*half^n := by
  rw [kernel_as_signed_translations _ _ hi hhalf, ← sumOnShifts]
  apply sumOverCongr
  intro p
  have h := parallel_permutation_iff x y a b ha hb hab p
  simp only [isShift, beq_iff_eq, h]
private theorem zero_sum {C α : Type} [Lean.Grind.CommRing C] (xs : List α) (f : α → C) (h : ∀ x ∈ xs, f x=0) :
    sumOver xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change f a + sumOver xs f = 0
    rw [h _ (by simp), ih (by intro x hx; exact h x (by simp [hx]))]
    grind
theorem position_reorder {α : Type} (u : Four α) (p : Permutation) (k : Fin 4) :
    position (reorder u p) k = position u (position p k) := by
  rcases four_cases k with h|h|h|h <;> subst k <;> rfl
private def mapFour {α β : Type} (f : α → β) (u : Four α) : Four β :=
  ((f u.1.1, f u.1.2), (f u.2.1, f u.2.2))
private theorem map_position {α β : Type} (f : α → β) (u : Four α) (k : Fin 4) :
    f (position u k) = position (mapFour f u) k := by
  rcases four_cases k with h|h|h|h <;> subst k <;> rfl
private theorem map_reorder {α β : Type} (f : α → β) (u : Four α) (p : Permutation) :
    mapFour f (reorder u p) = reorder (mapFour f u) p := by
  unfold mapFour reorder
  rw [map_position f u p.1.1,map_position f u p.1.2,map_position f u p.2.1,map_position f u p.2.2]
  rfl
private def bitParity (u : Four Bool) := (u.1.1 ^^ u.1.2) ^^ (u.2.1 ^^ u.2.2)
private theorem bitParity_reorder (u : Four Bool) (p : Permutation) (hp : distinct p = true) :
    bitParity (reorder u p) = bitParity u := by
  rcases u with ⟨⟨a,b⟩,c,d⟩; rcases p with ⟨⟨j,k⟩,l,h⟩
  revert hp; revert a b c d j k l h; decide
theorem parity_reorder {n : Nat} (u : Four (Basis n)) (p : Permutation) (hp : p ∈ permutations) :
    parity (reorder u p) = parity u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Four (Bool × Basis n) at u
    change (bitParity (mapFour Prod.fst (reorder u p)), parity (mapFour Prod.snd (reorder u p))) =
      (bitParity (mapFour Prod.fst u), parity (mapFour Prod.snd u))
    rw [map_reorder Prod.fst u p,map_reorder Prod.snd u p,bitParity_reorder _ _ (List.mem_filter.mp hp).2,ih]
private theorem reorder_compose {α : Type} (u : Four α) (p s : Permutation) :
    reorder (reorder u p) s = reorder u (reorder p s) := by
  change ((position (reorder u p) _,position (reorder u p) _),
          (position (reorder u p) _,position (reorder u p) _)) = _
  simp only [position_reorder]; rfl
private theorem permutation_table : permutations.all (fun s =>
    decide ((permutations.map (reorder s)).Perm permutations) &&
    decide ((permutations.map (fun p => reorder p s)).Perm permutations) &&
    permutations.all (fun p => oddPermutation (reorder s p) == (oddPermutation s ^^ oddPermutation p))) = true := by
  decide
private theorem perm_facts (s : Permutation) (hs : s ∈ permutations) :
    (permutations.map (reorder s)).Perm permutations ∧
    (permutations.map (fun p => reorder p s)).Perm permutations ∧
    ∀ p ∈ permutations, oddPermutation (reorder s p) = (oddPermutation s ^^ oddPermutation p) := by
  have h := List.all_eq_true.mp permutation_table s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
private theorem perm_sum {C α : Type} [Lean.Grind.CommRing C] {xs ys : List α} (h : xs.Perm ys) (f : α → C) :
    sumOver xs f = sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
private theorem reindex {C : Type} [Lean.Grind.CommRing C] (g : Permutation → Permutation)
    (hg : (permutations.map g).Perm permutations) (f : Permutation → C) :
    sumOver permutations f = sumOver permutations (fun p => f (g p)) := by
  simpa only [sumOver,List.map_map,Function.comp_def] using (perm_sum hg f).symm
private theorem sum_congr_mem {C α : Type} [Lean.Grind.CommRing C] (xs : List α) {f g : α → C}
    (h : ∀ a ∈ xs, f a=g a) : sumOver xs f = sumOver xs g :=
  congrArg List.sum (List.map_congr_left h)
private theorem signed_xor {C : Type} [Lean.Grind.CommRing C] (a b : Bool) (q : C) :
    signed (a ^^ b) q = signed a (signed b q) := by
  cases a <;> cases b <;> simp [signed] <;> grind
private def weight {C : Type} [Lean.Grind.CommRing C] {n : Nat} (q : C) (u v : Four (Basis n)) (p : Permutation) : C :=
  signed (oddPermutation p) (if allowedTwirlEntry n u (reorder v p) then q else 0)
private theorem kernel_weight {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i half : C) (hi : i^4=1)
    (hhalf : 2*half=1) (u v : Four (Basis n)) :
    exteriorKernel i half u v = sumOver permutations (weight (half^n) u v) := by
  rw [kernel_as_signed_translations _ _ hi hhalf]
  apply sumOverCongr
  intro p
  unfold weight
  cases allowedTwirlEntry n u (reorder v p) <;> cases oddPermutation p <;> simp [signed] <;> grind
theorem kernel_reorder_right {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i half : C) (hi : i^4=1)
    (hhalf : 2*half=1) (u v : Four (Basis n)) (s : Permutation) (hs : s ∈ permutations) :
    exteriorKernel i half u (reorder v s) = signed (oddPermutation s) (exteriorKernel i half u v) := by
  rw [kernel_weight _ _ hi hhalf,kernel_weight _ _ hi hhalf,← sumSigned,
    reindex (reorder s) (perm_facts s hs).1 (fun p => signed (oddPermutation s) (weight (half^n) u v p))]
  apply sum_congr_mem
  intro p hp
  unfold weight
  rw [reorder_compose,(perm_facts s hs).2.2 p hp,signed_xor]
  cases oddPermutation s <;> simp [signed] <;> grind
private theorem xor_assoc {n : Nat} (a b c : Basis n) :
    xorBasis n a (xorBasis n b c) = xorBasis n (xorBasis n a b) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ x y z : Bool, (x ^^ (y ^^ z)) = ((x ^^ y) ^^ z) := by decide
    simp only [xorBasis,h,ih a.2 b.2 c.2]; rfl
theorem parity_zero_frame {n : Nat} (u : Four (Basis n)) (hu : parity u = zero n) :
    u = affinePlaneFrame u.1.1 (xorBasis n u.1.1 u.1.2) (xorBasis n u.1.1 u.2.1) := by
  rcases u with ⟨⟨p,q⟩,r,s⟩
  change xorBasis n (xorBasis n p q) (xorBasis n r s) = zero n at hu
  have opposite := (xor_eq_zero _ _).mp hu
  change ((p,q),(r,s)) = ((p,xorBasis n p (xorBasis n p q)),
    (xorBasis n p (xorBasis n p r), xorBasis n (xorBasis n p (xorBasis n p q)) (xorBasis n p r)))
  rw [xorCancelLeft,xorCancelLeft,xor_assoc,xor_comm q p,xor_comm (xorBasis n p q) r,
    opposite,xorCancelLeft]
private theorem translate_frame {n : Nat} (t x a b : Basis n) :
    PlaneOrientation.translate t (affinePlaneFrame x a b) = affinePlaneFrame (xorBasis n t x) a b := by
  unfold PlaneOrientation.translate affinePlaneFrame
  simp only [xor_assoc]
private theorem position_increasing {n : Nat} (u : Four (Basis n)) (ord : PlaneOrientation.Increasing u)
    (i j : Fin 4) (hij : i< j) :
    PlaneOrientation.label n (position u i) < PlaneOrientation.label n (position u j) := by
  obtain ⟨h₁,h₂,h₃⟩ := ord
  rcases four_cases i with h|h|h|h <;> subst i <;>
    rcases four_cases j with h|h|h|h <;> subst j <;> simp [position] at * <;> omega
theorem sorted_supported_kernel {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i half : C) (hi : i^4=1)
    (hhalf : 2*half=1) (u v : Four (Basis n))
    (ordU : PlaneOrientation.Increasing u) (ordV : PlaneOrientation.Increasing v)
    (p : Permutation) (hp : p ∈ permutations) (supported : allowedTwirlEntry n u (reorder v p) = true) :
    exteriorKernel i half u v = 4*half^n := by
  obtain ⟨hu,t,ht⟩ := (allowed_iff_translation _ _).mp supported
  let x := u.1.1
  let a := xorBasis n x u.1.2
  let b := xorBasis n x u.2.1
  have row : u = affinePlaneFrame x a b := parity_zero_frame u hu
  have translated : reorder v p = PlaneOrientation.translate t u := by
    exact Prod.ext (Prod.ext (ht 0) (ht 1)) (Prod.ext (ht 2) (ht 3))
  have rowPlane : PlaneOrientation.PlaneRelation u := (xor_eq_zero _ _).mp hu
  have even := PlaneOrientation.translatedSortedPermutationEven u ordU rowPlane
    (position v) (position_increasing v ordV) p t translated
  have ord := ordU
  obtain ⟨h₁,h₂,h₃⟩ := ord
  have ha : a ≠ zero n := by
    intro h
    have he : u.1.1 = u.1.2 := (xor_eq_zero _ _).mp h
    rw [he] at h₁; omega
  have hb : b ≠ zero n := by
    intro h
    have he : u.1.1 = u.2.1 := (xor_eq_zero _ _).mp h
    rw [he] at h₁; omega
  have hab : a≠b := by
    intro h
    have he := congrArg (xorBasis n x) h
    change xorBasis n x (xorBasis n x u.1.2) = xorBasis n x (xorBasis n x u.2.1) at he
    rw [xorCancelLeft,xorCancelLeft] at he
    rw [he] at h₂; omega
  have pairFrame : reorder v p = affinePlaneFrame (xorBasis n t x) a b := translated.trans
    ((congrArg (PlaneOrientation.translate t) row).trans (translate_frame t x a b))
  have lift := kernel_reorder_right i half hi hhalf u v p hp
  rw [even] at lift
  change exteriorKernel i half u (reorder v p) = exteriorKernel i half u v at lift
  calc
    _ = exteriorKernel i half u (reorder v p) := lift.symm
    _ = exteriorKernel i half (affinePlaneFrame x a b) (affinePlaneFrame (xorBasis n t x) a b) :=
      (congrArg (fun w => exteriorKernel i half w (reorder v p)) row).trans
        (congrArg (exteriorKernel i half (affinePlaneFrame x a b)) pairFrame)
    _ = _ := parallel_exterior_kernel i half hi hhalf _ _ a b ha hb hab
def supportedPair {n : Nat} (u v : Four (Basis n)) : Bool :=
  permutations.any (fun p => allowedTwirlEntry n u (reorder v p))
theorem sorted_kernel_entry {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i half : C) (hi : i^4=1)
    (hhalf : 2*half=1) (u v : Four (Basis n)) (ordU : PlaneOrientation.Increasing u)
    (ordV : PlaneOrientation.Increasing v) :
    exteriorKernel i half u v = if supportedPair u v then 4*half^n else 0 := by
  cases h : supportedPair u v with
  | true =>
    obtain ⟨p,hp,he⟩ := List.any_eq_true.mp h
    exact sorted_supported_kernel i half hi hhalf u v ordU ordV p hp he
  | false =>
    rw [kernel_as_signed_translations _ _ hi hhalf]
    apply zero_sum
    intro p hp
    split
    next he =>
      have ht : supportedPair u v = true := List.any_eq_true.mpr ⟨p,hp,he⟩
      simp_all
    next => rfl
end RankSeven.GenericExteriorKernel
end
section
namespace RankSeven.PhysicalWedges
open Lean.Grind Pauli PlaneOrientation HyperplaneIncidence HyperplaneInduction
open GenericExteriorKernel (position)
abbrev Coordinate (n : Nat) := {u : Four (Basis n) // Increasing u}
local instance {n : Nat} (u : Four (Basis n)) : Decidable (Increasing u) := by
  unfold Increasing
  infer_instance
private def increasingOnly {n : Nat} (u : Four (Basis n)) : Option (Coordinate n) :=
  if h : Increasing u then some ⟨u, h⟩ else none
def coords (n : Nat) : List (Coordinate n) :=
  (fourIndices (qubitIndices n)).filterMap increasingOnly
def mapFourSites {α β : Type} (f : α → β) (u : Four α) : Four β :=
  ((f u.1.1, f u.1.2), (f u.2.1, f u.2.2))
theorem mapFourPosition {α β : Type} (f : α → β) (u : Four α) (i : Fin 4) :
    position (mapFourSites f u) i = f (position u i) := by
  have possibilities : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases possibilities with rfl | rfl | rfl | rfl <;> rfl
theorem fourExt {α : Type} {u v : Four α} (pointwise : ∀ j, position u j = position v j) : u = v :=
  Prod.ext (Prod.ext (pointwise 0) (pointwise 1)) (Prod.ext (pointwise 2) (pointwise 3))
section Kernels
variable {R α β : Type} [Lean.Grind.CommRing R] [DecidableEq α] [DecidableEq β]
end Kernels
section Base
end Base
end RankSeven.PhysicalWedges
end

section
namespace RankSeven.PhysicalChartRestriction
open Lean.Grind Pauli HyperplaneIncidence HyperplaneInduction
open GenericExteriorKernel (position supportedPair)
open PhysicalWedges
def weight {R : Type} [Lean.Grind.CommRing R] (half : R) (n : Nat) : R := 4 * half^n
theorem weightThree {R : Type} [Lean.Grind.CommRing R] (half : R) (halfUnit : 2 * half = 1) :
    weight half 3 = half := by
  unfold weight
  calc
    _ = (2 * half)^2 * half := by grind
    _ = _ := by rw [halfUnit]; grind
theorem weightDouble {R : Type} [Lean.Grind.CommRing R] (half : R) (halfUnit : 2 * half = 1) (n : Nat) :
    weight half n = 2 * weight half (n+1) := by
  unfold weight
  rw [Lean.Grind.Semiring.pow_succ]
  calc
    _ = 4 * half^n * (2*half) := by rw [halfUnit, Lean.Grind.Semiring.mul_one]
    _ = _ := by grind
end RankSeven.PhysicalChartRestriction
end
section
namespace RankSeven
open Lean.Grind Pauli
variable {C α : Type} [Lean.Grind.CommRing C]
def deleteColumn [DecidableEq α] (xs : List α) (j : α) : List α :=
  xs.filter (fun i => decide (i ≠ j))
theorem deleteColumn_mem [DecidableEq α] {xs : List α} {j i : α} :
    i ∈ deleteColumn xs j ↔ i ∈ xs ∧ i ≠ j := by
  rw [deleteColumn, List.mem_filter]
  simp only [decide_eq_true_eq]
theorem columnSplit [DecidableEq α] (xs : List α) (pivot : α) (f : α → C)
    (distinct : xs.Nodup) (present : pivot ∈ xs) :
    (deleteColumn xs pivot).length + 1 = xs.length ∧
    sumOver xs f = f pivot + sumOver (deleteColumn xs pivot) f := by
  induction xs with
  | nil => cases present
  | cons a xs ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    by_cases same : a = pivot
    · subst a
      have filterTail : deleteColumn xs pivot = xs := by
        apply List.filter_eq_self.mpr
        intro i member
        have ne : i ≠ pivot := fun eq => fresh (eq ▸ member)
        exact decide_eq_true ne
      have deleted : deleteColumn (pivot :: xs) pivot = xs := by
        unfold deleteColumn at *
        rw [List.filter_cons, if_neg (by simp : ¬ (decide (pivot ≠ pivot) = true)), filterTail]
      rw [deleted]
      exact ⟨rfl, rfl⟩
    · have inTail : pivot ∈ xs := by
        rcases List.mem_cons.mp present with first | later
        · exact False.elim (same first.symm)
        · exact later
      obtain ⟨size, sums⟩ := ih tailDistinct inTail
      have chosen : deleteColumn (a :: xs) pivot = a :: deleteColumn xs pivot := by
        unfold deleteColumn
        rw [List.filter_cons, if_pos (decide_eq_true same)]
      rw [chosen]
      constructor
      · simp only [List.length_cons]
        omega
      · change f a + sumOver xs f = f pivot + (f a + sumOver (deleteColumn xs pivot) f)
        rw [sums]
        grind
end RankSeven
end

section
namespace RankSeven.PhysicalExteriorCompression
open Lean.Grind Pauli PhysicalWedges PhysicalChartRestriction HyperplaneInduction
open GenericExteriorKernel (position supportedPair exteriorKernel)
variable {R : Type} [Lean.Grind.CommRing R]
def wedgeRows {n : Nat} (w : Coordinate n) (j : Fin 4) : Basis n := position w.val j
private theorem ofRealMul (a b : R) :
    ComplexScalar.ofReal a * ComplexScalar.ofReal b = ComplexScalar.ofReal (a*b) := by
  apply ComplexScalar.ext <;> simp <;> grind
private theorem ofRealPow (a : R) (n : Nat) :
    (ComplexScalar.ofReal a)^n = ComplexScalar.ofReal (a^n) := by
  induction n with
  | zero =>
    simp only [Lean.Grind.Semiring.pow_zero]
    rfl
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, ih, ofRealMul]
theorem normalizedComplexEntry (half : R) (halfUnit : 2*half = 1) {n : Nat}
    (u v : Coordinate n) :
    exteriorKernel ComplexScalar.imaginaryUnit (ComplexScalar.ofReal half) u.val v.val =
      ComplexScalar.ofReal (if supportedPair u.val v.val then weight half n else 0) := by
  have halfComplex : 2 * ComplexScalar.ofReal half = (1 : ComplexScalar R) := by
    change ComplexScalar.ofReal (2:R) * ComplexScalar.ofReal half = ComplexScalar.ofReal 1
    rw [ofRealMul, halfUnit]
  rw [GenericExteriorKernel.sorted_kernel_entry _ _ ComplexScalar.imaginaryUnit_fourth
    halfComplex u.val v.val u.property v.property]
  split
  · unfold weight
    change ComplexScalar.ofReal (4 : R) * (ComplexScalar.ofReal half) ^ n =
      ComplexScalar.ofReal (4 * half ^ n)
    rw [ofRealPow, ofRealMul]
  · rfl
def physicalKernel {n : Nat} (half : R) (uv : Coordinate n × Coordinate n) : R :=
  (exteriorKernel ComplexScalar.imaginaryUnit (ComplexScalar.ofReal half) uv.1.val uv.2.val).re
theorem physicalKernel_eq (half : R) (halfUnit : 2*half = 1) {n : Nat}
    (uv : Coordinate n × Coordinate n) :
    physicalKernel half uv = if supportedPair uv.1.val uv.2.val then weight half n else 0 := by
  unfold physicalKernel
  rw [normalizedComplexEntry half halfUnit, ComplexScalar.re_ofReal]
def inverseWeight (R : Type) [Lean.Grind.CommRing R] (k : Nat) : R := (2 : R)^(k+1)
theorem inverseWeight_mul_weight (half : R) (halfUnit : 2*half = 1) (k : Nat) :
    inverseWeight R k * weight half (k+3) = 1 := by
  induction k with
  | zero =>
    rw [weightThree half halfUnit]
    unfold inverseWeight
    simpa only [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_mul] using halfUnit
  | succ k ih =>
    change (2 : R)^((k+1)+1) * weight half ((k+3)+1) = 1
    rw [Lean.Grind.Semiring.pow_succ]
    calc
      _ = (2 : R)^(k+1) * (2 * weight half ((k+3)+1)) := by grind
      _ = _ := by
        rw [← weightDouble half halfUnit (k+3)]
        exact ih
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.PhysicalExteriorCompression
end
section
namespace RankSeven.PhysicalExteriorPositivity
open Lean.Grind Pauli HyperplaneIncidence GenericExteriorKernel ExteriorPauliBase
open HyperplaneInduction PhysicalWedges
private theorem inverse (p : Permutation) (hp : p∈permutations) :
    ∃ s∈permutations, ∀ k : Fin 4, position p (position s k)=k := by
  have table : permutations.all (fun p => permutations.any (fun s =>
    decide (∀ k : Fin 4, position p (position s k)=k))) = true := by decide
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp table p hp)
  exact ⟨s,hs,of_decide_eq_true h⟩
private theorem xorPairs {n : Nat} (a b c : Basis n) :
    xorBasis n (xorBasis n a b) (xorBasis n a c) = xorBasis n b c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bit : ∀ a b c : Bool, ((a^^b)^^(a^^c))=(b^^c) := by decide
    simp only [xorBasis,bit,ih a.2 b.2 c.2]; rfl
private theorem translatedParity {n : Nat} (u v : Four (Basis n)) (t : Basis n)
    (h : ∀ j : Fin 4, position v j=xorBasis n t (position u j)) : parity v=parity u := by
  change xorBasis n (xorBasis n (position v 0) (position v 1))
    (xorBasis n (position v 2) (position v 3))=_
  rw [h,h,h,h,xorPairs,xorPairs]; rfl
theorem supported_iff {n : Nat} (u v : Four (Basis n)) : supportedPair u v=true ↔
    parity u=zero n ∧ ∃ p∈permutations, ∃ t : Basis n,
      ∀ k : Fin 4, position v (position p k) = xorBasis n t (position u k) := by
  constructor
  · intro h
    obtain ⟨p,hp,allowed⟩ := List.any_eq_true.mp h
    obtain ⟨plane,t,he⟩ := (allowed_iff_translation _ _).mp allowed
    exact ⟨plane,p,hp,t,fun k => by simpa only [position_reorder] using he k⟩
  · rintro ⟨plane,p,hp,t,he⟩
    exact List.any_eq_true.mpr ⟨p,hp,(allowed_iff_translation _ _).mpr
      ⟨plane,t,fun k => by simpa only [position_reorder] using he k⟩⟩
theorem supportedSymm {n : Nat} {u v : Four (Basis n)} (h : supportedPair u v=true) :
    supportedPair v u=true := by
  obtain ⟨plane,p,hp,t,he⟩ := (supported_iff _ _).mp h
  obtain ⟨s,hs,undo⟩ := inverse p hp
  have par := translatedParity u (reorder v p) t (fun k => by rw [position_reorder,he])
  rw [parity_reorder _ _ hp,plane] at par
  refine (supported_iff _ _).mpr ⟨par,s,hs,t,fun k => ?_⟩
  have eq := he (position s k)
  rw [undo] at eq
  rw [eq,xorCancelLeft]
variable {R α β : Type} [Lean.Grind.CommRing R]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem physicalKernel_symmetric {n : Nat} (half : R) (unit : 2*half=1) (u v : Coordinate n) :
    PhysicalExteriorCompression.physicalKernel half (u,v) =
      PhysicalExteriorCompression.physicalKernel half (v,u) := by
  have eq : supportedPair u.val v.val = supportedPair v.val u.val :=
    Bool.eq_iff_iff.mpr ⟨supportedSymm,supportedSymm⟩
  simp only [PhysicalExteriorCompression.physicalKernel_eq half unit,eq]
end RankSeven.PhysicalExteriorPositivity
end
section
namespace RankSeven.ExteriorIsometry
open Lean.Grind Pauli HyperplaneInduction ExteriorPauliBase ExteriorCuts
open GenericExteriorKernel (position)
variable {C R S : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
def columns (w : Wedge7) (p : Permutation) : Four (Fin 7) :=
  ((sourceSite w p.1.1,sourceSite w p.1.2),(sourceSite w p.2.1,sourceSite w p.2.2))
private def sg (C : Type) [Lean.Grind.CommRing C] (p : Permutation) : C :=
  if oddPermutation p then -1 else 1
theorem minorTensor (A : S → Fin 7 → C) (r : Four S) (w : Wedge7) :
    minor4 A (position r) w =
      sumOver permutations (fun p => sg C p * tensorFour A r (columns w p)) := by
  unfold minor4
  apply sumOverCongr
  intro p
  simp only [position, Fin.val_zero, columns, tensorFour,tensor,sg]
  change (if oddPermutation p then -(_ * _ * _ * _) else _ * _ * _ * _) = _
  cases oddPermutation p <;> simp <;> grind
def columnGram (xs : List S) (A B : S → Fin 7 → C) (i j : Fin 7) : C :=
  sumOver xs fun x => A x i * B x j
private theorem factorFour (xs : List S) (A B : S → Fin 7 → C) (i j : Four (Fin 7)) :
    sumOver (fourIndices xs) (fun r => tensorFour A r i * tensorFour B r j) =
      tensorFour (columnGram xs A B) i j := by
  let pair (u v : Fin 7 × Fin 7) (r : S × S) :=
    (A r.1 u.1 * B r.1 v.1) * (A r.2 u.2 * B r.2 v.2)
  have f (u v) : sumOver (productIndices xs xs) (pair u v) =
      columnGram xs A B u.1 v.1 * columnGram xs A B u.2 v.2 :=
    factorProductSum xs xs (fun x => A x u.1 * B x v.1) (fun x => A x u.2 * B x v.2)
  calc
    _ = sumOver (fourIndices xs) (fun r => pair i.1 j.1 r.1 * pair i.2 j.2 r.2) := by
      apply sumOverCongr; intro r; dsimp [pair,tensorFour,tensor]; grind
    _ = _ := by
      unfold fourIndices
      rw [factorProductSum,f,f]; rfl
private theorem sumProduct {α β : Type} (xs : List α) (ys : List β) (f : α → C) (g : β → C) :
    sumOver xs f * sumOver ys g = sumOver xs (fun x => sumOver ys (fun y => f x * g y)) := by
  rw [sumOverMulRight]; exact sumOverCongr xs (fun x => sumOverMulLeft ys g (f x))
theorem orderedMinorGram (xs : List S) (A B : S → Fin 7 → C) (w v : Wedge7) :
    sumOver (fourIndices xs) (fun r => minor4 A (position r) w * minor4 B (position r) v) =
    sumOver permutations (fun p => sumOver permutations (fun q =>
      (sg C p * sg C q) * tensorFour (columnGram xs A B) (columns w p) (columns v q))) := by
  simp only [minorTensor,sumProduct]
  rw [sumOverSwap]
  apply sumOverCongr; intro p
  rw [sumOverSwap]
  apply sumOverCongr; intro q
  rw [← factorFour, sumOverMulLeft]
  apply sumOverCongr; intro r; grind
private theorem sumCongrMem {α : Type} (xs : List α) {f g : α → C}
    (h : ∀ x ∈ xs, f x = g x) : sumOver xs f = sumOver xs g :=
  congrArg List.sum (List.map_congr_left h)
private theorem sumConst24 (c : C) : sumOver permutations (fun _ => c) = 24*c := by
  letI : NatCast C := Lean.Grind.Semiring.natCast
  have gen {α : Type} (xs : List α) : sumOver xs (fun _ => c) = (xs.length:C)*c := by
    induction xs with
    | nil => simp [sumOver]; grind
    | cons a xs ih =>
      change c + sumOver xs (fun _ => c) = _
      rw [ih,List.length_cons,Lean.Grind.Semiring.natCast_succ]; grind
  have h := gen permutations
  rw [complete_basis_counts.2.2.1] at h
  exact h.trans (congrArg (fun a : C => a*c) (Lean.Grind.Semiring.natCast_eq_ofNat 24))
section Complex
open ComplexScalar
private theorem starSum {α : Type} (xs : List α) (f : α → ComplexScalar R) :
    ComplexScalar.star (sumOver xs f) = sumOver xs (fun x => ComplexScalar.star (f x)) := by
  induction xs with
  | nil => exact ComplexScalar.star_ofReal (0:R)
  | cons a xs ih =>
    change ComplexScalar.star (f a + sumOver xs f) = ComplexScalar.star (f a) + _
    rw [ComplexScalar.star_add,ih]; rfl
theorem starMinor (A : S → Fin 7 → ComplexScalar R) (r : Fin 4 → S) (w : Wedge7) :
    ComplexScalar.star (minor4 A r w) = minor4 (fun s i => ComplexScalar.star (A s i)) r w := by
  unfold minor4
  rw [starSum]
  apply sumOverCongr; intro p
  split
  · have neg (z : ComplexScalar R) : ComplexScalar.star (-z) = -ComplexScalar.star z := by
      apply ComplexScalar.ext <;> simp <;> grind
    rw [neg]; simp only [ComplexScalar.star_mul]
  · simp only [ComplexScalar.star_mul]
end Complex
private theorem sumPerm {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → C) :
    sumOver xs f = sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
private def fourList {α : Type} (u : Four α) := [u.1.1,u.1.2,u.2.1,u.2.2]
private def listProduct : List C → C
  | [] => 1
  | x :: xs => x * listProduct xs
private theorem prodPerm {xs ys : List C} (h : xs.Perm ys) : listProduct xs = listProduct ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [listProduct,ih]
  | swap => simp only [listProduct]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
private def identity4 : Permutation := ((0,1),(2,3))
set_option maxRecDepth 10000 in
private theorem reorderTable : permutations.all (fun p =>
    decide ((fourList p).Perm (fourList identity4)) &&
    decide ((permutations.map (fun q => GenericExteriorKernel.reorder q p)).Perm permutations) &&
    permutations.all (fun q => oddPermutation (GenericExteriorKernel.reorder q p) ==
      (oddPermutation q ^^ oddPermutation p)) &&
    permutations.any (fun q => GenericExteriorKernel.reorder p q == identity4 &&
      GenericExteriorKernel.reorder q p == identity4)) = true := by decide
private theorem reorderFacts (p : Permutation) (hp : p∈permutations) :
    (fourList p).Perm (fourList identity4) ∧
    (permutations.map (fun q => GenericExteriorKernel.reorder q p)).Perm permutations ∧
    (∀ q∈permutations, oddPermutation (GenericExteriorKernel.reorder q p) =
      (oddPermutation q ^^ oddPermutation p)) ∧
    ∃ q∈permutations, GenericExteriorKernel.reorder p q = identity4 ∧
      GenericExteriorKernel.reorder q p = identity4 := by
  have h := List.all_eq_true.mp reorderTable p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
private theorem reorderComposition {α : Type} (u : Four α) (p q : Permutation) :
    GenericExteriorKernel.reorder (GenericExteriorKernel.reorder u p) q =
      GenericExteriorKernel.reorder u (GenericExteriorKernel.reorder p q) := by
  change ((position (GenericExteriorKernel.reorder u p) _,position (GenericExteriorKernel.reorder u p) _),
    (position (GenericExteriorKernel.reorder u p) _,position (GenericExteriorKernel.reorder u p) _)) = _
  simp only [GenericExteriorKernel.position_reorder]; rfl
private theorem columnsReorder (w : Wedge7) (q p : Permutation) :
    columns w (GenericExteriorKernel.reorder q p) = GenericExteriorKernel.reorder (columns w q) p := by
  have each (j : Fin 4) : position (columns w q) j = sourceSite w (position q j) := by
    have options : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by revert j; decide
    rcases options with rfl|rfl|rfl|rfl <;> rfl
  simp only [GenericExteriorKernel.reorder,columns] at each ⊢
  simp only [each]
private theorem tensorReorder (A : S → Fin 7 → C) (r : Four S) (s : Four (Fin 7))
    (p : Permutation) (hp : p∈permutations) :
    tensorFour A (GenericExteriorKernel.reorder r p) (GenericExteriorKernel.reorder s p) =
      tensorFour A r s := by
  have e := prodPerm ((reorderFacts p hp).1.map (fun j => A (position r j) (position s j)))
  simp only [fourList,identity4,List.map_cons,List.map_nil,listProduct,Lean.Grind.Semiring.mul_one] at e
  dsimp only [tensorFour,tensor,GenericExteriorKernel.reorder]
  change _ = (A (position r 0) (position s 0) * A (position r 1) (position s 1)) *
    (A (position r 2) (position s 2) * A (position r 3) (position s 3))
  simp only [Lean.Grind.Semiring.mul_assoc] at e ⊢
  exact e
theorem minorReorder (A : S → Fin 7 → C) (r : Four S) (w : Wedge7)
    (p : Permutation) (hp : p∈permutations) :
    minor4 A (position (GenericExteriorKernel.reorder r p)) w =
      sg C p * minor4 A (position r) w := by
  simp only [minorTensor]
  let f q := sg C q * tensorFour A (GenericExteriorKernel.reorder r p) (columns w q)
  have reindex := sumPerm (reorderFacts p hp).2.1 f
  change sumOver permutations f = _
  rw [← reindex,sumOverMulLeft]
  simp only [sumOver,List.map_map,Function.comp_def]
  apply congrArg List.sum; apply List.map_congr_left; intro q hq
  dsimp only [f]
  rw [columnsReorder,tensorReorder A r (columns w q) p hp]
  unfold sg
  rw [(reorderFacts p hp).2.2.1 q hq]
  cases oddPermutation p <;> cases oddPermutation q <;> simp <;> grind
def increasing {S : Type} (key : S → Nat) (r : Four S) : Bool :=
  decide (key r.1.1 < key r.1.2 ∧ key r.1.2 < key r.2.1 ∧ key r.2.1 < key r.2.2)
def apart {S : Type} (k : S → Nat) (r : Four S) : Prop :=
  k r.1.1 ≠ k r.1.2 ∧ k r.1.1 ≠ k r.2.1 ∧ k r.1.1 ≠ k r.2.2 ∧
  k r.1.2 ≠ k r.2.1 ∧ k r.1.2 ≠ k r.2.2 ∧ k r.2.1 ≠ k r.2.2
private theorem sortedExists (key : S → Nat) (r : Four S) (hw : apart key r) :
    ∃ p∈permutations, increasing key (GenericExteriorKernel.reorder r p) = true := by
  let a := key r.1.1
  let b := key r.1.2
  let c := key r.2.1
  let d := key r.2.2
  change a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d at hw
  by_cases h10 : b < a
  · by_cases h20 : c < b
    · by_cases h30 : d < c
      · exact ⟨((3,2),(1,0)),by decide,decide_eq_true (show d< c ∧ c< b ∧ b< a by omega)⟩
      · by_cases h31 : d < b
        · exact ⟨((2,3),(1,0)),by decide,decide_eq_true (show c< d ∧ d< b ∧ b< a by omega)⟩
        · by_cases h32 : d < a
          · exact ⟨((2,1),(3,0)),by decide,decide_eq_true (show c< b ∧ b< d ∧ d< a by omega)⟩
          · exact ⟨((2,1),(0,3)),by decide,decide_eq_true (show c< b ∧ b< a ∧ a< d by omega)⟩
    · by_cases h21 : c < a
      · by_cases h30 : d < b
        · exact ⟨((3,1),(2,0)),by decide,decide_eq_true (show d< b ∧ b< c ∧ c< a by omega)⟩
        · by_cases h31 : d < c
          · exact ⟨((1,3),(2,0)),by decide,decide_eq_true (show b< d ∧ d< c ∧ c< a by omega)⟩
          · by_cases h32 : d < a
            · exact ⟨((1,2),(3,0)),by decide,decide_eq_true (show b< c ∧ c< d ∧ d< a by omega)⟩
            · exact ⟨((1,2),(0,3)),by decide,decide_eq_true (show b< c ∧ c< a ∧ a< d by omega)⟩
      · by_cases h30 : d < b
        · exact ⟨((3,1),(0,2)),by decide,decide_eq_true (show d< b ∧ b< a ∧ a< c by omega)⟩
        · by_cases h31 : d < a
          · exact ⟨((1,3),(0,2)),by decide,decide_eq_true (show b< d ∧ d< a ∧ a< c by omega)⟩
          · by_cases h32 : d < c
            · exact ⟨((1,0),(3,2)),by decide,decide_eq_true (show b< a ∧ a< d ∧ d< c by omega)⟩
            · exact ⟨((1,0),(2,3)),by decide,decide_eq_true (show b< a ∧ a< c ∧ c< d by omega)⟩
  · by_cases h20 : c < a
    · by_cases h30 : d < c
      · exact ⟨((3,2),(0,1)),by decide,decide_eq_true (show d< c ∧ c< a ∧ a< b by omega)⟩
      · by_cases h31 : d < a
        · exact ⟨((2,3),(0,1)),by decide,decide_eq_true (show c< d ∧ d< a ∧ a< b by omega)⟩
        · by_cases h32 : d < b
          · exact ⟨((2,0),(3,1)),by decide,decide_eq_true (show c< a ∧ a< d ∧ d< b by omega)⟩
          · exact ⟨((2,0),(1,3)),by decide,decide_eq_true (show c< a ∧ a< b ∧ b< d by omega)⟩
    · by_cases h21 : c < b
      · by_cases h30 : d < a
        · exact ⟨((3,0),(2,1)),by decide,decide_eq_true (show d< a ∧ a< c ∧ c< b by omega)⟩
        · by_cases h31 : d < c
          · exact ⟨((0,3),(2,1)),by decide,decide_eq_true (show a< d ∧ d< c ∧ c< b by omega)⟩
          · by_cases h32 : d < b
            · exact ⟨((0,2),(3,1)),by decide,decide_eq_true (show a< c ∧ c< d ∧ d< b by omega)⟩
            · exact ⟨((0,2),(1,3)),by decide,decide_eq_true (show a< c ∧ c< b ∧ b< d by omega)⟩
      · by_cases h30 : d < a
        · exact ⟨((3,0),(1,2)),by decide,decide_eq_true (show d< a ∧ a< b ∧ b< c by omega)⟩
        · by_cases h31 : d < b
          · exact ⟨((0,3),(1,2)),by decide,decide_eq_true (show a< d ∧ d< b ∧ b< c by omega)⟩
          · by_cases h32 : d < c
            · exact ⟨((0,1),(3,2)),by decide,decide_eq_true (show a< b ∧ b< d ∧ d< c by omega)⟩
            · exact ⟨((0,1),(2,3)),by decide,decide_eq_true (show a< b ∧ b< c ∧ c< d by omega)⟩
private theorem sortedReorderUnique (key : S → Nat) (r : Four S) (p : Permutation)
    (sorted : increasing key r = true) (newSorted : increasing key (GenericExteriorKernel.reorder r p) = true) :
    p = identity4 := by
  have bound : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  have order (i j : Fin 4) : key (position r i) < key (position r j) ↔ i< j := by
    have h := _root_.of_decide_eq_true sorted
    change key r.1.1 < key r.1.2 ∧ key r.1.2 < key r.2.1 ∧ key r.2.1 < key r.2.2 at h
    rcases bound i with rfl|rfl|rfl|rfl <;> rcases bound j with rfl|rfl|rfl|rfl <;>
      simp [position] <;> omega
  have h := _root_.of_decide_eq_true newSorted
  change key (position r p.1.1) < key (position r p.1.2) ∧ _ at h
  have h₁ := (order _ _).mp h.1
  have h₂ := (order p.1.2 p.2.1).mp h.2.1
  have h₃ := (order p.2.1 p.2.2).mp h.2.2
  have onlyOrder : ∀ a b c d : Fin 4, a< b → b< c → c< d → ((a,b),(c,d))=identity4 := by decide
  exact onlyOrder _ _ _ _ h₁ h₂ h₃
private theorem divisionTable : permutations.all (fun p => permutations.all (fun q =>
    permutations.any (fun t => GenericExteriorKernel.reorder p t == q))) = true := by decide
private theorem sortedIff (key : S → Nat) (r : Four S) (p : Permutation) (hp : p∈permutations)
    (hs : increasing key (GenericExteriorKernel.reorder r p) = true)
    (q : Permutation) (hq : q∈permutations) :
    increasing key (GenericExteriorKernel.reorder r q) = true ↔ p=q := by
  constructor
  · intro hq'
    obtain ⟨t,_,ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp divisionTable p hp) q hq)
    obtain rfl := (beq_iff_eq.mp ht).symm
    rw [←reorderComposition] at hq'
    have e := sortedReorderUnique key _ t hs hq'
    subst t; rfl
  · rintro rfl; exact hs
private theorem allRowsPerm [DecidableEq S] (sites : List S) (complete : ∀ s, s∈sites)
    (unique : sites.Nodup) (p : Permutation) (hp : p∈permutations) :
    ((fourIndices sites).map (fun r => GenericExteriorKernel.reorder r p)).Perm (fourIndices sites) := by
  have completeRows (r : Four S) : r∈fourIndices sites :=
    pairMember (pairMember (complete _) (complete _)) (pairMember (complete _) (complete _))
  have pairUnique := pairsNodup sites sites unique unique
  have rowsUnique : (fourIndices sites).Nodup := pairsNodup _ _ pairUnique pairUnique
  obtain ⟨t,_,pt,tp⟩ := (reorderFacts p hp).2.2.2
  have inj (a b : Four S) (e : GenericExteriorKernel.reorder a p = GenericExteriorKernel.reorder b p) : a=b := by
    have h := congrArg (fun u => GenericExteriorKernel.reorder u t) e
    rw [reorderComposition,reorderComposition,pt] at h; exact h
  have mapped : ((fourIndices sites).map (fun r => GenericExteriorKernel.reorder r p)).Nodup :=
    List.Pairwise.map (fun r => GenericExteriorKernel.reorder r p)
    (fun a b (ne : a≠b) h => ne (inj a b h)) rowsUnique
  apply List.perm_iff_count.mpr
  intro r
  have member : r ∈ (fourIndices sites).map (fun r => GenericExteriorKernel.reorder r p) := by
    refine List.mem_map.mpr ⟨GenericExteriorKernel.reorder r t,completeRows _,?_⟩
    rw [reorderComposition,tp]; rfl
  rw [mapped.count, rowsUnique.count]
  simp [member,completeRows]
private theorem sumZero {α : Type} (xs : List α) : sumOver xs (fun _ => (0:C)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change 0 + sumOver xs _ = 0; rw [ih]; grind
theorem orderedToSorted [DecidableEq S] (sites : List S) (complete : ∀ s, s∈sites)
    (unique : sites.Nodup) (key : S → Nat) (f : Four S → C)
    (symm : ∀ r p, p∈permutations → f (GenericExteriorKernel.reorder r p) = f r)
    (degenerate : ∀ r, ¬apart key r → f r = 0) :
    sumOver (fourIndices sites) f =
      24*sumOver ((fourIndices sites).filter (increasing key)) f := by
  let g (r : Four S) := if increasing key r then f r else 0
  have orbit (r : Four S) : sumOver permutations (fun p => g (GenericExteriorKernel.reorder r p)) = f r := by
    by_cases h : apart key r
    · obtain ⟨p,hp,hs⟩ := sortedExists key r h
      calc
        _ = sumOver permutations (fun q => if p=q then f r else 0) := by
          apply sumCongrMem; intro q hq
          simp only [g,sortedIff key r p hp hs q hq,symm r q hq]
        _ = _ := sumOnIndex permutations p (fun _ => f r) complete_basis_counts.2.2.2 hp
    · rw [degenerate r h]
      calc
        _ = sumOver permutations (fun _ => (0:C)) := by
          apply sumCongrMem; intro p hp; simp [g,symm r p hp,degenerate r h]
        _ = _ := sumZero _
  have filter (xs : List (Four S)) : sumOver xs g = sumOver (xs.filter (increasing key)) f := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      change g r + sumOver xs g = _
      rw [ih,List.filter_cons]
      cases h : increasing key r <;> simp [g,h,sumOver] <;> grind
  calc
    _ = sumOver (fourIndices sites) (fun r => sumOver permutations (fun p => g (GenericExteriorKernel.reorder r p))) :=
      sumOverCongr _ (fun r => (orbit r).symm)
    _ = sumOver permutations (fun _ => sumOver (fourIndices sites) g) := by
      rw [sumOverSwap]; apply sumCongrMem; intro p hp
      simpa only [sumOver,List.map_map,Function.comp_def] using sumPerm (allRowsPerm sites complete unique p hp) g
    _ = _ := by rw [sumConst24,filter]
private theorem oddStabilizer (key : S → Nat) (inj : ∀ a b, key a = key b → a=b)
    (r : Four S) (degenerate : ¬apart key r) :
    ∃ p∈permutations, oddPermutation p=true ∧ GenericExteriorKernel.reorder r p = r := by
  rcases r with ⟨⟨a,b⟩,c,d⟩
  by_cases e01 : a=b
  · subst b; exact ⟨((1,0),(2,3)),by decide,by decide,rfl⟩
  by_cases e02 : a=c
  · subst c; exact ⟨((2,1),(0,3)),by decide,by decide,rfl⟩
  by_cases e03 : a=d
  · subst d; exact ⟨((3,1),(2,0)),by decide,by decide,rfl⟩
  by_cases e12 : b=c
  · subst c; exact ⟨((0,2),(1,3)),by decide,by decide,rfl⟩
  by_cases e13 : b=d
  · subst d; exact ⟨((0,3),(2,1)),by decide,by decide,rfl⟩
  by_cases e23 : c=d
  · subst d; exact ⟨((0,1),(3,2)),by decide,by decide,rfl⟩
  exact False.elim (degenerate ⟨fun h => e01 (inj _ _ h),fun h => e02 (inj _ _ h),fun h => e03 (inj _ _ h),fun h => e12 (inj _ _ h),fun h => e13 (inj _ _ h),fun h => e23 (inj _ _ h)⟩)
theorem signedMinorSorted (sites : List S) [DecidableEq S] (complete : ∀ s, s∈sites)
    (unique : sites.Nodup) (key : S → Nat) (inj : ∀ a b, key a = key b → a=b)
    (noTwo : ∀ z : C, z = -z → z=0) (A B : S → Fin 7 → C) (w v : Wedge7) :
    sumOver (fourIndices sites) (fun r => minor4 A (position r) w * minor4 B (position r) v) =
    24*sumOver ((fourIndices sites).filter (increasing key))
      (fun r => minor4 A (position r) w * minor4 B (position r) v) := by
  apply orderedToSorted sites complete unique key
  · intro r p hp
    rw [minorReorder A r w p hp,minorReorder B r v p hp]
    unfold sg; cases oddPermutation p <;> simp <;> grind
  · intro r ht
    obtain ⟨p,hp,neg,fixed⟩ := oddStabilizer key inj r ht
    have eq := minorReorder A r w p hp
    rw [fixed] at eq
    simp only [sg,neg,ite_true] at eq
    have vanish : minor4 A (position r) w = 0 := noTwo _ (eq.trans (by grind))
    rw [vanish]; grind
section OrderedComplex
open ComplexScalar
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem complexNoTwo (z : ComplexScalar R) (e : z = -z) : z=0 := by
  have hr := congrArg ComplexScalar.re e
  have hi := congrArg ComplexScalar.im e
  change z.re = -z.re at hr
  change z.im = -z.im at hi
  apply ComplexScalar.ext
  · change z.re = 0; grind
  · change z.im = 0; grind
private theorem cancelComplex24 {x y : ComplexScalar R} (e : 24*x = 24*y) : x=y := by
  have r := congrArg ComplexScalar.re e
  have i := congrArg ComplexScalar.im e
  change (24:R)*x.re-0*x.im = 24*y.re-0*y.im at r
  change (24:R)*x.im+0*x.re = 24*y.im+0*y.re at i
  apply ComplexScalar.ext <;> grind
private def sourceFour (w : Wedge7) : Four (Fin 7) := ((w.i,w.j),(w.k,w.m))
private theorem columnPositions (w : Wedge7) (p : Permutation) :
    columns w p = GenericExteriorKernel.reorder (sourceFour w) p := rfl
theorem cauchyBinet [DecidableEq S] (sites : List S) (complete : ∀ s, s∈sites)
    (unique : sites.Nodup) (key : S → Nat) (inj : ∀ a b, key a = key b → a=b)
    (A B : S → Fin 7 → ComplexScalar R) (w v : Wedge7) :
    sumOver ((fourIndices sites).filter (increasing key))
      (fun r => ComplexScalar.star (minor4 A (position r) w) * minor4 B (position r) v) =
      minor4 (columnGram sites (fun s j => ComplexScalar.star (A s j)) B) (sourceSite w) v := by
  let L s j := ComplexScalar.star (A s j)
  let G := columnGram sites L B
  simp only [starMinor]
  apply cancelComplex24
  rw [← signedMinorSorted sites complete unique key inj complexNoTwo, orderedMinorGram]
  change _ = 24 * minor4 G (position (sourceFour w)) v
  rw [minorTensor, ←sumConst24]
  apply sumCongrMem; intro p hp
  let term q := (sg (ComplexScalar R) p * sg (ComplexScalar R) q) *
    tensorFour G (columns w p) (columns v q)
  have reindex := sumPerm (reorderFacts p hp).2.1 term
  change sumOver permutations term = _
  rw [←reindex]
  simp only [sumOver,List.map_map,Function.comp_def]
  apply congrArg List.sum; apply List.map_congr_left; intro q hq
  dsimp only [term]
  rw [columnsReorder,columnPositions w,tensorReorder G _ _ p hp]
  unfold sg
  rw [(reorderFacts p hp).2.2.1 q hq]
  cases oddPermutation p <;> cases oddPermutation q <;> simp <;> grind
end OrderedComplex
end RankSeven.ExteriorIsometry
end

section
namespace RankSeven.ExteriorCompressionEffect
open Lean.Grind Pauli Compression HyperplaneInduction
open ComplexScalar (star ofReal normSq)
open ExteriorCuts (Wedge7 wedges)
variable {R α β γ ι : Type} [Lean.Grind.CommRing R]
private def dagger (L : α → β → ComplexScalar R) (b : β) (a : α) : ComplexScalar R :=
  ComplexScalar.star (L a b)
private def realMatrix (K : α × α → R) (a b : α) : ComplexScalar R := ofReal (K (a,b))
private theorem starSum (xs : List α) (f : α → ComplexScalar R) :
    ComplexScalar.star (sumOver xs f) = sumOver xs (fun i => ComplexScalar.star (f i)) := by
  induction xs with
  | nil => exact ComplexScalar.star_ofReal (0 : R)
  | cons a xs ih =>
    change ComplexScalar.star (f a + sumOver xs f) = ComplexScalar.star (f a) + sumOver xs (fun i => ComplexScalar.star (f i))
    rw [ComplexScalar.star_add,ih]
private theorem daggerProduct (xs : List β) (A : α → β → ComplexScalar R) (B : β → γ → ComplexScalar R) :
    dagger (matMul xs A B) = matMul xs (dagger B) (dagger A) := by
  funext c a
  unfold dagger matMul
  rw [starSum]
  apply sumOverCongr
  intro b
  rw [ComplexScalar.star_mul, Lean.Grind.CommSemiring.mul_comm]
private theorem daggerTwice (A : α → β → ComplexScalar R) : dagger (dagger A) = A := by
  funext a b
  exact ComplexScalar.star_star _
private theorem daggerReal (K : α × α → R) (h : ∀ a b, K (a,b) = K (b,a)) :
    dagger (realMatrix K) = realMatrix K := by
  funext a b
  unfold dagger realMatrix
  rw [ComplexScalar.star_ofReal, h]
private def pullback (ambient : List α) (K : α × α → R) (L : α → ι → ComplexScalar R) :
    ι → ι → ComplexScalar R :=
  matMul ambient (dagger L) (matMul ambient (realMatrix K) L)
def normalizedMatrix (ambient : List α) (K : α × α → R) (L : α → ι → ComplexScalar R)
    (scale : R) (i j : ι) : ComplexScalar R := ofReal scale * pullback ambient K L i j
theorem normalizedMatrix_entry (ambient : List α) (K : α × α → R) (L : α → ι → ComplexScalar R)
    (scale : R) (i j : ι) :
    normalizedMatrix ambient K L scale i j = ofReal scale * sumOver ambient (fun a =>
      sumOver ambient (fun b => ComplexScalar.star (L a i) * ofReal (K (a,b)) * L b j)) := by
  unfold normalizedMatrix pullback matMul dagger realMatrix
  congr 1
  apply sumOverCongr
  intro a
  rw [sumOverMulLeft]
  apply sumOverCongr
  intro b
  grind
private theorem matrixHermitian (ambient : List α) (K : α × α → R) (symm : ∀ a b, K (a,b) = K (b,a))
    (L : α → ι → ComplexScalar R) (scale : R) (i j : ι) :
    normalizedMatrix ambient K L scale i j = ComplexScalar.star (normalizedMatrix ambient K L scale j i) := by
  have h : dagger (pullback ambient K L) = pullback ambient K L := by
    unfold pullback
    rw [daggerProduct, daggerProduct, daggerTwice, daggerReal K symm, matMulAssoc]
  unfold normalizedMatrix
  rw [ComplexScalar.star_mul, ComplexScalar.star_ofReal]
  exact congrArg (fun t => ofReal scale * t) (congrFun (congrFun h i) j).symm
def normalizedEntries (ambient : List α) (K : α × α → R) (symm : ∀ a b, K (a,b) = K (b,a))
    (L : α → ι → ComplexScalar R) (scale : R) : HermitianEntries ι R where
  realPart i j := (normalizedMatrix ambient K L scale i j).re
  imagPart i j := (normalizedMatrix ambient K L scale i j).im
  realSymmetric i j := by
    simpa only [ComplexScalar.re_star] using congrArg ComplexScalar.re (matrixHermitian ambient K symm L scale i j)
  imagSkew i j := congrArg ComplexScalar.im (matrixHermitian ambient K symm L scale i j)
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.ExteriorCompressionEffect
end
section
namespace RankSeven.PhysicalCompressionEffect
open Lean.Grind Pauli Compression HyperplaneInduction PhysicalWedges
open ExteriorCuts (Wedge7 wedges)
open ExteriorCompressionEffect (normalizedEntries)
open PhysicalChartRestriction (weight)
open PhysicalExteriorCompression (physicalKernel inverseWeight inverseWeight_mul_weight)
open PhysicalExteriorCompression (wedgeRows)
variable {R : Type} [Lean.Grind.CommRing R]
def OrthonormalFrame {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) : Prop :=
  ∀ i j, sumOver (qubitIndices n) (fun site => ComplexScalar.star (A site i) * A site j) =
    if i=j then 1 else 0
def physicalEntries (half : R) (halfUnit : 2*half = 1) (k : Nat)
    (A : Basis (k+3) → Fin 7 → ComplexScalar R) : HermitianEntries Wedge7 R :=
  normalizedEntries (coords (k+3)) (physicalKernel half)
    (PhysicalExteriorPositivity.physicalKernel_symmetric half halfUnit)
    (fun a w => minor4 A (wedgeRows a) w) (inverseWeight R k)
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.PhysicalCompressionEffect
end

section
namespace RankSeven.RectangularPairedReduction
open Lean.Grind Pauli PhysicalPairedReduction ComplexPauliMoment
open ComplexScalar (star ofReal imaginaryUnit)
variable {R α β ι : Type} [Lean.Grind.CommRing R]
def coefficients (source : List ι) (U : α → ι → ComplexScalar R)
    (M : ι → ι → ComplexScalar R) (V : β → ι → ComplexScalar R) : α → β → ComplexScalar R :=
  matMul source (matMul source U M) (transpose V)
def scaleMatrix (c : ComplexScalar R) (A : α → β → ComplexScalar R) : α → β → ComplexScalar R :=
  fun i j => c * A i j
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
theorem coefficientsDiagonal [DecidableEq ι] (source : List ι) (nd : source.Nodup)
    (complete : ∀ i, i ∈ source) (U : α → ι → ComplexScalar R)
    (V : β → ι → ComplexScalar R) (h : ι → R) (a : α) (b : β) :
    coefficients source U (diagonal h) V a b =
      sumOver source (fun i => ofReal (h i) * U a i * V b i) := by
  unfold coefficients
  rw [matMulAssoc]
  unfold matMul
  apply sumOverCongr
  intro i
  change U a i * matMul source (diagonal h) (transpose V) i b = _
  rw [diagonalAction source nd h _ i b (complete i)]
  unfold transpose
  grind
def rankSevenCoefficients {m n : Nat} (U : Basis m → Fin 7 → ComplexScalar R)
    (V : Basis n → Fin 7 → ComplexScalar R) (h : Fin 7 → R) : Basis m → Basis n → ComplexScalar R :=
  fun a b => sumOver (List.finRange 7) (fun i => ofReal (h i) * U a i * V b i)
theorem rankSevenCoefficients_eq {m n : Nat} (U : Basis m → Fin 7 → ComplexScalar R)
    (V : Basis n → Fin 7 → ComplexScalar R) (h : Fin 7 → R) :
    coefficients (List.finRange 7) U (diagonal h) V = rankSevenCoefficients U V h := by
  funext a b
  exact coefficientsDiagonal _ (by decide) (fun _ => by simp) U V h a b
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.RectangularPairedReduction
end
section
namespace RankSeven.FourCopySectors
open Lean.Grind Pauli ExteriorPauliBase GenericExteriorKernel
abbrev Perm := ExteriorPauliBase.Permutation
def ident : Perm := ((0,1),(2,3))
def transposition : Perm := ((1,0),(2,3))
def inverse (p : Perm) : Perm :=
  let find (j : Fin 4) : Fin 4 := if p.1.1=j then 0 else if p.1.2=j then 1 else if p.2.1=j then 2 else 3
  ((find 0,find 1),(find 2,find 3))
def klein (p : Perm) : Bool :=
  p == ident || p == ((1,0),(3,2)) || p == ((2,3),(0,1)) || p == ((3,2),(1,0))
inductive Sector where
  | symmetric | antisymmetric | mixedEven | mixedOdd
  deriving DecidableEq, Repr
def sectors : List Sector := [.symmetric,.antisymmetric,.mixedEven,.mixedOdd]
private def halfMixed (p : Perm) : Int :=
  if klein p then 2 else if oddPermutation p then 0 else -1
def coefficient (s : Sector) (p : Perm) : Int :=
  match s with
  | .symmetric => 1
  | .antisymmetric => if oddPermutation p then -1 else 1
  | .mixedEven => halfMixed p + halfMixed (reorder p transposition)
  | .mixedOdd => halfMixed p - halfMixed (reorder p transposition)
def convolution (f g : Perm → Int) (t : Perm) : Int :=
  sumOver permutations (fun p => f p * g (reorder (inverse p) t))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem coefficientTable : sectors.all (fun s =>
    permutations.all (fun p => coefficient s (inverse p) == coefficient s p) &&
    sectors.all (fun t => permutations.all (fun p =>
      convolution (coefficient s) (coefficient t) p == if s=t then 24*coefficient s p else 0))) = true := by
  decide
theorem memSector (s : Sector) : s∈sectors := by cases s <;> decide
theorem selfAdjointCoefficient (s : Sector) (p : Perm) (hp : p∈permutations) :
    coefficient s (inverse p) = coefficient s p :=
  beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp coefficientTable s (memSector s))).1 p hp)
theorem projectorProduct (s t : Sector) (p : Perm) (hp : p∈permutations) :
    convolution (coefficient s) (coefficient t) p =
      if s=t then 24*coefficient s p else 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp coefficientTable s (memSector s))).2 t (memSector t)) p hp)
def conjugate (h p : Perm) : Perm := reorder (inverse h) (reorder p h)
private def mapFour {α β : Type} (f : α → β) (u : Four α) : Four β :=
  ((f u.1.1,f u.1.2),(f u.2.1,f u.2.2))
private theorem reorderMap {α β : Type} (f : α → β) (u : Four α) (p : Perm) :
    mapFour f (reorder u p) = reorder (mapFour f u) p := by
  have e (i : Fin 4) : position (mapFour f u) i = f (position u i) := by
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by revert i; decide
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  simp only [mapFour,reorder] at e ⊢
  simp only [e]
private theorem bitsLeft (p : Perm) (kp : klein p = true) (hp : p∈permutations)
    (u v : Four Bool) : allowedBit (reorder u p) v = allowedBit u v := by
  have h : permutations.all (fun p => !klein p ||
      decide (∀ a b c d e f g h : Bool, allowedBit (reorder ((a,b),(c,d)) p) ((e,f),(g,h)) =
        allowedBit ((a,b),(c,d)) ((e,f),(g,h)))) = true := by decide
  have q := List.all_eq_true.mp h p hp
  simp only [kp,Bool.not_true,Bool.false_or,decide_eq_true_eq] at q
  exact q _ _ _ _ _ _ _ _
theorem kleinTwirl (n : Nat) (p : Perm) (hp : p∈permutations) (kp : klein p=true)
    (u v : Four (Basis n)) :
    allowedTwirlEntry n (reorder u p) v = allowedTwirlEntry n u v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (allowedBit (mapFour Prod.fst (reorder u p)) (firstBits v) &&
      allowedTwirlEntry n (mapFour Prod.snd (reorder u p)) (remainingBits v)) = _
    have h₁ := reorderMap (α:=Bool × Basis n) Prod.fst u p
    have h₂ := reorderMap (α:=Bool × Basis n) Prod.snd u p
    have e₁ := (congrArg (fun x => allowedBit x (firstBits v)) h₁).trans
      (bitsLeft p kp hp (firstBits u) (firstBits v))
    have e₂ := (congrArg (fun x => allowedTwirlEntry n x (remainingBits v)) h₂).trans
      (ih (remainingBits u) (remainingBits v))
    exact (congrArg (fun x => x && allowedTwirlEntry n (mapFour Prod.snd (reorder u p)) (remainingBits v)) e₁).trans
      (congrArg (fun x => allowedBit (firstBits u) (firstBits v) && x) e₂)
section Algebra
variable {C α : Type} [Lean.Grind.CommRing C]
local instance : IntCast C := Lean.Grind.Ring.intCast
private theorem sumMem {T : Type} (xs : List T) {f g : T → C}
    (h : ∀ x∈xs, f x=g x) : sumOver xs f = sumOver xs g :=
  congrArg List.sum (List.map_congr_left h)
private theorem sumPerm {T : Type} {xs ys : List T} (h : xs.Perm ys) (f : T → C) :
    sumOver xs f = sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind
  | trans _ _ e₁ e₂ => exact e₁.trans e₂
private theorem sumCast {T : Type} (xs : List T) (f : T → Int) :
    Int.cast (R:=C) (sumOver xs f) = sumOver xs (fun x => Int.cast (R:=C) (f x)) := by
  induction xs with
  | nil => exact Lean.Grind.Ring.intCast_ofNat 0
  | cons x xs ih =>
    change Int.cast (R:=C) (f x + sumOver xs f) = Int.cast (f x) + _
    rw [Lean.Grind.Ring.intCast_add,ih]; rfl
private theorem compReorder {T : Type} (u : Four T) (p q : Perm) :
    reorder (reorder u p) q = reorder u (reorder p q) := by
  change ((position (reorder u p) _,position (reorder u p) _),
    (position (reorder u p) _,position (reorder u p) _)) = _
  simp only [GenericExteriorKernel.position_reorder]; rfl
set_option maxRecDepth 10000 in
private theorem translateTable : permutations.all (fun p =>
    decide ((permutations.map (reorder (inverse p))).Perm permutations) &&
    permutations.all (fun q => reorder p (reorder (inverse p) q) == q) &&
    decide ((permutations.map (conjugate p)).Perm permutations) &&
    decide (inverse p∈permutations) && decide (reorder p (inverse p) = ident) &&
    decide (reorder (inverse p) p = ident)) = true := by decide
private theorem translations (p : Perm) (hp : p∈permutations) :
    (permutations.map (reorder (inverse p))).Perm permutations ∧
    (∀ q∈permutations, reorder p (reorder (inverse p) q) = q) ∧
    (permutations.map (conjugate p)).Perm permutations ∧ inverse p∈permutations ∧
    reorder p (inverse p)=ident ∧ reorder (inverse p) p=ident := by
  have h := List.all_eq_true.mp translateTable p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
def act (c : Perm → Int) (f : Four α → C) (u : Four α) : C :=
  sumOver permutations (fun p => Int.cast (c p) * f (reorder u p))
theorem actConvolution (c d : Perm → Int) (f : Four α → C) (u : Four α) :
    act c (act d f) u = act (convolution c d) f u := by
  unfold act
  have row (p : Perm) (hp : p∈permutations) :
      Int.cast (R:=C) (c p) * sumOver permutations (fun q => Int.cast (d q) * f (reorder (reorder u p) q)) =
      sumOver permutations (fun t => (Int.cast (R:=C) (c p*d (reorder (inverse p) t))) * f (reorder u t)) := by
    rw [sumOverMulLeft]
    let g q := Int.cast (R:=C) (c p) * (Int.cast (d q) * f (reorder u (reorder p q)))
    change sumOver permutations (fun q => _ * (_ * f (reorder (reorder u p) q))) = _
    simp only [compReorder]
    change sumOver permutations g = _
    rw [←sumPerm (translations p hp).1 g]
    simp only [sumOver,List.map_map,Function.comp_def]
    apply congrArg List.sum; apply List.map_congr_left; intro t ht
    dsimp only [g]; rw [(translations p hp).2.1 t ht,Lean.Grind.Ring.intCast_mul]; grind
  rw [sumMem permutations row,sumOverSwap]
  apply sumOverCongr; intro t
  unfold convolution
  rw [sumCast,sumOverMulRight]
theorem actProduct (s t : Sector) (f : Four α → C) (u : Four α) :
    act (coefficient s) (act (coefficient t) f) u =
      if s=t then 24 * act (coefficient s) f u else 0 := by
  rw [actConvolution]; unfold act
  have e := sumMem (C:=C) permutations (f:=fun p => Int.cast (convolution (coefficient s) (coefficient t) p) * f (reorder u p))
    (g:=fun p => (if s=t then Int.cast (24*coefficient s p) else 0)*f (reorder u p))
    (fun p hp => by rw [projectorProduct s t p hp]; split <;> grind)
  rw [e]; split
  next _ => rw [sumOverMulLeft]; apply sumOverCongr; intro p; simp only [Lean.Grind.Ring.intCast_mul]; grind
  next _ =>
    simp only [Lean.Grind.Semiring.zero_mul]
    have z {T : Type} (xs : List T) : sumOver xs (fun _ => (0:C))=0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => change 0+sumOver xs _=0; rw [ih]; grind
    exact z _
end Algebra
section Trace
variable {C α β γ : Type} [Lean.Grind.CommRing C]
def Equivariant (K : Four α → Four β → C) : Prop :=
  ∀ p∈permutations, ∀ x y, K (reorder x p) (reorder y p) = K x y
def KleinFixed (K : Four α → Four β → C) : Prop :=
  ∀ p∈permutations, klein p=true → ∀ x y, K (reorder x p) y = K x y
def PermutedList (xs : List (Four α)) : Prop :=
  ∀ p∈permutations, (xs.map (fun r => reorder r p)).Perm xs
theorem fullPermuted [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀ x, x∈xs) :
    PermutedList (fourIndices xs) := by
  intro p hp
  have complete (r : Four α) : r∈fourIndices xs :=
    HyperplaneInduction.pairMember (HyperplaneInduction.pairMember (full _) (full _))
      (HyperplaneInduction.pairMember (full _) (full _))
  have two := HyperplaneInduction.pairsNodup xs xs nd nd
  have four : (fourIndices xs).Nodup := HyperplaneInduction.pairsNodup _ _ two two
  have inv := (translations p hp).2.2.2.2
  have inj (a b : Four α) (e : reorder a p = reorder b p) : a=b := by
    have h := congrArg (fun u => reorder u (inverse p)) e
    rw [compReorder,compReorder,inv.1] at h; exact h
  have mapNd : ((fourIndices xs).map (fun r => reorder r p)).Nodup :=
    List.Pairwise.map _ (fun a b (ne : a≠b) e => ne (inj a b e)) four
  apply List.perm_iff_count.mpr; intro r
  have present : r∈(fourIndices xs).map (fun r => reorder r p) := by
    refine List.mem_map.mpr ⟨reorder r (inverse p),complete _,?_⟩
    rw [compReorder,inv.2]; rfl
  rw [mapNd.count, four.count]; simp [present,complete]
private theorem changeVariables (xs : List (Four α)) (hx : PermutedList xs)
    (p : Perm) (hp : p∈permutations) (f : Four α → C) :
    sumOver xs (fun r => f (reorder r p)) = sumOver xs f := by
  simpa only [sumOver,List.map_map,Function.comp_def] using sumPerm (hx p hp) f
def rawBlock (s : Sector) (K : Four α → Four β → C) (x : Four α) (y : Four β) : C :=
  act (coefficient s) (fun r => K r y) x
end Trace
section PhysicalTrace
variable {C R α β γ δ : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
local instance : IntCast C := Lean.Grind.Ring.intCast
private def factors {S : Type} (u : Four S) := [u.1.1,u.1.2,u.2.1,u.2.2]
private def product : List C → C
  | [] => 1
  | c::cs => c * product cs
private theorem productPerm {xs ys : List C} (h : xs.Perm ys) : product xs=product ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [product,ih]
  | swap => simp only [product]; grind
  | trans _ _ e₁ e₂ => exact e₁.trans e₂
theorem tensorEquivariant (H : α → β → C) : Equivariant (tensorFour H) := by
  intro p hp u v
  have table : permutations.all (fun q => decide ((factors q).Perm (factors ident))) = true := by decide
  have e := productPerm ((_root_.of_decide_eq_true (List.all_eq_true.mp table p hp)).map
    (fun j => H (position u j) (position v j)))
  simp only [factors,ident,List.map_cons,List.map_nil,product,Lean.Grind.Semiring.mul_one] at e
  dsimp only [tensorFour,tensor,reorder]
  change _ = (H (position u 0) (position v 0) * H (position u 1) (position v 1)) *
    (H (position u 2) (position v 2) * H (position u 3) (position v 3))
  simp only [Lean.Grind.Semiring.mul_assoc] at e ⊢
  exact e
theorem mulEquivariant (xs : List (Four β)) (hx : PermutedList xs)
    (A : Four α → Four β → C) (B : Four β → Four γ → C)
    (a : Equivariant A) (b : Equivariant B) : Equivariant (matMul xs A B) := by
  intro p hp x y
  unfold matMul
  rw [←changeVariables xs hx p hp (fun z => A (reorder x p) z * B z (reorder y p))]
  exact sumOverCongr xs (fun z => by rw [a p hp,b p hp])
theorem mulFixedLeft (xs : List (Four β)) (A : Four α → Four β → C) (B : Four β → Four γ → C)
    (a : KleinFixed A) : KleinFixed (matMul xs A B) := by
  intro p hp k x y
  unfold matMul
  exact sumOverCongr xs (fun z => by rw [a p hp k])
theorem mulFixedRight (xs : List (Four β)) (hx : PermutedList xs)
    (A : Four α → Four β → C) (B : Four β → Four γ → C)
    (a : Equivariant A) (b : KleinFixed B) : KleinFixed (matMul xs A B) := by
  intro p hp k x y
  unfold matMul
  rw [←changeVariables xs hx p hp (fun z => A (reorder x p) z * B z y)]
  exact sumOverCongr xs (fun z => by rw [a p hp,b p hp k])
theorem blockLeft (xs : List (Four β)) (s : Sector)
    (A : Four α → Four β → C) (B : Four β → Four γ → C) :
    rawBlock s (matMul xs A B) = matMul xs (rawBlock s A) B := by
  funext x y
  unfold rawBlock act matMul
  simp only [sumOverMulLeft,sumOverMulRight]
  rw [sumOverSwap]; apply sumOverCongr; intro z
  apply sumOverCongr; intro p; grind
theorem blockRight (xs : List (Four β)) (hx : PermutedList xs) (s : Sector)
    (A : Four α → Four β → C) (B : Four β → Four γ → C) (a : Equivariant A) :
    rawBlock s (matMul xs A B) = matMul xs A (rawBlock s B) := by
  funext x y
  unfold rawBlock act matMul
  simp only [sumOverMulLeft]
  rw [sumOverSwap xs permutations]
  apply sumMem; intro p hp
  rw [←changeVariables xs hx p hp (fun z => Int.cast (R:=C) (coefficient s p) * (A (reorder x p) z * B z y))]
  apply sumOverCongr; intro z
  rw [a p hp]; grind
theorem frameStructure {n : Nat} (U : Basis n → α → ComplexScalar R) :
    Equivariant (PhysicalPairedReduction.frameTwirl U) ∧ KleinFixed (PhysicalPairedReduction.frameTwirl U) := by
  let xs := fourIndices (qubitIndices n)
  let L := transpose (tensorFour (ComplexPauliMoment.conjugate U))
  let P := @unnormalizedTwirl (ComplexScalar R) _ n ComplexScalar.imaginaryUnit
  let B := tensorFour U
  letI : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
  have hx : PermutedList xs := fullPermuted (qubitIndices n) (HyperplaneIncidence.normalsNodup n) qubitIndicesComplete
  have left : Equivariant L := fun p hp x y => tensorEquivariant _ p hp y x
  have mid : Equivariant P := by
    intro p hp x y
    unfold P unnormalizedTwirl
    apply sumOverCongr; intro w
    exact tensorEquivariant _ p hp x y
  have fixed : KleinFixed P := by
    intro p hp k x y
    unfold P
    rw [unnormalizedTwirlEntry _ ComplexScalar.imaginaryUnit_fourth,
      unnormalizedTwirlEntry _ ComplexScalar.imaginaryUnit_fourth, kleinTwirl n p hp k]
  exact ⟨mulEquivariant xs hx _ B (mulEquivariant xs hx L P left mid) (tensorEquivariant _),
    mulFixedLeft xs _ B (mulFixedRight xs hx L P left fixed)⟩
end PhysicalTrace
section Normalized
variable {R α : Type} [Lean.Grind.CommRing R]
end Normalized
end RankSeven.FourCopySectors
end
section
namespace RankSeven.FrameExteriorSector
open Lean.Grind Pauli HyperplaneInduction ExteriorCuts ExteriorPauliBase PhysicalWedges
open GenericExteriorKernel (position reorder signed wordMinor exteriorKernel)
open ComplexScalar (star ofReal imaginaryUnit)
open PhysicalExteriorCompression (wedgeRows inverseWeight)
open PhysicalCompressionEffect (physicalEntries)
variable {C R α β : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
private abbrev Pair := Fin 4 × Fin 4
private def factors (p : Permutation) : List Pair := [(0,p.1.1),(1,p.1.2),(2,p.2.1),(3,p.2.2)]
private def insert (i : Pair) : List Pair → List Pair
  | [] => [i]
  | a :: as => if i.1 ≤ a.1 then i :: a :: as else a :: insert i as
private def ordered (xs : List Pair) : List Pair := xs.foldr insert []
private def monomial (M : Fin 4 → Fin 4 → C) : List Pair → C
  | [] => 1
  | (i,j) :: xs => M i j * monomial M xs
private theorem insertValue (M : Fin 4 → Fin 4 → C) (i : Pair) (xs : List Pair) :
    monomial M (insert i xs) = M i.1 i.2 * monomial M xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [insert]; split <;> simp only [monomial, ih] <;> grind
private theorem orderedValue (M : Fin 4 → Fin 4 → C) (xs : List Pair) :
    monomial M (ordered xs) = monomial M xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change monomial M (insert a (ordered xs)) = _
    rw [insertValue, ih]; rfl
private theorem transposeTable :
    (permutations.map (fun p => (oddPermutation p, ordered ((factors p).map Prod.swap)))).Perm
      (permutations.map (fun p => (oddPermutation p, factors p))) := by decide
private theorem sumPerm {xs ys : List α} (h : xs.Perm ys) (f : α → C) :
    sumOver xs f = sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind
  | trans _ _ a b => exact a.trans b
private def detFour (M : Fin 4 → Fin 4 → C) :=
  sumOver permutations fun p => signed (oddPermutation p) (monomial M (factors p))
private theorem detTranspose (M : Fin 4 → Fin 4 → C) :
    detFour (fun i j => M j i) = detFour M := by
  let eval (t : Bool × List Pair) := signed t.1 (monomial M t.2)
  have h := sumPerm transposeTable eval
  simpa only [detFour,sumOver,List.map_map,Function.comp_def,eval,orderedValue,
    factors,List.map_cons,List.map_nil,monomial,Prod.swap] using h
private theorem minorDet (A : α → Fin 7 → C) (r : Fin 4 → α) (v : Wedge7) :
    minor4 A r v = detFour (fun i j => A (r i) (sourceSite v j)) := by
  apply sumOverCongr
  intro p
  unfold signed
  simp only [monomial,factors]
  split <;> grind
private theorem wordDet {n : Nat} (i : C) (p : Word n) (r s : Four (Basis n)) :
    wordMinor i p r s = detFour (fun a b => wordEntry i p (position r a) (position s b)) := by
  apply sumOverCongr
  intro p'
  unfold signed
  simp only [monomial,factors,tensorFour,tensor,reorder, show position r 0=r.1.1 from rfl,
    show position r 1=r.1.2 from rfl, show position r 2=r.2.1 from rfl, show position r 3=r.2.2 from rfl]
  split <;> grind
private local instance {n : Nat} (r : Four (Basis n)) : Decidable (PlaneOrientation.Increasing r) := by
  unfold PlaneOrientation.Increasing
  infer_instance
private theorem physicalList (n : Nat) :
    (coords n).map Subtype.val = (fourIndices (qubitIndices n)).filter
      (ExteriorIsometry.increasing (PlaneOrientation.label n)) := by
  unfold coords
  rw [List.map_filterMap, ←List.filterMap_eq_filter]
  apply congrArg (fun f => (fourIndices (qubitIndices n)).filterMap f)
  funext r
  change Option.map Subtype.val (if h : PlaneOrientation.Increasing r then some ⟨r,h⟩ else none) =
    Option.guard (ExteriorIsometry.increasing (PlaneOrientation.label n)) r
  change _ = (if decide (PlaneOrientation.Increasing r) then some r else none)
  by_cases h : PlaneOrientation.Increasing r <;> simp [h]
section Ordered
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem physicalCauchyBinet {n : Nat} (A B : Basis n → Fin 7 → ComplexScalar R) (u v : Wedge7) :
    minor4 (ExteriorIsometry.columnGram (qubitIndices n) (fun s j => ComplexScalar.star (A s j)) B) (sourceSite u) v =
      sumOver (coords n) (fun r => ComplexScalar.star (minor4 A (wedgeRows r) u) * minor4 B (wedgeRows r) v) := by
  classical
  have cb := ExteriorIsometry.cauchyBinet (qubitIndices n) qubitIndicesComplete
    (HyperplaneIncidence.normalsNodup n) (PlaneOrientation.label n)
    (PlaneOrientation.labelInjective n) A B u v
  rw [←physicalList] at cb
  simp only [sumOver,List.map_map,Function.comp_def] at cb
  exact cb.symm
private def firstFour : Wedge7 := ⟨0,1,2,3,by decide,by decide,by decide⟩
private def fourIndex (j : Fin 7) : Fin 4 := Fin.ofNat 4 j.val
private theorem firstFourIndex : ∀ j : Fin 4, fourIndex (sourceSite firstFour j) = j := by decide
theorem minorWordImage {n : Nat} (p : Word n) (A : Basis n → Fin 7 → ComplexScalar R)
    (r : Coordinate n) (v : Wedge7) :
    minor4 (matMul (qubitIndices n) (wordEntry imaginaryUnit p) A) (wedgeRows r) v =
      sumOver (coords n) (fun s => wordMinor imaginaryUnit p r.val s.val *
        minor4 A (wedgeRows s) v) := by
  let P := wordEntry (imaginaryUnit (R := R)) p
  let B s j := ComplexScalar.star (P (wedgeRows r (fourIndex j)) s)
  have gram (j : Fin 4) (t : Fin 7) :
      ExteriorIsometry.columnGram (qubitIndices n) (fun s k => ComplexScalar.star (B s k)) A (sourceSite firstFour j) t =
        matMul (qubitIndices n) P A (wedgeRows r j) t := by
    simp only [ExteriorIsometry.columnGram,B,ComplexScalar.star_star,firstFourIndex,matMul]
  have left := physicalCauchyBinet B A firstFour v
  rw [minorDet] at left
  simp only [gram] at left
  rw [minorDet]
  refine left.trans (sumOverCongr _ (fun s => ?_))
  rw [ExteriorIsometry.starMinor, minorDet, wordDet]
  simp only [B,ComplexScalar.star_star,firstFourIndex,wedgeRows]
  rw [detTranspose]
def framedWord {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) :
    Fin 7 → Fin 7 → ComplexScalar R :=
  matMul (qubitIndices n) (transpose (fun s j => ComplexScalar.star (A s j)))
    (matMul (qubitIndices n) (wordEntry imaginaryUnit p) A)
theorem framedWordMinor {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) (u v : Wedge7) :
    minor4 (framedWord A p) (sourceSite u) v =
      sumOver (coords n) (fun r => sumOver (coords n) (fun s =>
        ComplexScalar.star (minor4 A (wedgeRows r) u) * wordMinor imaginaryUnit p r.val s.val *
        minor4 A (wedgeRows s) v)) := by
  change minor4 (ExteriorIsometry.columnGram (qubitIndices n) (fun s j => ComplexScalar.star (A s j))
    (matMul (qubitIndices n) (wordEntry imaginaryUnit p) A)) _ _ = _
  rw [physicalCauchyBinet]
  apply sumOverCongr
  intro r
  rw [minorWordImage, sumOverMulLeft]
  apply sumOverCongr
  intro s
  grind
theorem framedWordMinor_sum (half : R) {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (u v : Wedge7) :
    (ofReal half)^(n+n) * sumOver (words n) (fun p => minor4 (framedWord A p) (sourceSite u) v) =
      sumOver (coords n) (fun r => sumOver (coords n) (fun s =>
        ComplexScalar.star (minor4 A (wedgeRows r) u) * exteriorKernel imaginaryUnit (ofReal half) r.val s.val *
        minor4 A (wedgeRows s) v)) := by
  simp only [framedWordMinor,exteriorKernel,sumOverMulLeft,sumOverMulRight]
  rw [sumOverSwap (words n) (coords n)]
  apply sumOverCongr
  intro r
  rw [sumOverSwap (words n) (coords n)]
  apply sumOverCongr
  intro s
  apply sumOverCongr
  intro p
  grind
def frameTwirl (half : R) {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (x y : Four (Fin 7)) : ComplexScalar R :=
  let Q := fourIndices (qubitIndices n)
  (ofReal half)^(n+n) * matMul Q (matMul Q (transpose (tensorFour (fun s j => ComplexScalar.star (A s j))))
    (unnormalizedTwirl imaginaryUnit)) (tensorFour A) x y
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem frameTwirl_words (half : R) {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (x y : Four (Fin 7)) :
    frameTwirl half A x y =
      (ofReal half)^(n+n) * sumOver (words n) (fun p => tensorFour (framedWord A p) x y) := by
  let Q := fourIndices (qubitIndices n)
  let left := transpose (tensorFour (fun s j => ComplexScalar.star (A s j)))
  let right := tensorFour A
  have term (p : Word n) : tensorFour (framedWord A p) =
      matMul Q (matMul Q left (tensorFour (wordEntry imaginaryUnit p))) right := by
    unfold framedWord
    rw [fourMatMul, fourMatMul, fourTranspose, ←matMulAssoc]
  change _ * matMul Q (matMul Q left (unnormalizedTwirl imaginaryUnit)) right x y = _
  congr 1
  simp only [term, matMul,unnormalizedTwirl,sumOverMulRight,sumOverMulLeft]
  rw [sumOverSwap (words n) Q]
  apply sumOverCongr
  intro b
  rw [sumOverSwap (words n) Q]
def sourceTuple (w : Wedge7) : Four (Fin 7) := ((w.i,w.j),(w.k,w.m))
def exteriorSector (T : Four (Fin 7) → Four (Fin 7) → C) (u v : Wedge7) : C :=
  sumOver permutations (fun p => signed (oddPermutation p) (T (sourceTuple u) (reorder (sourceTuple v) p)))
theorem tensorExteriorSector (M : Fin 7 → Fin 7 → C) (u v : Wedge7) :
    exteriorSector (tensorFour M) u v = minor4 M (sourceSite u) v := by
  have one (p : Permutation) :
      tensorFour M (sourceTuple u) (reorder (sourceTuple v) p) =
        M (sourceSite u 0) (sourceSite v p.1.1) * M (sourceSite u 1) (sourceSite v p.1.2) *
        M (sourceSite u 2) (sourceSite v p.2.1) * M (sourceSite u 3) (sourceSite v p.2.2) := by
    unfold tensorFour tensor
    simp only [Lean.Grind.Semiring.mul_assoc]
    rfl
  apply sumOverCongr
  intro p
  rw [one]
  rfl
private theorem signSum (b : Bool) (xs : List α) (f : α → C) :
    signed b (sumOver xs f) = sumOver xs (fun i => signed b (f i)) := by
  induction xs with
  | nil => cases b <;> simp [signed,sumOver] <;> grind
  | cons a xs ih =>
    change signed b (f a + sumOver xs f) = signed b (f a) + sumOver xs (fun i => signed b (f i))
    rw [← ih]
    cases b <;> simp [signed] <;> grind
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem frameTwirl_exteriorSector (half : R) {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (u v : Wedge7) :
    exteriorSector (frameTwirl half A) u v =
      (ofReal half)^(n+n) * sumOver (words n) (fun p => minor4 (framedWord A p) (sourceSite u) v) := by
  simp only [exteriorSector,frameTwirl_words,←tensorExteriorSector, sumOverMulLeft,exteriorSector,signSum]
  rw [sumOverSwap permutations (words n)]
  apply sumOverCongr
  intro p
  apply sumOverCongr
  intro perm
  cases oddPermutation perm <;> simp [signed] <;> grind
def effectEntry (half : R) (halfUnit : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R)
    (u v : Wedge7) : ComplexScalar R :=
  ⟨(physicalEntries half halfUnit k A).realPart u v, (physicalEntries half halfUnit k A).imagPart u v⟩
theorem normalizedSector_eq_physicalEntry (half : R) (halfUnit : 2*half=1) (k : Nat)
    (A : Basis (k+3) → Fin 7 → ComplexScalar R) (u v : Wedge7) :
    ofReal (inverseWeight R k) * exteriorSector (frameTwirl half A) u v = effectEntry half halfUnit k A u v := by
  rw [frameTwirl_exteriorSector, framedWordMinor_sum]
  change _ = ExteriorCompressionEffect.normalizedMatrix _ _ _ _ u v
  rw [ExteriorCompressionEffect.normalizedMatrix_entry]
  congr 1
  apply sumOverCongr
  intro r
  apply sumOverCongr
  intro s
  rw [PhysicalExteriorCompression.physicalKernel_eq half halfUnit,
    PhysicalExteriorCompression.normalizedComplexEntry half halfUnit]
theorem sector_eq_weight_mul_physicalEntry (half : R) (halfUnit : 2*half=1) (k : Nat)
    (A : Basis (k+3) → Fin 7 → ComplexScalar R) (u v : Wedge7) :
    exteriorSector (frameTwirl half A) u v =
      ofReal (PhysicalChartRestriction.weight half (k+3)) * effectEntry half halfUnit k A u v := by
  rw [← normalizedSector_eq_physicalEntry, ← Lean.Grind.Semiring.mul_assoc]
  have unit := PhysicalExteriorCompression.inverseWeight_mul_weight half halfUnit k
  have product : ofReal (PhysicalChartRestriction.weight half (k+3)) * ofReal (inverseWeight R k) =
      (1 : ComplexScalar R) := by
    apply ComplexScalar.ext <;> simp <;> grind
  rw [product, Lean.Grind.Semiring.one_mul]
end Ordered
end RankSeven.FrameExteriorSector
end

section
namespace RankSeven.SectorDefectAccounting
open Lean.Grind Pauli Compression
open ExteriorCuts (Wedge7 wedges)
open PhysicalCompressionEffect (physicalEntries)
open GenericExteriorKernel (supportedPair)
open PhysicalWedges (Coordinate)
variable {R α : Type} [Lean.Grind.CommRing R]
def wedgePairs {α : Type} : List α → List (α × α)
  | [] => []
  | x::xs => xs.map (fun y => (x,y)) ++ wedgePairs xs
theorem dimensionInverse (half : R) (unit : 2*half=1) (n : Nat) :
    (2:R)^n*half^n=1 := by
  induction n with
  | zero => grind
  | succ n ih =>
    simp only [Lean.Grind.Semiring.pow_succ]
    calc
      _ = ((2:R)^n*half^n)*(2*half) := by grind
      _ = 1 := by rw [ih,unit]; grind
end RankSeven.SectorDefectAccounting
end
section
namespace RankSeven.AlternatingTrace
open Lean.Grind Pauli ExteriorPauliBase GenericExteriorKernel FourCopySectors
section Permutations
variable {C : Type} [Lean.Grind.CommRing C]
private theorem sumPerm {T : Type} {xs ys : List T} (h : xs.Perm ys) (f : T → C) :
    sumOver xs f = sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind
  | trans _ _ e₁ e₂ => exact e₁.trans e₂
private theorem compReorder {T : Type} (u : Four T) (p q : Perm) :
    reorder (reorder u p) q = reorder u (reorder p q) := by
  change ((position (reorder u p) _,position (reorder u p) _),
    (position (reorder u p) _,position (reorder u p) _)) = _
  simp only [GenericExteriorKernel.position_reorder]; rfl
set_option maxRecDepth 10000 in
private theorem translateTable : permutations.all (fun p =>
    decide ((permutations.map (reorder (inverse p))).Perm permutations) &&
    permutations.all (fun q => reorder p (reorder (inverse p) q) == q) &&
    decide ((permutations.map (conjugate p)).Perm permutations) &&
    decide (inverse p∈permutations) && decide (reorder p (inverse p) = ident) &&
    decide (reorder (inverse p) p = ident)) = true := by decide
private theorem translations (p : Perm) (hp : p∈permutations) :
    (permutations.map (reorder (inverse p))).Perm permutations ∧
    (∀ q∈permutations, reorder p (reorder (inverse p) q) = q) ∧
    (permutations.map (conjugate p)).Perm permutations ∧ inverse p∈permutations ∧
    reorder p (inverse p)=ident ∧ reorder (inverse p) p=ident := by
  have h := List.all_eq_true.mp translateTable p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
end Permutations
section Alternating
open FrameExteriorSector (sourceTuple exteriorSector)
open ExteriorCuts (wedges Wedge7)
open PhysicalPairedReduction (diagonal)
variable {C R α β : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
local instance : IntCast C := Lean.Grind.Ring.intCast
set_option maxRecDepth 10000 in
private theorem alternatingTable :
    (permutations.map inverse).Perm permutations ∧
    permutations.all (fun p => permutations.all (fun t =>
      coefficient .antisymmetric (reorder (inverse p) t) ==
        coefficient .antisymmetric p * coefficient .antisymmetric t)) = true := by decide
theorem alternatingRow (f : Four α → C) (p : Perm) (hp : p∈permutations) (x : Four α) :
    act (coefficient .antisymmetric) f (reorder x p) =
      Int.cast (R:=C) (coefficient .antisymmetric p) * act (coefficient .antisymmetric) f x := by
  unfold act
  let g q := Int.cast (R:=C) (coefficient .antisymmetric q) * f (reorder (reorder x p) q)
  change sumOver permutations g = _
  rw [←sumPerm (translations p hp).1 g,sumOverMulLeft]
  simp only [sumOver,List.map_map,Function.comp_def]
  apply congrArg List.sum; apply List.map_congr_left; intro t ht
  have e := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp alternatingTable.2 p hp) t ht)
  simp only [g,compReorder, (translations p hp).2.1 t ht,e,Lean.Grind.Ring.intCast_mul]
  grind
theorem alternatingRight (K : Four α → Four β → C) (eqv : Equivariant K) (x : Four α) (y : Four β) :
    rawBlock .antisymmetric K x y = act (coefficient .antisymmetric) (K x) y := by
  let g p := Int.cast (R:=C) (coefficient .antisymmetric p) * K (reorder x p) y
  change sumOver permutations g = _
  rw [←sumPerm alternatingTable.1 g]
  unfold act
  simp only [sumOver,List.map_map,Function.comp_def]
  apply congrArg List.sum; apply List.map_congr_left; intro p hp
  dsimp only [g]
  rw [selfAdjointCoefficient _ p hp]
  have e := eqv p hp (reorder x (inverse p)) y
  rw [compReorder,(translations p hp).2.2.2.2.2] at e
  exact congrArg (fun z => Int.cast (R:=C) (coefficient .antisymmetric p)*z) e.symm
theorem alternatingSortedEntry (K : Four (Fin 7) → Four (Fin 7) → C) (eqv : Equivariant K) (u v : Wedge7) :
    rawBlock .antisymmetric K (sourceTuple u) (sourceTuple v) = exteriorSector K u v := by
  rw [alternatingRight K eqv]
  unfold act exteriorSector
  apply sumOverCongr; intro p
  unfold coefficient signed; cases oddPermutation p <;> simp <;> grind
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
open ComplexScalar (ofReal)
end Alternating
section Spectral
open ExteriorCuts (Wedge7 wedges)
open PhysicalPairedReduction (diagonal)
open FrameExteriorSector (sourceTuple)
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Spectral
end RankSeven.AlternatingTrace
end

section
namespace RankSeven.SymmetricDefect
open Lean.Grind Pauli
open ComplexScalar (ofReal star imaginaryUnit)
def axisAnti (p r : Axis) : Bool :=
  p != .identity && r != .identity && p != r
def anti : {n : Nat} → Word n → Word n → Bool
  | _, .empty, .empty => false
  | _, .cons p ps, .cons r rs => (axisAnti p r) ^^ (anti ps rs)
variable {C R : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
def phase (b : Bool) : C := if b then -1 else 1
def chi {n : Nat} (p r : Word n) : C := phase (anti p r)
private theorem phaseXor (a b : Bool) : phase (a^^b) = (phase a : C)*phase b := by
  cases a <;> cases b <;> simp [phase] <;> grind
theorem chiCons {n : Nat} (p r : Axis) (ps rs : Word n) :
    chi (.cons p ps) (.cons r rs) = (phase (axisAnti p r) : C)*chi ps rs := by
  exact phaseXor _ _
theorem chiSymm {n : Nat} (p r : Word n) : chi p r = (chi r p : C) := by
  have symm : ∀ p r : Axis, axisAnti p r = axisAnti r p := by intro a b; cases a <;> cases b <;> rfl
  induction p with
  | empty => cases r; rfl
  | cons a p ih => cases r with
    | cons b r => rw [chiCons,chiCons,symm a b,ih r]
private theorem factorWords {n : Nat} (f : Word (n+1) → C) (head : Axis → C) (tail : Word n → C)
    (step : ∀ a p, f (.cons a p)=head a*tail p) :
    sumOver (words (n+1)) f =
    (head .identity+head .x+head .y+head .z)*sumOver (words n) tail := by
  rw [words,sumOverFlatMap,sumOverMulLeft]
  apply sumOverCongr; intro p
  simp only [sumOver,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,step]
  grind
set_option maxHeartbeats 1200000 in
private theorem axisResolution (i : C) (isq : i^2= -1) (p : Axis) (a b c d : Bool) :
    let g (r : Axis) := phase (axisAnti p r)*entry i r a b*entry i r c d
    g .identity+g .x+g .y+g .z = 2*entry i p a d*entry i p c b := by
  cases p <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [axisAnti,phase,entry] <;> grind
theorem signedResolution {n : Nat} (i : C) (isq : i^2= -1) (p : Word n) (a b c d : Basis n) :
    sumOver (words n) (fun r => chi p r*wordEntry i r a b*wordEntry i r c d) =
      (2:C)^n*wordEntry i p a d*wordEntry i p c b := by
  induction p with
  | empty => simp [words,sumOver,wordEntry,chi,anti,phase]; grind
  | cons p ps ih =>
    obtain ⟨a₀,a⟩ := a; obtain ⟨b₀,b⟩ := b; obtain ⟨c₀,c⟩ := c; obtain ⟨d₀,d⟩ := d
    let g r := phase (axisAnti p r)*entry i r a₀ b₀*entry i r c₀ d₀
    let tail r := chi ps r*wordEntry i r a b*wordEntry i r c d
    rw [factorWords _ g tail (by intro r rs; simp [g,tail,wordEntry,chiCons]; grind)]
    have h := axisResolution i isq p a₀ b₀ c₀ d₀
    change g .identity+g .x+g .y+g .z=_ at h
    rw [h]
    unfold tail
    rw [ih,Lean.Grind.Semiring.pow_succ]
    simp only [wordEntry]; grind
private theorem axisOrth (p q : Axis) :
    let f r := (phase (axisAnti r p) : C) * phase (axisAnti r q)
    f .identity+f .x+f .y+f .z = if p=q then 4 else 0 := by
  cases p <;> cases q <;> simp [axisAnti,phase] <;> grind
noncomputable local instance {n} : DecidableEq (Word n) := Classical.typeDecidableEq _
theorem characterOrthogonality {n : Nat} (p q : Word n) :
    sumOver (words n) (fun r => (chi r p : C)*chi r q) = if p=q then (4:C)^n else 0 := by
  induction p with
  | empty => cases q; simp [sumOver,words,chi,anti,phase]; grind
  | cons p ps ih =>
    cases q with
    | cons q qs =>
      let g r := (phase (axisAnti r p) : C)*phase (axisAnti r q)
      let tail r := (chi r ps : C)*chi r qs
      rw [factorWords _ g tail (by intro r rs; simp [g,tail,chiCons]; grind)]
      change (g .identity+g .x+g .y+g .z)*sumOver _ _=_
      have h := axisOrth (C:=C) p q
      change g .identity+g .x+g .y+g .z=_ at h
      rw [h]
      unfold tail; rw [ih]
      by_cases e : p=q <;> by_cases eq : ps=qs <;> simp [e,eq,Lean.Grind.Semiring.pow_succ] <;> grind
def unitWord : (n : Nat) → Word n
  | 0 => .empty
  | n+1 => .cons .identity (unitWord n)
open FourCopySectors
open ExteriorPauliBase (permutations oddPermutation)
open GenericExteriorKernel (reorder position position_reorder)
end RankSeven.SymmetricDefect
end
section
namespace RankSeven.PhysicalDefectAssembly
open Lean.Grind Pauli PhysicalPairedReduction RectangularPairedReduction
open ExteriorCuts (Wedge7 wedges)
open ComplexScalar (ofReal imaginaryUnit)
open FourCopySectors (Sector rawBlock)
open PhysicalCompressionEffect (OrthonormalFrame physicalEntries)
open FrameExteriorSector (exteriorSector effectEntry)
open ComplexPauliMoment (conjugate)
variable {R : Type} [Lean.Grind.CommRing R]
def pairedState {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (mu : Fin 7 → R) :
    Basis n → Basis n → ComplexScalar R :=
  rankSevenCoefficients A (conjugate A) mu
def pairedDensity {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (mu : Fin 7 → R) :
    Basis n → Basis n → ComplexScalar R :=
  pairedState A (fun i => (mu i)^2)
theorem pairedState_mul {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (mu nu : Fin 7 → R) (orth : OrthonormalFrame A) :
    pairedState A (fun i => mu i * nu i) =
      matMul (qubitIndices n) (pairedState A mu) (pairedState A nu) := by
  let source := List.finRange 7
  let sites := qubitIndices n
  let D := diagonal mu
  let D' := diagonal nu
  let I : Fin 7 → Fin 7 → ComplexScalar R := diagonal (fun _ => 1)
  let G := dagger A
  let E := diagonal (fun i => mu i * nu i)
  have nd : source.Nodup := List.nodup_finRange 7
  have complete (i : Fin 7) : i ∈ source := List.mem_finRange i
  have gram : matMul sites G A = I := by
    funext i j
    change sumOver sites (fun a => ComplexScalar.star (A a i) * A a j) =
      (if i=j then ofReal 1 else 0)
    exact orth i j
  have diagId (X : Fin 7 → Basis n → ComplexScalar R) : matMul source I X = X := by
    funext i j
    change matMul source (diagonal (fun _ => 1)) X i j = X i j
    rw [diagonalAction source nd _ _ i j (complete i)]
    exact Lean.Grind.Semiring.one_mul _
  have diagMul : matMul source D D' = E := by
    funext i j
    rw [diagonalAction source nd mu D' i j (complete i)]
    by_cases e : i=j
    · subst j
      simp only [D', E, diagonal, ite_true]
      apply ComplexScalar.ext <;> simp <;> grind
    · simp only [D', E, diagonal, if_neg e, Lean.Grind.Semiring.mul_zero]
  unfold pairedState
  simp only [← rankSevenCoefficients_eq]
  change matMul source (matMul source A E) G =
    matMul sites (matMul source (matMul source A D) G) (matMul source (matMul source A D') G)
  symm
  calc
    _ = matMul source A (matMul source D
          (matMul source (matMul sites G A) (matMul source D' G))) := by
      simp only [matMulAssoc]
    _ = matMul source A (matMul source D (matMul source D' G)) := by rw [gram, diagId]
    _ = _ := by rw [← matMulAssoc source source D D' G, diagMul, matMulAssoc]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.PhysicalDefectAssembly
end

section
namespace RankSeven.MixedDefect
open Lean.Grind Pauli ComplexScalar
open SectorDefectAccounting (wedgePairs)
variable {R α : Type} [Lean.Grind.CommRing R]
abbrev Matrix (α R : Type) [Lean.Grind.CommRing R] := α → α → ComplexScalar R
def square (xs : List α) (K : Matrix α R) := matMul xs K K
def realTrace (xs : List α) (M : Matrix α R) : R := (trace xs M).re
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
section Pauli
open SymmetricDefect (chi anti axisAnti phase)
variable {C : Type} [Lean.Grind.CommRing C]
def oddWord : {n : Nat} → Word n → Bool
  | _,.empty => false
  | _,.cons a p => (a == .y) ^^ oddWord p
def oddWords (n : Nat) : List (Word n) := (words n).filter oddWord
theorem oddWordTransposeSign {n : Nat} (p : Word n) : wordSign p = (phase (oddWord p) : C) := by
  induction p with
  | empty => simp [wordSign,oddWord,phase]
  | cons a p ih =>
    rw [wordSign,ih]
    cases a <;> cases e : oddWord p <;> simp [axisSign,oddWord,e,phase] <;> grind only
private theorem factorWordSum {n : Nat} (head : Axis → C) (tail : Word n → C) (f : Word (n+1) → C)
    (fac : ∀ a x, f (.cons a x) = head a * tail x) :
    sumOver (words (n+1)) f = (head .identity+head .x+head .y+head .z)*sumOver (words n) tail := by
  rw [words,sumOverFlatMap,sumOverMulLeft]
  apply sumOverCongr; intro x
  simp only [sumOver,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,fac]
  grind only
private theorem twistedAxis (a b : Axis) :
    let h c := axisSign c * phase (axisAnti c a) * phase (axisAnti c b)
    h .identity + h .x + h .y + h .z = 2 * axisSign a * axisSign b * (phase (axisAnti a b) : C) := by
  cases a <;> cases b <;> simp [axisAnti,axisSign,phase] <;> grind only
theorem transposeGauss {n : Nat} (a b : Word n) :
    sumOver (words n) (fun c => wordSign c * (chi c a : C) * chi c b) =
    (2:C)^n * wordSign a * wordSign b * chi a b := by
  induction a with
  | empty => cases b; simp [words,wordSign,chi,anti,phase,sumOver]; grind only
  | cons a as ih =>
    cases b with
    | cons b bs =>
      let g (c : Axis) : C := axisSign c * phase (axisAnti c a) * phase (axisAnti c b)
      let tail (w : Word _) : C := wordSign w * chi w as * chi w bs
      rw [factorWordSum g tail _ (by intro c w; simp only [g,tail,wordSign,SymmetricDefect.chiCons]; grind only)]
      have eq := twistedAxis (C:=C) a b
      change g .identity+g .x+g .y+g .z = _ at eq
      rw [eq]
      unfold tail
      rw [ih,wordSign,wordSign,SymmetricDefect.chiCons,Lean.Grind.Semiring.pow_succ]; grind only
private def heads {n : Nat} (w : Word n) : List (Word (n+1)) :=
  [.cons .identity w,.cons .x w,.cons .y w,.cons .z w]
private def tailWord {n : Nat} : Word (n+1) → Word n | .cons _ w => w
private theorem headTail {n : Nat} {p : Word (n+1)} {w : Word n} (hp : p∈heads w) : tailWord p=w := by
  simp only [heads,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> rfl
private theorem headsNodup {n : Nat} (w : Word n) : (heads w).Nodup := by simp [heads]
theorem allWordsNodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have inner (ws : List (Word n)) (nd : ws.Nodup) : (ws.flatMap heads).Nodup := by
      induction ws with
      | nil => simp
      | cons w ws ih =>
        obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
        rw [List.flatMap_cons,List.nodup_append]
        refine ⟨headsNodup w,ih tail,?_⟩
        intro p hp q hq eq
        subst q
        obtain ⟨v,hv,e⟩ := List.mem_flatMap.mp hq
        rw [←headTail hp,headTail e] at fresh
        exact fresh hv
    exact inner _ ih
end Pauli
end RankSeven.MixedDefect
end
section
namespace RankSeven.PhysicalMixedFrame
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel
open MixedDefect (oddWord oddWords)
open FourCopySectors (transposition)
variable {R : Type} [Lean.Grind.CommRing R]
abbrev Pair (n : Nat) := Basis n × Basis n
def pairs (n : Nat) : List (Pair n) := productIndices (qubitIndices n) (qubitIndices n)
def form {n : Nat} (x : Pair n) (p : Word n) : ComplexScalar R := wordEntry imaginaryUnit p x.1 x.2
def dual {n : Nat} (p : Word n) (x : Pair n) : ComplexScalar R := wordEntry imaginaryUnit p x.2 x.1
def K {n : Nat} (half : R) (N : Basis n → Basis n → ComplexScalar R) (p q : Word n) : ComplexScalar R :=
  ofReal half ^ n * matMul (pairs n) (dual (R:=R)) (matMul (pairs n) (tensor N N) form) p q
def doubledWord {n : Nat} (p : Word n) (x : Four (Basis n)) : ComplexScalar R :=
  form x.1 p * form x.2 p
private theorem minusFilter {C S : Type} [Lean.Grind.CommRing C] (xs : List S) (keep : S → Bool) (f : S → C) :
    2*sumOver (xs.filter keep) f = sumOver xs f - sumOver xs (fun x => SymmetricDefect.phase (keep x)*f x) := by
  induction xs with
  | nil => simp [sumOver]; grind only
  | cons a xs ih =>
    rw [List.filter_cons]
    cases h : keep a <;> simp [h,SymmetricDefect.phase,sumOver] at ih ⊢ <;> grind only
private theorem formConjugate {n : Nat} (x : Pair n) (p : Word n) :
    ComplexScalar.star (form (R:=R) x p) = dual p x := ComplexPauliMoment.wordHermitian p x.1 x.2
private def rowContraction {α : Type} (x y : Four α) : Four α := ((x.1.1,x.2.1),(y.1.2,y.2.2))
private def colContraction {α : Type} (x y : Four α) : Four α := ((x.1.2,x.2.2),(y.1.1,y.2.1))
private theorem bitReshuffle : ∀ a b c d e f g h : Bool,
    allowedBit (rowContraction ((a,b),(c,d)) ((e,f),(g,h))) (colContraction ((a,b),(c,d)) ((e,f),(g,h))) =
    allowedBit ((a,b),(c,d)) ((e,f),(g,h)) := by decide
private theorem reshuffle (n : Nat) (x y : Four (Basis n)) :
    allowedTwirlEntry n (rowContraction x y) (colContraction x y) = allowedTwirlEntry n x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (allowedBit (rowContraction (firstBits x) (firstBits y)) (colContraction (firstBits x) (firstBits y)) &&
      allowedTwirlEntry n (rowContraction (remainingBits x) (remainingBits y)) (colContraction (remainingBits x) (remainingBits y))) = _
    rw [bitReshuffle,ih]; rfl
theorem doubledResolution {n : Nat} (x y : Four (Basis n)) :
    sumOver (words n) (fun p => doubledWord p x * ComplexScalar.star (doubledWord (R:=R) p y)) =
    unnormalizedTwirl imaginaryUnit x y := by
  have entry (p : Word n) : doubledWord p x * ComplexScalar.star (doubledWord (R:=R) p y) =
      tensorFour (wordEntry imaginaryUnit p) (rowContraction x y) (colContraction x y) := by
    simp only [doubledWord,ComplexScalar.star_mul,formConjugate]; rfl
  rw [sumOverCongr _ entry]
  change unnormalizedTwirl _ _ _ = _
  rw [unnormalizedTwirlEntry _ imaginaryUnit_fourth,unnormalizedTwirlEntry _ imaginaryUnit_fourth,reshuffle]
private theorem swapDoubled {n : Nat} (p : Word n) (x : Four (Basis n)) :
    doubledWord p (reorder x transposition) = (wordSign p : ComplexScalar R)*doubledWord p x := by
  change wordEntry _ p x.1.2 x.1.1 * wordEntry _ p x.2.1 x.2.2 =
    wordSign p * (wordEntry _ p x.1.1 x.1.2 * wordEntry _ p x.2.1 x.2.2)
  rw [wordEntryTranspose]; grind only
theorem oddDoubledResolution {n : Nat} (x y : Four (Basis n)) :
    2*sumOver (oddWords n) (fun p => doubledWord p x * ComplexScalar.star (doubledWord (R:=R) p y)) =
      unnormalizedTwirl imaginaryUnit x y - unnormalizedTwirl imaginaryUnit (reorder x transposition) y := by
  rw [oddWords,minusFilter,doubledResolution,←doubledResolution (R:=R) (reorder x transposition) y]
  congr 1
  apply sumOverCongr; intro p
  rw [swapDoubled,MixedDefect.oddWordTransposeSign]
  grind only
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
private theorem unitChi {n : Nat} (p : Word n) : SymmetricDefect.chi (SymmetricDefect.unitWord n) p = (1:ComplexScalar R) := by
  induction p with
  | empty => rfl
  | cons a p ih =>
    rw [SymmetricDefect.unitWord,SymmetricDefect.chiCons,ih]
    cases a <;> simp [SymmetricDefect.phase,SymmetricDefect.axisAnti] <;> grind only
private theorem unitEntry {n : Nat} (x y : Basis n) :
    wordEntry (imaginaryUnit (R:=R)) (SymmetricDefect.unitWord n) x y = if x=y then 1 else 0 := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    rcases x with ⟨a,x⟩; rcases y with ⟨b,y⟩
    have e := ih x y
    cases a <;> cases b <;> by_cases h : x=y <;> simp [SymmetricDefect.unitWord,wordEntry,entry,e,h] <;> grind only
private theorem allPairResolution {n : Nat} (x y : Pair n) :
    sumOver (words n) (fun p => form (R:=R) x p * dual p y) =
      (2:ComplexScalar R)^n * (if x=y then 1 else 0) := by
  have e := SymmetricDefect.signedResolution (imaginaryUnit (R:=R)) imaginaryUnit_sq (SymmetricDefect.unitWord n)
    x.1 x.2 y.2 y.1
  simp only [unitChi,Lean.Grind.Semiring.one_mul,unitEntry] at e
  unfold form dual
  rw [e]
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩
  by_cases h : a=c <;> by_cases k : b=d <;> simp [h,k,eq_comm] <;> grind only
theorem oddPairResolution {n : Nat} (x y : Pair n) :
    2*sumOver (oddWords n) (fun p => form (R:=R) x p * dual p y) =
    (2:ComplexScalar R)^n * ((if x=y then 1 else 0) - (if x.swap=y then 1 else 0)) := by
  rw [oddWords,minusFilter,allPairResolution]
  have e (p : Word n) : SymmetricDefect.phase (oddWord p) * (form (R:=R) x p * dual p y) =
      form x.swap p * dual p y := by
    rw [←MixedDefect.oddWordTransposeSign]; unfold form
    change _ = wordEntry _ p x.2 x.1 * _
    rw [wordEntryTranspose _ p x.2 x.1]; have unit := wordSignSquare (C:=ComplexScalar R) p; grind only
  rw [sumOverCongr _ e,allPairResolution]; grind only
private theorem sumPairs {C α β : Type} [Lean.Grind.CommRing C] (xs : List α) (ys : List β) (f : α × β → C) :
    sumOver (productIndices xs ys) f = sumOver xs (fun i => sumOver ys (fun j => f (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]
  apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
private theorem pairNodup (n : Nat) : (pairs n).Nodup :=
  HyperplaneInduction.pairsNodup _ _ (HyperplaneIncidence.normalsNodup n) (HyperplaneIncidence.normalsNodup n)
private theorem pairFull {n : Nat} (x : Pair n) : x∈pairs n :=
  HyperplaneInduction.pairMember (qubitIndicesComplete _) (qubitIndicesComplete _)
private theorem dimInv (half : R) (unit : 2*half=1) (n : Nat) :
    (ofReal half)^n * (2:ComplexScalar R)^n=1 := by
  have h : ofReal half * (2:ComplexScalar R)=1 := by
    change ofReal half*ofReal 2=ofReal 1
    apply ComplexScalar.ext <;> simp <;> grind only
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  | succ n ih => simp only [Lean.Grind.Semiring.pow_succ]; grind only
private theorem twoHalf (half : R) (unit : 2*half=1) : 2*ofReal half=(1:ComplexScalar R) := by
  change ofReal 2*ofReal half=ofReal 1
  apply ComplexScalar.ext <;> simp <;> grind only
private theorem pairProjector (half : R) (unit : 2*half=1) {n : Nat} (x y : Pair n) :
    ofReal half ^ n * sumOver (oddWords n) (fun p => form (R:=R) x p * dual p y) =
      ofReal half * ((if x=y then 1 else 0)-(if x.swap=y then 1 else 0)) := by
  have h := oddPairResolution (R:=R) x y
  have d := dimInv half unit n
  have t := twoHalf half unit
  let s := sumOver (oddWords n) (fun p => form (R:=R) x p * dual p y)
  let k : ComplexScalar R := (if x=y then 1 else 0)-(if x.swap=y then 1 else 0)
  change 2*s=(2:ComplexScalar R)^n*k at h
  change _*s=ofReal half*k
  calc
    _ = ofReal half*(ofReal half^n*(2*s)) := by
      calc
        _ = (2*ofReal half)*(ofReal half^n*s) := by rw [t]; simp only [Lean.Grind.Semiring.one_mul]
        _ = _ := by grind only
    _ = _ := by rw [h,←Lean.Grind.Semiring.mul_assoc (ofReal half^n),d,Lean.Grind.Semiring.one_mul]
def imageForm {n : Nat} (N : Basis n → Basis n → ComplexScalar R) (x : Pair n) (p : Word n) :=
  matMul (pairs n) (tensor N N) form x p
theorem imageSkew {n : Nat} (N : Basis n → Basis n → ComplexScalar R) (x : Pair n)
    (p : Word n) (hp : p∈oddWords n) : imageForm N x.swap p = -imageForm N x p := by
  have odd := (List.mem_filter.mp hp).2
  have sg : (wordSign p : ComplexScalar R)= -1 := by rw [MixedDefect.oddWordTransposeSign,odd]; rfl
  unfold imageForm matMul pairs
  rw [sumPairs,sumPairs,sumOverSwap]
  have neg {α : Type} (xs : List α) (f : α → ComplexScalar R) :
      -sumOver xs f = sumOver xs (fun a => -f a) := by
    induction xs with
    | nil => change -(0:ComplexScalar R)=0; grind only
    | cons a xs ih =>
      change -(f a+sumOver xs f)= -f a+sumOver xs (fun a => -f a)
      rw [←ih]; grind only
  rw [neg]; apply sumOverCongr; intro a
  rw [neg]; apply sumOverCongr; intro b
  unfold form tensor
  change (N x.2 b*N x.1 a)* wordEntry imaginaryUnit p b a = -((N x.1 a*N x.2 b)*wordEntry imaginaryUnit p a b)
  rw [wordEntryTranspose _ p b a,sg]; grind only
theorem skewReconstruct (half : R) (unit : 2*half=1) {n : Nat} (F : Pair n → ComplexScalar R)
    (skew : ∀ x, F x.swap= -F x) (x : Pair n) :
    ofReal half^n * sumOver (oddWords n) (fun p =>
      form x p * sumOver (pairs n) (fun s => dual p s*F s)) = F x := by
  let xs := pairs n
  let ω := ofReal half^n
  have swap : sumOver (oddWords n) (fun p => form x p*sumOver xs (fun s => dual p s*F s)) =
      sumOver xs (fun s => sumOver (oddWords n) (fun p => form x p*dual p s) * F s) := by
    simp only [sumOverMulLeft,sumOverMulRight]
    rw [sumOverSwap]
    apply sumOverCongr; intro s; apply sumOverCongr; intro p; grind only
  have sel (z : Pair n) : sumOver xs (fun s => (if z=s then 1 else 0)*F s) = F z := by
    rw [←ExteriorPauliBase.sumOnIndex xs z F (pairNodup n) (pairFull z)]
    apply sumOverCongr; intro s; by_cases e : z=s <;> simp [e] <;> grind only
  change ω*_ = _
  rw [swap,sumOverMulLeft]
  calc
    _ = sumOver xs (fun s => ofReal half*(((if x=s then 1 else 0)*F s)-((if x.swap=s then 1 else 0)*F s))) := by
      apply sumOverCongr; intro s
      have e := pairProjector half unit x s
      change ω * _ = _ at e
      grind only
    _ = _ := by rw [←sumOverMulLeft,Compression.sumOverSub,sel,sel,skew]; have e:=twoHalf half unit; grind only
theorem frameImage (half : R) (unit : 2*half=1) {n : Nat}
    (N : Basis n → Basis n → ComplexScalar R) (q : Word n) (hq : q∈oddWords n) (x : Pair n) :
    matMul (oddWords n) form (K half N) x q = imageForm N x q := by
  have e := skewReconstruct half unit (fun y => imageForm N y q) (fun y => imageSkew N y q hq) x
  rw [sumOverMulLeft] at e
  unfold matMul K
  refine (sumOverCongr (oddWords n) (fun p => ?_)).trans e
  change form x p*(ofReal half^n * sumOver (pairs n) (fun s => dual p s*imageForm N s q)) =
    ofReal half^n*(form x p*sumOver (pairs n) (fun s => dual p s*imageForm N s q))
  grind only
theorem KProduct (half : R) (unit : 2*half=1) {n : Nat}
    (A B : Basis n → Basis n → ComplexScalar R) (a b : Word n) (hb : b∈oddWords n) :
    matMul (oddWords n) (K half A) (K half B) a b =
    K half (matMul (qubitIndices n) A B) a b := by
  let xs := pairs n
  let μ := ofReal half^n
  have e : matMul (oddWords n) (K half A) (K half B) a b =
      μ*matMul (oddWords n) (matMul xs dual (matMul xs (tensor A A) form)) (K half B) a b := by
    unfold matMul K
    rw [sumOverMulLeft]
    apply sumOverCongr; intro c
    unfold μ xs; simp only [matMul]; grind only
  rw [e]
  apply congrArg (fun z => μ*z)
  simp only [matMulAssoc]
  rw [tensorMatMul (qubitIndices n) (qubitIndices n) A B A B]
  change matMul xs dual (matMul xs (tensor A A) (matMul (oddWords n) form (K half B))) a b =
    matMul xs dual (matMul xs (matMul xs (tensor A A) (tensor B B)) form) a b
  rw [matMulAssoc xs xs (tensor A A)]
  unfold matMul
  apply sumOverCongr; intro u; apply congrArg (fun z => dual a u*z)
  apply sumOverCongr; intro v
  exact congrArg (fun z => tensor A A u v*z) (frameImage half unit B b hb v)
theorem oddTrace (half : R) (unit : 2*half=1) {n : Nat} (N : Basis n → Basis n → ComplexScalar R) :
    2*trace (oddWords n) (K half N) =
      (trace (qubitIndices n) N)^2-trace (qubitIndices n) (MixedDefect.square (qubitIndices n) N) := by
  let xs := pairs n
  let T := tensor N N
  let μ := ofReal half^n
  have expand : trace (oddWords n) (K half N) =
      sumOver xs (fun u => sumOver xs (fun v =>
        (μ*sumOver (oddWords n) (fun a => form u a*dual a v))*T v u)) := by
    unfold trace K matMul
    simp only [sumOverMulLeft,sumOverMulRight]
    rw [sumOverSwap (oddWords n) xs]
    conv => lhs; arg 2; intro i; rw [sumOverSwap]
    rw [sumOverSwap xs xs]
    apply sumOverCongr; intro u; apply sumOverCongr; intro v; apply sumOverCongr; intro a
    unfold μ T; grind only
  have sel (v u : Pair n) : sumOver xs (fun s => (if v=s then 1 else 0)*T s u) = T v u := by
    rw [←ExteriorPauliBase.sumOnIndex xs v (fun s => T s u) (pairNodup n) (pairFull v)]
    apply sumOverCongr; intro s; by_cases e : v=s <;> simp [e] <;> grind only
  have tr : trace (oddWords n) (K half N) =
      ofReal half*(sumOver xs (fun u => T u u)-sumOver xs (fun u => T u.swap u)) := by
    rw [expand,←Compression.sumOverSub,sumOverMulLeft]
    apply sumOverCongr; intro u
    change sumOver xs (fun v => (ofReal half^n*_)*_) = _
    simp only [pairProjector half unit]
    rw [←sel u u,←sel u.swap u,←Compression.sumOverSub,sumOverMulLeft]
    apply sumOverCongr; intro v; grind only
  have idTr : sumOver xs (fun u => T u u)=(trace (qubitIndices n) N)^2 := by
    unfold xs pairs T; rw [sumPairs]; unfold tensor trace
    simp only [←sumOverMulLeft,←sumOverMulRight]; grind only
  have swapTr : sumOver xs (fun u => T u.swap u) = trace (qubitIndices n) (MixedDefect.square (qubitIndices n) N) := by
    unfold xs pairs T; rw [sumPairs]
    apply sumOverCongr; intro u; apply sumOverCongr; intro v
    change N v u*N u v=N u v*N v u; grind only
  rw [tr,idTr,swapTr,←Lean.Grind.Semiring.mul_assoc,twoHalf half unit,Lean.Grind.Semiring.one_mul]
section Sectors
open FourCopySectors ExteriorPauliBase
open RectangularPairedReduction (scaleMatrix)
end Sectors
end RankSeven.PhysicalMixedFrame
end

section
namespace RankSeven.AnticommutingDefect
open Lean.Grind Pauli
open ExteriorPauliBase (permutations Permutation)
open GenericExteriorKernel (position)
variable {R : Type} [Lean.Grind.CommRing R]
theorem sumCongrMem {α : Type} (xs : List α) (f g : α → R) (eq : ∀ a ∈ xs, f a = g a) :
    sumOver xs f = sumOver xs g :=
  congrArg List.sum (List.map_congr_left eq)
end RankSeven.AnticommutingDefect
end
section
namespace RankSeven.PauliEdgeBlocks
open Lean.Grind Pauli
open SymmetricDefect (anti axisAnti chi phase unitWord)
def axisBits : Axis → Bool × Bool
  | .identity => (false,false)
  | .x => (true,false)
  | .y => (true,true)
  | .z => (false,true)
def fromBits : Bool × Bool → Axis
  | (false,false) => .identity
  | (true,false) => .x
  | (true,true) => .y
  | (false,true) => .z
def axisAdd (a b : Axis) : Axis :=
  fromBits ((axisBits a).1 ^^ (axisBits b).1,(axisBits a).2 ^^ (axisBits b).2)
def wordAdd : {n : Nat} → Word n → Word n → Word n
  | _, .empty, .empty => .empty
  | _, .cons a as, .cons b bs => .cons (axisAdd a b) (wordAdd as bs)
theorem wordAddZero {n : Nat} (a : Word n) : wordAdd a (unitWord n) = a := by
  induction a with
  | empty => rfl
  | cons a as ih =>
    change Word.cons (axisAdd a .identity) (wordAdd as (unitWord _)) = Word.cons a as
    rw [ih]
    cases a <;> rfl
theorem wordAddSelf {n : Nat} (a : Word n) : wordAdd a a = unitWord n := by
  induction a with
  | empty => rfl
  | cons a as ih =>
    change Word.cons (axisAdd a a) (wordAdd as as) = Word.cons .identity (unitWord _)
    rw [ih]
    cases a <;> rfl
theorem wordAddComm {n : Nat} (a b : Word n) : wordAdd a b = wordAdd b a := by
  induction a with
  | empty => cases b; rfl
  | cons a as ih =>
    cases b with
    | cons b bs =>
      change Word.cons (axisAdd a b) (wordAdd as bs) = Word.cons (axisAdd b a) (wordAdd bs as)
      rw [ih]
      cases a <;> cases b <;> rfl
theorem wordAddAssoc {n : Nat} (a b c : Word n) :
    wordAdd (wordAdd a b) c = wordAdd a (wordAdd b c) := by
  induction a with
  | empty => cases b; cases c; rfl
  | cons a as ih =>
    cases b with
    | cons b bs =>
      cases c with
      | cons c cs =>
        change Word.cons (axisAdd (axisAdd a b) c) (wordAdd (wordAdd as bs) cs) =
          Word.cons (axisAdd a (axisAdd b c)) (wordAdd as (wordAdd bs cs))
        rw [ih]
        cases a <;> cases b <;> cases c <;> rfl
theorem wordAddCancel {n : Nat} (a b : Word n) : wordAdd (wordAdd a b) b = a := by
  rw [wordAddAssoc, wordAddSelf, wordAddZero]
theorem wordAddEqZero {n : Nat} (a b : Word n) : wordAdd a b = unitWord n ↔ a=b := by
  constructor
  · intro h
    have cancel := wordAddCancel a b
    rw [h, wordAddComm, wordAddZero] at cancel
    exact cancel.symm
  · intro h
    subst b
    exact wordAddSelf a
theorem antiSelf {n : Nat} (a : Word n) : anti a a=false := by
  induction a with
  | empty => rfl
  | cons a as ih =>
    change (axisAnti a a ^^ anti as as) = false
    rw [ih]
    cases a <;> rfl
theorem antiZero {n : Nat} (a : Word n) : anti a (unitWord n)=false := by
  induction a with
  | empty => rfl
  | cons a as ih =>
    change (axisAnti a .identity ^^ anti as (unitWord _)) = false
    rw [ih]
    cases a <;> rfl
theorem antiSymm {n : Nat} (a b : Word n) : anti a b=anti b a := by
  induction a with
  | empty => cases b; rfl
  | cons a as ih =>
    cases b with
    | cons b bs =>
      change (axisAnti a b ^^ anti as bs) = (axisAnti b a ^^ anti bs as)
      rw [ih]
      cases a <;> cases b <;> rfl
theorem antiAddLeft {n : Nat} (a b c : Word n) :
    anti (wordAdd a b) c = (anti a c ^^ anti b c) := by
  induction a with
  | empty => cases b; cases c; rfl
  | cons a as ih =>
    cases b with
    | cons b bs =>
      cases c with
      | cons c cs =>
        change (axisAnti (axisAdd a b) c ^^ anti (wordAdd as bs) cs) =
          ((axisAnti a c ^^ anti as cs) ^^ (axisAnti b c ^^ anti bs cs))
        rw [ih]
        have head : axisAnti (axisAdd a b) c = (axisAnti a c ^^ axisAnti b c) := by
          cases a <;> cases b <;> cases c <;> rfl
        rw [head]
        cases axisAnti a c <;> cases axisAnti b c <;>
          cases anti as cs <;> cases anti bs cs <;> rfl
theorem antiAddRight {n : Nat} (a b c : Word n) :
    anti a (wordAdd b c) = (anti a b ^^ anti a c) := by
  rw [antiSymm a (wordAdd b c), antiAddLeft, antiSymm b a, antiSymm c a]
section Character
variable {R : Type} [Lean.Grind.CommRing R]
open AnticommutingDefect (sumCongrMem)
theorem characterAddRight {n : Nat} (a b c : Word n) :
    chi a (wordAdd b c) = (chi a b : R) * chi a c := by
  unfold chi
  rw [antiAddRight]
  cases anti a b <;> cases anti a c <;> simp [phase] <;> grind
end Character
end RankSeven.PauliEdgeBlocks
end
section
namespace RankSeven.WedgeSquareIntertwiner
open Lean.Grind Pauli ComplexScalar ExteriorPauliBase GenericExteriorKernel FourCopySectors
open PhysicalMixedFrame (doubledWord)
open MixedDefect (oddWords oddWord)
open PhysicalWedges (Coordinate coords)
open PhysicalExteriorCompression (wedgeRows)
open HyperplaneInduction (minor4)
open ExteriorCuts (Wedge7 wedges)
open FrameExteriorSector (effectEntry)
variable {C R α β : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
private abbrev alt := coefficient .antisymmetric
private theorem actScale (c : C) (f : Four α → C) (x : Four α) :
    act alt (fun z => c*f z) x = c*act alt f x := by
  unfold act; rw [sumOverMulLeft]
  apply sumOverCongr; intro p; grind only
private theorem actRight (f : Four α → C) (c : C) (x : Four α) :
    act alt (fun z => f z*c) x = act alt f x*c := by
  unfold act; rw [sumOverMulRight]
  apply sumOverCongr; intro p; grind only
private theorem actSub (f g : Four α → C) (x : Four α) :
    act alt (fun t => f t - g t) x = act alt f x - act alt g x := by
  unfold act; rw [←Compression.sumOverSub]
  apply sumOverCongr; intro p; grind only
private theorem actSum (xs : List β) (f : β → Four α → C) (x : Four α) :
    act alt (fun t => sumOver xs (fun i => f i t)) x = sumOver xs (fun i => act alt (f i) x) := by
  unfold act
  simp only [sumOverMulLeft]
  rw [sumOverSwap]
private theorem actStar (f : Four α → ComplexScalar R) (x : Four α) :
    act alt (fun t => ComplexScalar.star (f t)) x = ComplexScalar.star (act alt f x) := by
  unfold act; rw [ComplexExterior.starSumOver]
  apply sumOverCongr; intro p
  have h : ComplexScalar.star (Int.cast (R:=ComplexScalar R) (alt p)) = Int.cast (R:=ComplexScalar R) (alt p) :=
    (scalarConjugation (R:=R)).fixesInteger _
  rw [ComplexScalar.star_mul,h]
private theorem twirlEquivariant {n : Nat} (i : C) : Equivariant (unnormalizedTwirl (n:=n) i) := by
  intro p hp u v
  apply sumOverCongr
  intro w
  exact tensorEquivariant (wordEntry i w) p hp u v
private theorem twirlAlt {n : Nat} (i half : C) (u v : Four (Basis n)) :
    exteriorKernel i half u v = half^(n+n) * rawBlock .antisymmetric (unnormalizedTwirl i) u v := by
  rw [AlternatingTrace.alternatingRight _ (twirlEquivariant i)]
  unfold exteriorKernel wordMinor act unnormalizedTwirl
  congr 1
  rw [sumOverSwap]
  apply sumOverCongr
  intro p
  rw [sumOverMulLeft]
  apply sumOverCongr; intro w
  unfold signed coefficient
  cases oddPermutation p <;> simp <;> grind
def alternatingWord {n : Nat} (p : Word n) (u : Four (Basis n)) : ComplexScalar R :=
  act alt (doubledWord p) u
theorem alternatingWordResolution {n : Nat} (u v : Four (Basis n)) :
    2 * sumOver (oddWords n) (fun p => alternatingWord p u * ComplexScalar.star (alternatingWord (R:=R) p v)) =
      48 * rawBlock .antisymmetric (unnormalizedTwirl imaginaryUnit) u v := by
  let J := unnormalizedTwirl (n:=n) (imaginaryUnit (R:=R))
  have right (x : Four (Basis n)) :
      act alt (fun y => J x y - J (reorder x transposition) y) v =
        2*rawBlock .antisymmetric J x v := by
    rw [actSub, ←AlternatingTrace.alternatingRight _ (twirlEquivariant _),
      ←AlternatingTrace.alternatingRight _ (twirlEquivariant _)]
    have perm := AlternatingTrace.alternatingRow (fun t => J t v) transposition (by decide) x
    have sg : coefficient .antisymmetric transposition = -1 := by decide
    change rawBlock .antisymmetric J (reorder x transposition) v =
      Int.cast (R:=ComplexScalar R) (coefficient .antisymmetric transposition) * rawBlock .antisymmetric J x v at perm
    rw [perm,sg,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_ofNat]
    grind only
  have both := congrArg (fun (F : Four (Basis n) → Four (Basis n) → ComplexScalar R) =>
    act alt (fun x => act alt (F x) v) u)
    (funext (fun x => funext (PhysicalMixedFrame.oddDoubledResolution (R:=R) x)))
  change act alt (fun x => act alt (fun y => 2*sumOver (oddWords n) (fun p =>
    doubledWord p x * ComplexScalar.star (doubledWord p y))) v) u =
      act alt (fun x => act alt (fun y => J x y - J (reorder x transposition) y) v) u at both
  simp only [right,actScale,actSum,actStar,actRight] at both
  have square := actProduct .antisymmetric .antisymmetric (fun t => J t v) u
  change act alt (fun x => rawBlock .antisymmetric J x v) u = _ at square
  simp only [ite_true] at square
  rw [square] at both
  change 2 * sumOver (oddWords n) (fun p => alternatingWord p u * ComplexScalar.star (alternatingWord p v)) =
      2*(24*rawBlock .antisymmetric J u v) at both
  rw [both]
  grind only
def wedgeSquareColumn {n : Nat} (half : R) (p : Word n) (u : Four (Basis n)) : ComplexScalar R :=
  (ofReal half)^(n+2) * alternatingWord p u
private theorem halfComplex (half : R) (unit : 2*half=1) :
    2 * ofReal half = (1 : ComplexScalar R) := by
  change ofReal (2:R) * ofReal half = ofReal (1:R)
  apply ComplexScalar.ext <;> simp <;> grind only
theorem physicalWedgeSquareGram (half : R) (unit : 2*half=1) {n : Nat} (u v : Four (Basis n)) :
    2 * sumOver (oddWords n) (fun p => wedgeSquareColumn half p u * ComplexScalar.star (wedgeSquareColumn half p v)) =
      3 * exteriorKernel imaginaryUnit (ofReal half) u v := by
  let h := ofReal half
  have scale (p : Word n) : wedgeSquareColumn half p u * ComplexScalar.star (wedgeSquareColumn half p v) =
      h^(n+2) * h^(n+2) * (alternatingWord p u * ComplexScalar.star (alternatingWord p v)) := by
    unfold wedgeSquareColumn
    rw [ComplexScalar.star_mul, ←PhysicalPairedReduction.realEmbeddingPow, ComplexScalar.star_ofReal, PhysicalPairedReduction.realEmbeddingPow]
    grind only
  rw [sumOverCongr _ scale, ←sumOverMulLeft, twirlAlt]
  have factors : 2 * (h^(n+2) * h^(n+2) * sumOver (oddWords n) (fun p => alternatingWord p u * ComplexScalar.star (alternatingWord p v))) =
      (h^(n+2)*h^(n+2)) * (2*sumOver (oddWords n) (fun p => alternatingWord p u * ComplexScalar.star (alternatingWord p v))) := by grind only
  rw [factors, alternatingWordResolution,Lean.Grind.Semiring.pow_add,Lean.Grind.Semiring.pow_add]
  have two : 2*h=1 := halfComplex half unit
  have four := congrArg (fun t : ComplexScalar R => t^4) two
  change _ = 3 * (h^n*h^n*_)
  grind only
section Source
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Source
section PauliGram
open SymmetricDefect (anti chi phase axisAnti)
end PauliGram
end RankSeven.WedgeSquareIntertwiner
end

section
namespace RankSeven.PhysicalAntiQuartic
open Lean.Grind Pauli SymmetricDefect
variable {C : Type} [Lean.Grind.CommRing C]
def axisProductLabel : Axis → Axis → Axis
  | .identity,b => b
  | a,.identity => a
  | .x,.y | .y,.x => .z
  | .y,.z | .z,.y => .x
  | .z,.x | .x,.z => .y
  | _,_ => .identity
def productLabel : {n : Nat} → Word n → Word n → Word n
  | _,.empty,.empty => .empty
  | _,.cons a p,.cons b q => .cons (axisProductLabel a b) (productLabel p q)
def axisCocycle (i : C) : Axis → Axis → C
  | .x,.y | .y,.z | .z,.x => i
  | .y,.x | .z,.y | .x,.z => -i
  | _,_ => 1
def cocycle (i : C) : {n : Nat} → Word n → Word n → C
  | _,.empty,.empty => 1
  | _,.cons a p,.cons b q => axisCocycle i a b * cocycle i p q
theorem labelComm {n : Nat} (p q : Word n) : productLabel p q=productLabel q p := by
  induction p with
  | empty => cases q; rfl
  | cons a p ih => cases q with
    | cons b q => simp only [productLabel,ih q]; cases a <;> cases b <;> rfl
private theorem axisSwap (i : C) (a b : Axis) : axisCocycle i a b = phase (axisAnti a b)*axisCocycle i b a := by
  cases a <;> cases b <;> simp [axisCocycle,axisAnti,phase] <;> grind
theorem cocycleSwap {n : Nat} (i : C) (p q : Word n) : cocycle i p q=chi p q*cocycle i q p := by
  induction p with
  | empty => cases q; simp [cocycle,chi,anti,phase]; grind
  | cons a p ih => cases q with
    | cons b q => rw [cocycle,cocycle,chiCons,axisSwap i a b,ih q]; grind
private theorem axisProduct (i : C) (isq : i^2= -1) (p q : Axis) (a b : Bool) :
    matMul [false,true] (entry i p) (entry i q) a b = axisCocycle i p q*entry i (axisProductLabel p q) a b := by
  cases p <;> cases q <;> cases a <;> cases b <;>
    simp [matMul,sumOver,entry,axisCocycle,axisProductLabel] <;> grind
theorem physicalWordProduct {n : Nat} (i : C) (isq : i^2= -1) (p q : Word n) (a b : Basis n) :
    matMul (qubitIndices n) (wordEntry i p) (wordEntry i q) a b =
      cocycle i p q*wordEntry i (productLabel p q) a b := by
  induction p with
  | empty => cases q; simp [matMul,qubitIndices,sumOver,wordEntry,productLabel,cocycle]; grind
  | cons p ps ih =>
    cases q with
    | cons q qs =>
      rcases a with ⟨a,x⟩; rcases b with ⟨b,y⟩
      change matMul (productIndices [false,true] (qubitIndices _))
        (tensor (entry i p) (wordEntry i ps)) (tensor (entry i q) (wordEntry i qs)) (a,x) (b,y)=_
      rw [←tensorMatMul]
      change matMul _ _ _ a b*matMul _ _ _ x y=_
      rw [axisProduct i isq,ih]; simp only [cocycle,productLabel,wordEntry]; grind
theorem wordCommutation {n : Nat} (i : C) (isq : i^2= -1) (p q : Word n) (a b : Basis n) :
    matMul (qubitIndices n) (wordEntry i p) (wordEntry i q) a b =
      chi p q*matMul (qubitIndices n) (wordEntry i q) (wordEntry i p) a b := by
  rw [physicalWordProduct i isq,physicalWordProduct i isq,cocycleSwap i p q,labelComm p q]; grind
def axisReversed : Axis → Axis → Bool
  | .y,.x | .z,.y | .x,.z => true
  | _,_ => false
def negativeProduct : {n : Nat} → Word n → Word n → Bool
  | _,.empty,.empty => false
  | _,.cons a p,.cons b q =>
    axisReversed a b ^^ negativeProduct p q ^^ (axisAnti a b && anti p q)
private theorem localPhaseBits (i : C) (a b : Axis) :
    axisCocycle i a b=phase (axisReversed a b)*(if axisAnti a b then i else 1) := by
  cases a <;> cases b <;> simp [axisCocycle,axisReversed,axisAnti,phase] <;> grind
theorem cocyclePhaseBits {n : Nat} (i : C) (isq : i^2= -1) (p q : Word n) :
    cocycle i p q=phase (negativeProduct p q)*(if anti p q then i else 1) := by
  induction p with
  | empty => cases q; simp [cocycle,negativeProduct,phase,anti] <;> grind
  | cons a p ih =>
    cases q with
    | cons b q =>
      rw [cocycle,localPhaseBits,ih q]
      simp only [negativeProduct,anti]
      cases axisReversed a b <;> cases negativeProduct p q <;> cases axisAnti a b <;> cases anti p q <;>
        simp [phase] <;> grind
noncomputable local instance {n} : DecidableEq (Word n) := Classical.typeDecidableEq _
theorem labelSelf {n : Nat} (p : Word n) : productLabel p p=unitWord n := by
  induction p with
  | empty => rfl
  | cons a p ih => simp only [productLabel,unitWord,ih]; cases a <;> rfl
theorem cocycleSelf {n : Nat} (i : C) (p : Word n) : cocycle i p p=1 := by
  induction p with
  | empty => rfl
  | cons a p ih => rw [cocycle,ih]; cases a <;> simp [axisCocycle] <;> grind
theorem physicalWordTrace {n : Nat} (i : C) (p : Word n) :
    trace (qubitIndices n) (wordEntry i p) = if p=unitWord n then (2:C)^n else 0 := by
  induction p with
  | empty => simp [qubitIndices,trace,wordEntry,unitWord,sumOver] <;> grind
  | cons a p ih =>
    change sumOver (productIndices [false,true] (qubitIndices _))
      (fun b => entry i a b.1 b.1*wordEntry i p b.2 b.2)=_
    rw [factorProductSum [false,true] (qubitIndices _) (fun b => entry i a b b) (fun x => wordEntry i p x x)]
    unfold trace at ih; rw [ih]
    cases a <;> by_cases e : p=unitWord _ <;> simp [sumOver,entry,unitWord,e,Lean.Grind.Semiring.pow_succ] <;> grind
open FourCopySectors
open ExteriorPauliBase (permutations oddPermutation)
open GenericExteriorKernel (reorder)
open GenericExteriorKernel (position)
end RankSeven.PhysicalAntiQuartic
end

section
namespace RankSeven.PhysicalEdgeSwitching
open Lean.Grind Pauli PauliEdgeBlocks PhysicalAntiQuartic
open SymmetricDefect (anti chi phase unitWord)
theorem productLabelIsWordAdd {n : Nat} (p q : Word n) : productLabel p q=wordAdd p q := by
  induction p with
  | empty => cases q; rfl
  | cons a p ih =>
    cases q with
    | cons b q =>
      simp only [productLabel,wordAdd,ih]
      cases a <;> cases b <;> rfl
section Real
open ComplexScalar (imaginaryUnit ofReal)
variable {R : Type} [Lean.Grind.CommRing R]
end Real
end RankSeven.PhysicalEdgeSwitching
end
section
namespace RankSeven.AntiPairIncidence
open Lean.Grind Pauli PauliEdgeBlocks
open SymmetricDefect (anti unitWord)
variable {R : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
theorem wordsComplete {n : Nat} (a : Word n) : a∈words n := by
  induction a with
  | empty => exact List.mem_cons_self
  | cons a w ih =>
    apply List.mem_flatMap.mpr; refine ⟨w,ih,?_⟩; cases a <;> simp
private theorem sumPerm {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → R) :
    sumOver xs f=sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e₁ e₂ => exact e₁.trans e₂
theorem shiftPerm {n : Nat} (s : Word n) : ((words n).map (fun a => wordAdd a s)).Perm (words n) := by
  have inject (a b : Word n) (e : wordAdd a s=wordAdd b s) : a=b := by
    have t := congrArg (fun z => wordAdd z s) e
    simpa only [wordAddCancel] using t
  have nd := MixedDefect.allWordsNodup n
  have moved : ((words n).map (fun a => wordAdd a s)).Nodup :=
    List.Pairwise.map _ (fun a b (ne : a≠b) e => ne (inject a b e)) nd
  apply List.perm_iff_count.mpr; intro a
  have mem : a∈(words n).map (fun b => wordAdd b s) :=
    List.mem_map.mpr ⟨wordAdd a s,wordsComplete _,wordAddCancel a s⟩
  rw [moved.count,nd.count]; simp [mem,wordsComplete]
theorem sumShift {n : Nat} (s : Word n) (f : Word n → R) :
    sumOver (words n) (fun a => f (wordAdd a s))=sumOver (words n) f := by
  simpa only [sumOver,List.map_map,Function.comp_def] using sumPerm (shiftPerm s) f
end RankSeven.AntiPairIncidence
end
section
namespace RankSeven.AntiDefectTransport
open Lean.Grind Pauli
open ComplexScalar (imaginaryUnit ofReal)
open PhysicalPairedReduction (dagger diagonal realEmbeddingPow diagonalAction frameTwirl)
open RectangularPairedReduction (coefficients rankSevenCoefficients_eq)
open PhysicalDefectAssembly (pairedState pairedDensity pairedState_mul)
open PhysicalCompressionEffect (OrthonormalFrame)
open ExteriorCuts (wedges)
open FourCopySectors (Sector rawBlock)
variable {R C : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
private theorem embedSum {α : Type} (xs : List α) (f : α → R) :
    ofReal (sumOver xs f) = sumOver xs (fun a => ofReal (f a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change ofReal (f a + sumOver xs f) = ofReal (f a) + sumOver xs (fun b => ofReal (f b))
    rw [←ih]
    apply ComplexScalar.ext <;> simp <;> grind
theorem pairedTraceEqSpectrum {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (h : Fin 7 → R) (orth : OrthonormalFrame A) :
    trace (qubitIndices n) (pairedState A h) = ofReal (sumOver (List.finRange 7) h) := by
  let source := List.finRange 7
  let sites := qubitIndices n
  let I : Fin 7 → Fin 7 → ComplexScalar R := diagonal (fun _ => 1)
  have gram : matMul sites (dagger A) A = I := by
    funext i j
    change sumOver sites (fun u => ComplexScalar.star (A u i) * A u j) = if i=j then ofReal 1 else 0
    exact orth i j
  unfold pairedState
  rw [←rankSevenCoefficients_eq]
  change trace sites (matMul source (matMul source A (diagonal h)) (dagger A)) = _
  rw [traceMatMulSwap sites source, ←matMulAssoc sites source (dagger A) A,gram,embedSum]
  unfold trace
  apply sumOverCongr
  intro i
  rw [diagonalAction source (List.nodup_finRange 7) (fun _ => 1) (diagonal h) i i (List.mem_finRange i)]
  change (1:ComplexScalar R)*diagonal h i i = ofReal (h i)
  simp [diagonal, Lean.Grind.Semiring.one_mul]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.AntiDefectTransport
end

section
namespace RankSeven.PhysicalCutCapacities
open Lean.Grind Pauli GenericExteriorKernel ExteriorPauliBase HyperplaneIncidence
open PhysicalWedges (mapFourSites mapFourPosition)
open FourCopySectors (Perm)
abbrev Triple (α : Type) := (α × α) × α
def extend {α : Type} (u : Triple α) (t : α) : Four α := (u.1,(u.2,t))
def head {α : Type} (u : Four α) : Triple α := (u.1,u.2.1)
def mapTriple {α β : Type} (f : α → β) (u : Triple α) : Triple β := ((f u.1.1,f u.1.2),f u.2)
def permute {α : Type} (u : Triple α) (p : Perm) := head (reorder (extend u u.2) p)
def complete {n : Nat} (x : Triple (Basis n)) : Basis n :=
  xorBasis n (xorBasis n x.1.1 x.1.2) x.2
def triplePerms : List Perm := [((0,1),(2,3)),((0,2),(1,3)),((1,0),(2,3)),
  ((1,2),(0,3)),((2,0),(1,3)),((2,1),(0,3))]
private def kleinFour : List Perm := [((0,1),(2,3)),((1,0),(3,2)),((2,3),(0,1)),((3,2),(1,0))]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
local instance {C : Type} [Lean.Grind.CommRing C] : IntCast C := Lean.Grind.Ring.intCast
private theorem cosets : permutations.Perm (triplePerms.flatMap (fun p => kleinFour.map (reorder p))) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
private theorem bitTable : triplePerms.all (fun p => kleinFour.all (fun k =>
    decide (oddPermutation (reorder p k)=oddPermutation p) &&
    decide (∀ a b c a' b' c' t : Bool,
      allowedBit (extend ((a,b),c) t) (reorder (extend ((a',b'),c') t) (reorder p k))=true ↔
      t=((a ^^ b) ^^ c) ∧ ((a,b),c)=permute ((a',b'),c') p)))=true := by decide
private theorem mapReorder {α β : Type} (f : α → β) (x : Four α) (p : Perm) :
    mapFourSites f (reorder x p)=reorder (mapFourSites f x) p := by
  apply PhysicalWedges.fourExt; intro j
  rw [mapFourPosition,position_reorder,position_reorder,mapFourPosition]
private theorem permuteMap {α β : Type} (f : α → β) (u : Triple α) (p : Perm) :
    mapTriple f (permute u p)=permute (mapTriple f u) p := by
  exact congrArg head (mapReorder f (extend u u.2) p)
private theorem tripleSplit {α β : Type} (x y : Triple (α × β)) :
    (mapTriple Prod.fst x=mapTriple Prod.fst y ∧ mapTriple Prod.snd x=mapTriple Prod.snd y) ↔ x=y := by
  rcases x with ⟨⟨⟨a,a'⟩,⟨b,b'⟩⟩,c,c'⟩
  rcases y with ⟨⟨⟨d,d'⟩,⟨e,e'⟩⟩,f,f'⟩
  simp only [mapTriple,Prod.mk.injEq]; grind only
private theorem sharedBitLift {n : Nat} (a b : Triple (Basis n)) (t : Basis n)
    (p k : Perm) (hp : p∈triplePerms) (hk : k∈kleinFour) :
    allowedTwirlEntry n (extend a t) (reorder (extend b t) (reorder p k))=true ↔
      t=complete a ∧ a=permute b p := by
  have e := (List.all_eq_true.mp (List.all_eq_true.mp bitTable p hp) k hk)
  have bit := _root_.of_decide_eq_true (Bool.and_eq_true_iff.mp e).2
  induction n with
  | zero =>
    rcases a with ⟨⟨⟨⟩,⟨⟩⟩,⟨⟩⟩; rcases b with ⟨⟨⟨⟩,⟨⟩⟩,⟨⟩⟩; cases t
    simp only [allowedTwirlEntry,true_iff]; refine ⟨rfl,?_⟩
    change (((),()),()) = (permute (((),()),()) p : (Unit × Unit) × Unit)
    rcases permute (((),()),()) p with ⟨⟨⟨⟩,⟨⟩⟩,⟨⟩⟩; rfl
  | succ n ih =>
    rcases t with ⟨t0,t1⟩
    change Triple (Bool × Basis n) at a b
    let a0 := mapTriple Prod.fst a
    let a1 := mapTriple Prod.snd a
    let b0 := mapTriple Prod.fst b
    let b1 := mapTriple Prod.snd b
    change (allowedBit (extend a0 t0) (mapFourSites Prod.fst (reorder (extend b (t0,t1)) (reorder p k))) &&
      allowedTwirlEntry n (extend a1 t1) (mapFourSites Prod.snd (reorder (extend b (t0,t1)) (reorder p k))))=true ↔ _
    rw [mapReorder,mapReorder,Bool.and_eq_true_iff]
    change (allowedBit (extend a0 t0) (reorder (extend b0 t0) (reorder p k))=true ∧
      allowedTwirlEntry n (extend a1 t1) (reorder (extend b1 t1) (reorder p k))=true) ↔
        (t0,t1)=((a0.1.1 ^^ a0.1.2 ^^ a0.2),complete a1) ∧ a=permute b p
    refine (and_congr (bit a0.1.1 a0.1.2 a0.2 b0.1.1 b0.1.2 b0.2 t0) (ih a1 b1 t1)).trans ?_
    rw [←tripleSplit a (permute b p),permuteMap,permuteMap]
    change ((_ ∧ a0=permute b0 p) ∧ (_ ∧ a1=permute b1 p)) ↔ ((t0,t1)=(_,_) ∧ a0=permute b0 p ∧ a1=permute b1 p)
    simp only [Prod.mk.injEq]; grind only
private theorem sumPerm {C α : Type} [Lean.Grind.CommRing C] {xs ys : List α} (h : xs.Perm ys) (f : α → C) :
    sumOver xs f=sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e₁ e₂ => exact e₁.trans e₂
def tripleAlt {C α : Type} [Lean.Grind.CommRing C] [DecidableEq α] (a b : Triple α) : C :=
  sumOver triplePerms (fun p => if a=permute b p then signed (oddPermutation p) 1 else 0)
theorem sharedSiteKernel {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i h : C) (hi : i^4=1) (hh : 2*h=1)
    (a b : Triple (Basis n)) (t : Basis n) :
    exteriorKernel i h (extend a t) (extend b t) =
      if t=complete a then 4*h^n*tripleAlt a b else 0 := by
  rw [kernel_as_signed_translations i h hi hh,sumPerm cosets,sumOverFlatMap]
  let val (p : Perm) : C := if t=complete a ∧ a=permute b p then signed (oddPermutation p) (h^n) else 0
  have part (p : Perm) (hp : p∈triplePerms) :
      sumOver (kleinFour.map (reorder p)) (fun q =>
        if allowedTwirlEntry n (extend a t) (reorder (extend b t) q) then signed (oddPermutation q) (h^n) else 0) =
        4*val p := by
    change sumOver kleinFour (fun k => if allowedTwirlEntry n (extend a t) (reorder (extend b t) (reorder p k))
      then signed (oddPermutation (reorder p k)) (h^n) else 0)=_
    have each (k : Perm) (hk : k∈kleinFour) :
        (if allowedTwirlEntry n (extend a t) (reorder (extend b t) (reorder p k)) then
          signed (oddPermutation (reorder p k)) (h^n) else 0)=val p := by
      have b' := List.all_eq_true.mp (List.all_eq_true.mp bitTable p hp) k hk
      have sg := _root_.of_decide_eq_true (Bool.and_eq_true_iff.mp b').1
      unfold val; rw [sg]; simp only [sharedBitLift a b t p k hp hk]
    rw [show (sumOver kleinFour (fun k => if allowedTwirlEntry n (extend a t) (reorder (extend b t) (reorder p k))
      then signed (oddPermutation (reorder p k)) (h^n) else 0))=sumOver kleinFour (fun _ => val p) from
      congrArg List.sum (List.map_congr_left each)]
    simp only [kleinFour,sumOver,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]; grind only
  rw [show sumOver triplePerms (fun p => sumOver (kleinFour.map (reorder p)) (fun q =>
      if allowedTwirlEntry n (extend a t) (reorder (extend b t) q) then signed (oddPermutation q) (h^n) else 0)) =
      sumOver triplePerms (fun p => 4*val p) from congrArg List.sum (List.map_congr_left part)]
  by_cases eq : t=complete a
  · rw [if_pos eq,tripleAlt,sumOverMulLeft]; apply sumOverCongr; intro p
    cases sg : oddPermutation p <;> by_cases same : a=permute b p <;> simp [signed,val,eq,same,sg] <;> grind only
  · rw [if_neg eq]; unfold val; simp [eq,triplePerms,sumOver] <;> grind only
theorem oneHoleResolution {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i h : C) (hi : i^4=1) (hh : 2*h=1)
    (a b : Triple (Basis n)) :
    sumOver (qubitIndices n) (fun t => exteriorKernel i h (extend a t) (extend b t)) =
      4*h^n*tripleAlt a b := by
  simp only [sharedSiteKernel i h hi hh]
  refine (sumOverCongr (qubitIndices n) (g:=fun t => if complete a=t then 4*h^n*tripleAlt a b else 0)
    (fun t => ?_)).trans (ExteriorPauliBase.sumOnIndex (qubitIndices n) (complete a) (fun _ => 4*h^n*tripleAlt a b)
    (HyperplaneIncidence.normalsNodup n) (qubitIndicesComplete _))
  by_cases eq : t=complete a <;> simp [eq,Ne.symm]
section Frame
open ComplexScalar
open PhysicalPairedReduction (dagger)
variable {R : Type} [Lean.Grind.CommRing R]
private theorem sumPairs {C α β : Type} [Lean.Grind.CommRing C] (xs : List α) (ys : List β) (f : α × β → C) :
    sumOver (productIndices xs ys) f=sumOver xs (fun i => sumOver ys (fun j => f (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]
  apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
def triples {α : Type} (xs : List α) := productIndices (productIndices xs xs) xs
def tensorThree {α β C : Type} [Lean.Grind.CommRing C] (A : α → β → C) (u : Triple α) (v : Triple β) :=
  (A u.1.1 v.1.1*A u.1.2 v.1.2)*A u.2 v.2
private theorem mapPermThree {α β C : Type} [Lean.Grind.CommRing C] (A : α → β → C)
    (x : Triple α) (v : Triple β) (p : Perm) (hp : p∈triplePerms) :
    tensorThree A (permute x p) v =
      tensorThree A x (permute v (FourCopySectors.inverse p)) := by
  simp [triplePerms] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp [tensorThree,permute,head,extend,reorder,position,FourCopySectors.inverse] <;> grind only
private theorem tripleTensorGram {α β : Type} [DecidableEq β] (xs : List α)
    (A : α → β → ComplexScalar R)
    (orth : ∀ i j,sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0) (u v : Triple β) :
    sumOver (triples xs) (fun x => ComplexScalar.star (tensorThree A x u)*tensorThree A x v) =
      if u=v then 1 else 0 := by
  let h (i j : β) (x : α) := ComplexScalar.star (A x i)*A x j
  have e := factorProductSum (productIndices xs xs) xs
    (fun p : α × α => h u.1.1 v.1.1 p.1*h u.1.2 v.1.2 p.2) (h u.2 v.2)
  rw [factorProductSum] at e
  refine (sumOverCongr (triples xs) (g:=fun x => (h _ _ x.1.1*h _ _ x.1.2)*h _ _ x.2) (fun x => ?_)).trans (e.trans ?_)
  · unfold h tensorThree; simp only [ComplexScalar.star_mul]; grind only
  · unfold h; simp only [orth]
    rcases u with ⟨⟨a,b⟩,c⟩; rcases v with ⟨⟨d,e'⟩,f'⟩
    by_cases ad : a=d <;> by_cases be : b=e' <;> by_cases cf : c=f' <;> simp [ad,be,cf] <;> grind only
private def dot {α : Type} (xs : List α) (f g : α → ComplexScalar R) : ComplexScalar R :=
  sumOver xs (fun x => ComplexScalar.star (f x)*g x)
private def mv {α β : Type} (xs : List β) (A : α → β → ComplexScalar R) (f : β → ComplexScalar R) (i : α) :=
  sumOver xs (fun j => A i j*f j)
private theorem adjointDot {α β : Type} (src : List β) (amb : List α)
    (A : α → β → ComplexScalar R) (z : β → ComplexScalar R) (v : α → ComplexScalar R) :
    dot src z (mv amb (dagger A) v)=dot amb (mv src A z) v := by
  unfold dot mv dagger
  simp only [sumOverMulLeft,ComplexExterior.starSumOver,ComplexScalar.star_mul,sumOverMulRight]
  rw [sumOverSwap]
  apply sumOverCongr; intro x; apply sumOverCongr; intro i
  change ComplexScalar.star (z i)*(ComplexScalar.star (A x i)*v x)=ComplexScalar.star (A x i)*ComplexScalar.star (z i)*v x; grind only
private theorem reSum {α : Type} (xs : List α) (u : α → ComplexScalar R) :
    (sumOver xs u).re=sumOver xs (fun i => (u i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (u i+sumOver xs u).re=(u i).re+_; rw [re_add,ih]; rfl
theorem frameBessel [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    {α β : Type} [DecidableEq β] (src : List β) (amb : List α) (nd : src.Nodup) (full : ∀ i,i∈src)
    (A : α → β → ComplexScalar R)
    (orth : ∀ i j,sumOver amb (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0)
    (v : α → ComplexScalar R) :
    sumOver src (fun i => normSq (sumOver amb (fun t => ComplexScalar.star (A t i)*v t))) ≤ sumOver amb (fun t => normSq (v t)) := by
  let c := mv amb (dagger A) v
  let z := mv src A c
  have back (i : β) : mv amb (dagger A) z i=c i := by
    let f (j : β) (_ : Unit) := c j
    change matMul amb (dagger A) (matMul src A f) i ()=c i
    rw [←matMulAssoc]
    change sumOver src (fun j => (sumOver amb (fun x => ComplexScalar.star (A x i)*A x j))*c j)=_
    simp only [orth]
    refine (sumOverCongr src (g:=fun j => if i=j then c j else 0) (fun j => ?_)).trans
      (ExteriorPauliBase.sumOnIndex src i c nd (full i))
    by_cases eq : i=j <;> simp [eq] <;> grind only
  have qq : dot amb z z=dot src c c := by
    have e := adjointDot src amb A c z
    rw [show mv amb (dagger A) z=c from funext back] at e; exact e.symm
  have qv : dot amb z v=dot src c c := (adjointDot src amb A c v).symm
  have norm (xs : List α) (f : α → ComplexScalar R) : (dot xs f f).re=sumOver xs (fun i => normSq (f i)) := by
    unfold dot; rw [reSum]; simp only [re_star_mul_self]
  have normc : (dot src c c).re=sumOver src (fun i => normSq (c i)) := by
    unfold dot; rw [reSum]; simp only [re_star_mul_self]
  have diff (i : α) : normSq (v i - z i)=normSq (v i)+normSq (z i)-2*(ComplexScalar.star (z i)*v i).re := by
    simp only [normSq,re_sub,im_sub,re_mul,re_star,im_star]; grind only
  have positive := Compression.sumOverNonnegative amb (fun i => normSq (v i-z i)) (fun _ _ => normSq_nonnegative _)
  rw [sumOverCongr _ diff,Compression.sumOverSub,sumOverAdd,←sumOverMulLeft,←reSum] at positive
  change 0 ≤ sumOver amb (fun i => normSq (v i)) + sumOver amb (fun i => normSq (z i)) - 2*(dot amb z v).re at positive
  rw [←norm amb z,qq,qv,normc] at positive
  change sumOver src (fun i => normSq (c i)) ≤ _
  grind only
def distinct {α : Type} (u : Triple α) : Prop := u.1.1≠u.1.2 ∧ u.1.1≠u.2 ∧ u.1.2≠u.2
private theorem triplesNodup {α : Type} (xs : List α) (nd : xs.Nodup) : (triples xs).Nodup :=
  HyperplaneInduction.pairsNodup _ _ (HyperplaneInduction.pairsNodup _ _ nd nd) nd
private theorem triplesFull {α : Type} (xs : List α) (full : ∀ a,a∈xs) (u : Triple α) : u∈triples xs := by
  change u∈(productIndices xs xs).flatMap (fun a => xs.map (fun b => (a,b)))
  exact List.mem_flatMap.mpr ⟨u.1,HyperplaneInduction.pairMember (full _) (full _),List.mem_map.mpr ⟨u.2,full _,rfl⟩⟩
private def quad {α : Type} (xs : List α) (u : α → ComplexScalar R) (K : α → α → ComplexScalar R) :=
  sumOver xs (fun a => sumOver xs (fun b => ComplexScalar.star (u a)*K a b*u b))
private theorem threeGram {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (nd : xs.Nodup) (full : ∀ x,x∈xs)
    (A : α → β → ComplexScalar R)
    (orth : ∀ i j,sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0)
    (u : Triple β) (du : distinct u) :
    quad (triples xs) (fun x => tensorThree A x u) tripleAlt=1 := by
  let ts := triples xs
  let z (x : Triple α) := tensorThree A x u
  let c (p : Perm) : ComplexScalar R := signed (oddPermutation p) 1
  let δ (a b : Triple α) (p : Perm) : ComplexScalar R := if a=permute b p then c p else 0
  change sumOver ts (fun a => sumOver ts (fun b => ComplexScalar.star (z a)*(sumOver triplePerms (δ a b))*z b))=_
  simp only [sumOverMulLeft,sumOverMulRight]
  rw [sumOverSwap ts ts]
  conv => lhs; arg 2; intro b; rw [sumOverSwap ts triplePerms]
  rw [sumOverSwap ts triplePerms]
  have select (p : Perm) (b : Triple α) :
      sumOver ts (fun a => ComplexScalar.star (z a)*δ a b p*z b)=c p*(ComplexScalar.star (z (permute b p))*z b) := by
    refine (sumOverCongr ts (g:=fun a => if permute b p=a then c p*(ComplexScalar.star (z a)*z b) else 0) (fun a => ?_)).trans
      (ExteriorPauliBase.sumOnIndex ts _ _ (triplesNodup xs nd) (triplesFull xs full _))
    by_cases eq : a=permute b p <;> simp [δ,eq,Ne.symm] <;> grind only
  simp only [select,←sumOverMulLeft]
  have rows (p : Perm) (hp : p∈triplePerms) :
      sumOver ts (fun b => ComplexScalar.star (z (permute b p))*z b)=(if permute u (FourCopySectors.inverse p)=u then 1 else 0) := by
    unfold z; simp only [mapPermThree A _ u p hp]; exact tripleTensorGram xs A orth _ u
  refine (congrArg List.sum (List.map_congr_left (g:=fun p => c p*
    (if permute u (FourCopySectors.inverse p)=u then 1 else 0)) (fun p hp => congrArg (fun w => c p*w) (rows p hp)))).trans ?_
  rcases u with ⟨⟨a,b⟩,d⟩
  obtain ⟨ab,ad,bd⟩ := du
  change a≠b at ab; change a≠d at ad; change b≠d at bd
  simp [triplePerms,permute,FourCopySectors.inverse,extend,head,reorder,position,c,oddPermutation,signed,ab,ad,bd,Ne.symm]
    <;> grind only
private def coef {α β : Type} (xs : List α) (z : α → ComplexScalar R) (F : α → β → ComplexScalar R) (p : β) :=
  sumOver xs (fun a => ComplexScalar.star (z a)*F a p)
private theorem pullGram {α β : Type} (xs : List α) (os : List β)
    (z : α → ComplexScalar R) (F : α → β → ComplexScalar R) (K : α → α → ComplexScalar R)
    (rel : ∀ a b,2*sumOver os (fun p => F a p*ComplexScalar.star (F b p))=3*K a b) :
    2*sumOver os (fun p => normSq (coef xs z F p))=3*(quad xs z K).re := by
  have e : 2*sumOver os (fun p => coef xs z F p*ComplexScalar.star (coef xs z F p))=3*quad xs z K := by
    unfold coef quad
    simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulRight,sumOverMulLeft]
    conv => lhs; arg 2; intro p; rw [sumOverSwap xs xs]
    rw [sumOverSwap os xs]
    apply sumOverCongr; intro a
    rw [sumOverSwap os xs]; apply sumOverCongr; intro b
    have g := congrArg (fun w => ComplexScalar.star (z a)*w*z b) (rel a b)
    change ComplexScalar.star (z a)*(2*sumOver os _)*z b=_ at g
    rw [sumOverMulLeft,sumOverMulLeft,sumOverMulRight] at g
    refine (sumOverCongr os (g:=fun p => ComplexScalar.star (z a)*(2*(F a p*ComplexScalar.star (F b p)))*z b) (fun p => ?_)).trans ?_
    · grind only
    · rw [g]; grind only
  have re := congrArg ComplexScalar.re e
  change (ofReal (2:R)*_).re=(ofReal (3:R)*_).re at re
  have er (d : R) (u : ComplexScalar R) : (ofReal d*u).re=d*u.re := by simp [re_mul,ofReal]; grind only
  rw [er,er,reSum] at re
  have diag (p : β) : (coef xs z F p*ComplexScalar.star (coef xs z F p)).re=normSq (coef xs z F p) := by
    rw [Lean.Grind.CommSemiring.mul_comm,re_star_mul_self]
  rw [sumOverCongr _ diag] at re
  grind only
def leg {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (u : Triple (Fin 7))
    (t : Basis n) (p : Word n) :=
  coef (triples (qubitIndices n)) (fun x => tensorThree A x u)
    (fun x p => WedgeSquareIntertwiner.wedgeSquareColumn half p (extend x t)) p
theorem oneHoleFrameMass (half : R) (unit : 2*half=1) {n : Nat}
    (A : Basis n → Fin 7 → ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (u : Triple (Fin 7)) (du : distinct u) :
    2*sumOver (MixedDefect.oddWords n) (fun p => sumOver (qubitIndices n) (fun t => normSq (leg half A u t p))) =
      3*(4*half^n) := by
  let xs := qubitIndices n
  let ts := triples xs
  let os := MixedDefect.oddWords n
  let z (a : Triple (Basis n)) := tensorThree A a u
  let T := exteriorKernel (n:=n) (imaginaryUnit (R:=R)) (ofReal half)
  let q := 4*half^n
  have h2 : 2*ofReal half=(1:ComplexScalar R) := by
    change ofReal (2:R)*ofReal half=ofReal 1; apply ComplexScalar.ext <;> simp <;> grind only
  have occ (t : Basis n) : 2*sumOver os (fun p => normSq (leg half A u t p)) =
      3*(quad ts z (fun a b => T (extend a t) (extend b t))).re :=
    pullGram ts os z _ _ (fun a b => WedgeSquareIntertwiner.physicalWedgeSquareGram half unit _ _)
  have total : sumOver xs (fun t => quad ts z (fun a b => T (extend a t) (extend b t)))=ofReal q := by
    unfold quad
    rw [sumOverSwap xs ts]
    conv => lhs; arg 2; intro a; rw [sumOverSwap xs ts]
    simp only [←sumOverMulRight,←sumOverMulLeft]
    have marginal (a b : Triple (Basis n)) : sumOver xs (fun t => T (extend a t) (extend b t))=
        4*ofReal half^n*tripleAlt a b := oneHoleResolution imaginaryUnit (ofReal half) imaginaryUnit_fourth h2 a b
    simp only [marginal]
    have factor (a b : Triple (Basis n)) :
        ComplexScalar.star (z a)*(4*ofReal half^n*tripleAlt a b)*z b=(4*ofReal half^n)*(ComplexScalar.star (z a)*tripleAlt a b*z b) := by grind only
    simp only [factor,←sumOverMulLeft]
    have gram := threeGram xs (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n) A orth u du
    change (4*ofReal half^n)*quad ts z tripleAlt=ofReal q
    rw [gram,Lean.Grind.Semiring.mul_one,←PhysicalPairedReduction.realEmbeddingPow]
    change ofReal (4:R)*ofReal (half^n)=ofReal q; apply ComplexScalar.ext <;> simp [q] <;> grind only
  rw [sumOverSwap,sumOverMulLeft,sumOverCongr xs occ,←sumOverMulLeft,←reSum,total]; rfl
def columnCoef {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (u : Four (Fin 7)) (p : Word n) :=
  coef (fourIndices (qubitIndices n)) (fun x => tensorFour A x u)
    (fun x p => WedgeSquareIntertwiner.wedgeSquareColumn half p x) p
theorem coefficientFromLeg {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R)
    (u : Triple (Fin 7)) (j : Fin 7) (p : Word n) :
    columnCoef half A (extend u j) p=sumOver (qubitIndices n) (fun t => ComplexScalar.star (A t j)*leg half A u t p) := by
  let xs := qubitIndices n
  let ps := productIndices xs xs
  let F (x : Four (Basis n)) := WedgeSquareIntertwiner.wedgeSquareColumn half p x
  change sumOver (productIndices ps ps) (fun x => ComplexScalar.star (tensorFour A x (extend u j))*F x)=
    sumOver xs (fun t => ComplexScalar.star (A t j)*sumOver (productIndices ps xs) (fun x => ComplexScalar.star (tensorThree A x u)*F (extend x t)))
  rw [sumPairs]; simp only [sumPairs,sumOverMulLeft]
  rw [sumOverSwap xs ps]
  apply sumOverCongr; intro ab; rw [sumOverSwap xs xs]
  change sumOver (productIndices xs xs) _ = _; rw [sumPairs]
  apply sumOverCongr; intro c; apply sumOverCongr; intro t
  simp only [tensorFour,tensor,extend,tensorThree,ComplexScalar.star_mul]; grind only
def rowMass {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (v : Four (Fin 7)) :=
  sumOver (MixedDefect.oddWords n) (fun p => normSq (columnCoef half A v p))
open FourCopySectors (rawBlock act coefficient tensorEquivariant blockLeft blockRight)
open FrameExteriorSector (sourceTuple effectEntry)
private def J {n : Nat} := @unnormalizedTwirl (ComplexScalar R) _ n imaginaryUnit
private theorem twirlEqv (n : Nat) : FourCopySectors.Equivariant (J (R:=R) (n:=n)) := by
  intro p hp x y; unfold J unnormalizedTwirl; apply sumOverCongr; intro w
  exact tensorEquivariant _ p hp x y
private theorem kernelAlt (h : ComplexScalar R) {n : Nat} :
    exteriorKernel imaginaryUnit h (n:=n)= RectangularPairedReduction.scaleMatrix (h^(n+n)) (rawBlock .antisymmetric J) := by
  funext u v
  rw [show RectangularPairedReduction.scaleMatrix (h^(n+n)) (rawBlock .antisymmetric J) u v=
    h^(n+n)*act (coefficient .antisymmetric) (J u) v from congrArg (fun z => h^(n+n)*z)
      (AlternatingTrace.alternatingRight _ (twirlEqv n) u v)]
  unfold exteriorKernel wordMinor act J unnormalizedTwirl
  congr 1; rw [sumOverSwap]; apply sumOverCongr; intro p
  rw [sumOverMulLeft]; apply sumOverCongr; intro w
  unfold signed coefficient; cases oddPermutation p <;> simp <;> grind only
private theorem scaledBlock {α : Type} (h : ComplexScalar R) (T : Four α → Four α → ComplexScalar R) :
    rawBlock .antisymmetric (RectangularPairedReduction.scaleMatrix h T)=
      RectangularPairedReduction.scaleMatrix h (rawBlock .antisymmetric T) := by
  funext u v; unfold rawBlock act RectangularPairedReduction.scaleMatrix
  rw [sumOverMulLeft]; apply sumOverCongr; intro p; grind only
private theorem pullToQuad {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (v : Four (Fin 7)) :
    rawBlock .antisymmetric (FrameExteriorSector.frameTwirl half A) v v =
      quad (fourIndices (qubitIndices n)) (fun x => tensorFour A x v) (exteriorKernel imaginaryUnit (ofReal half)) := by
  let xs := fourIndices (qubitIndices n)
  let U := tensorFour A
  let V := transpose (tensorFour (fun a i => ComplexScalar.star (A a i)))
  let h := (ofReal half)^(n+n)
  change rawBlock .antisymmetric (RectangularPairedReduction.scaleMatrix h (matMul xs (matMul xs V J) U)) v v=_
  have eqv : FourCopySectors.Equivariant V := fun p hp x y => tensorEquivariant _ p hp y x
  have closed : FourCopySectors.PermutedList xs := FourCopySectors.fullPermuted _ (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n)
  rw [scaledBlock,blockLeft,blockRight xs closed _ V J eqv,kernelAlt,matMulAssoc]
  change h*sumOver xs (fun x => V v x*sumOver xs (fun y => rawBlock .antisymmetric J x y*U y v))=
    sumOver xs (fun x => sumOver xs (fun y => ComplexScalar.star (U x v)*(h*rawBlock .antisymmetric J x y)*U y v))
  simp only [sumOverMulLeft]
  apply sumOverCongr; intro x; apply sumOverCongr; intro y
  simp only [V,U,tensorFour,tensor,transpose,ComplexScalar.star_mul]; grind only
theorem rowMass_eq_raw (half : R) (unit : 2*half=1) {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (v : Four (Fin 7)) :
    2*rowMass half A v=3*(rawBlock .antisymmetric (FrameExteriorSector.frameTwirl half A) v v).re := by
  rw [pullToQuad]
  exact pullGram _ _ _ _ _ (fun a b => WedgeSquareIntertwiner.physicalWedgeSquareGram half unit a b)
private theorem frameEquiv {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) :
    FourCopySectors.Equivariant (FrameExteriorSector.frameTwirl half A) := by
  intro p hp x y; apply congrArg (fun z => (ofReal half)^(n+n)*z)
  exact (FourCopySectors.frameStructure A).1 p hp x y
theorem coordinateMass [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (half : R) (unit : 2*half=1) (k : Nat)
    (A : Basis (k+3) → Fin 7 → ComplexScalar R) (w : ExteriorCuts.Wedge7) :
    2*rowMass half A (sourceTuple w) =
      3*(4*half^(k+3))*(PhysicalCompressionEffect.physicalEntries half unit k A).realPart w w := by
  rw [rowMass_eq_raw half unit, AlternatingTrace.alternatingSortedEntry _ (frameEquiv half A),
    FrameExteriorSector.sector_eq_weight_mul_physicalEntry half unit k A]
  change 3*(ofReal (4*half^(k+3))*effectEntry half unit k A w w).re=_
  simp only [re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul,effectEntry]; grind only
open ExteriorCuts (Wedge7 wedges)
end Frame
end RankSeven.PhysicalCutCapacities
end

section
namespace RankSeven.PackingDual
open Lean.Grind Pauli ExteriorCuts
def occupied (w : Wedge7) (i : Fin 7) : Bool :=
  w.i==i || w.j==i || w.k==i || w.m==i
variable {R : Type} [Lean.Grind.CommRing R]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end RankSeven.PackingDual
end

section
namespace RankSeven.PackingPolynomial
open Lean.Grind Pauli ExteriorCuts PackingDual
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
variable {R : Type} [Lean.Grind.CommRing R]
def link (x : Wedge7 → R) (i j : Fin 7) : R := sumOver wedges fun w => if occupied w i && occupied w j then x w else 0
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def physicalWeights (half : R) (unit : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R) (w : Wedge7) :=
  (PhysicalCompressionEffect.physicalEntries half unit k A).realPart w w
end RankSeven.PackingPolynomial
end
section
namespace RankSeven.JointProbePayment
open Lean.Grind Pauli ComplexScalar
open SectorDefectAccounting (wedgePairs)
open PhysicalDefectAssembly (pairedState pairedDensity)
open MixedDefect (oddWords)
open SymmetricDefect (anti chi)
variable {R α : Type} [Lean.Grind.CommRing R]
def pairSpectrum (i j : Fin 7) (v : Fin 7) : R := if v=i ∨ v=j then 1 else 0
theorem pairProjectionIdempotent {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (i j : Fin 7)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    let P := pairedState A (pairSpectrum i j)
    matMul (qubitIndices n) P P=P := by
  dsimp only
  rw [←PhysicalDefectAssembly.pairedState_mul _ _ _ orth]
  apply congrArg (pairedState A); funext v
  unfold pairSpectrum
  split <;> grind only
section Ordered
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Ordered
section Physical
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Physical
section Fourier
variable {T C : Type} [Lean.Grind.CommRing C]
open PhysicalMixedFrame (K pairs form dual)
open SymmetricDefect (signedResolution)
private theorem sumPair (xs : List T) (ys : List α) (f : T×α → C) :
    sumOver (productIndices xs ys) f=sumOver xs (fun a => sumOver ys (fun b => f (a,b))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro a; simp [sumOver,List.map_map,Function.comp_def]
private theorem cycle (xs : List α) (ys : List T) (zs : List T) (f : α → T → T → C) :
    sumOver xs (fun i => sumOver ys (fun j => sumOver zs (f i j))) =
      sumOver ys (fun j => sumOver zs (fun k => sumOver xs (fun i => f i j k))) := by
  rw [sumOverSwap xs ys]; apply sumOverCongr; intro j; rw [sumOverSwap]
private theorem castMul (r t : R) : ofReal (r*t)=ofReal r*ofReal t := by
  apply ComplexScalar.ext <;> simp <;> grind only
private theorem scaledRe (r : R) (z : ComplexScalar R) : (ofReal r*z).re=r*z.re := by
  simp only [re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul]; grind only
section Ordered
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Ordered
end Fourier
section Assembly
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
open MixedDefect (realTrace square)
open PhysicalMixedFrame (K)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem maskSum (i j : Fin 7) (ne : i≠j) (f : Fin 7 → R) :
    sumOver (List.finRange 7) (fun v => pairSpectrum i j v*f v)=f i+f j := by
  let l := List.finRange 7
  have ei := ExteriorPauliBase.sumOnIndex l i f (List.nodup_finRange 7) (List.mem_finRange _)
  have ej := ExteriorPauliBase.sumOnIndex l j f (List.nodup_finRange 7) (List.mem_finRange _)
  rw [←ei,←ej,←sumOverAdd]
  apply sumOverCongr; intro v
  unfold pairSpectrum; by_cases a : v=i <;> by_cases b : v=j <;> simp [a,b,eq_comm,ne] <;> grind only
theorem pairBaseline {n : Nat} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (mu : Fin 7 → R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) (i j : Fin 7) (ne : i≠j) :
    let B := K half (pairedState A (pairSpectrum i j))
    let C := K half (pairedDensity A mu)
    realTrace (oddWords n) (matMul (oddWords n) B C)=(mu i)^2*(mu j)^2 := by
  let xs := oddWords n
  let sites := qubitIndices n
  let P := pairedState A (pairSpectrum i j)
  let C := pairedDensity A mu
  let lambda (v : Fin 7) := pairSpectrum i j v*(mu v)^2
  let N := pairedState A lambda
  have hN : matMul sites P C=N := (PhysicalDefectAssembly.pairedState_mul A _ _ orth).symm
  have tr : trace xs (matMul xs (K half P) (K half C)) = trace xs (K half N) := by
    apply congrArg List.sum; apply List.map_congr_left; intro p hp
    rw [PhysicalMixedFrame.KProduct half unit P C p p hp,hN]
  have sq : square sites N=pairedState A (fun v => lambda v*lambda v) :=
    (PhysicalDefectAssembly.pairedState_mul A _ _ orth).symm
  have sum1 : sumOver (List.finRange 7) lambda=(mu i)^2+(mu j)^2 := maskSum i j ne _
  have sum2 : sumOver (List.finRange 7) (fun v => lambda v*lambda v)=(mu i)^4+(mu j)^4 := by
    rw [←maskSum i j ne (fun v => (mu v)^4)]
    apply sumOverCongr; intro v; unfold lambda pairSpectrum; split <;> grind only
  have trace1 := AntiDefectTransport.pairedTraceEqSpectrum A lambda orth
  have trace2 := AntiDefectTransport.pairedTraceEqSpectrum A (fun v => lambda v*lambda v) orth
  have identity := PhysicalMixedFrame.oddTrace half unit N
  change 2*trace xs (K half N)=(trace sites N)^2-trace sites (square sites N) at identity
  rw [sq,trace2,sum2,trace1,sum1,←PhysicalPairedReduction.realEmbeddingPow] at identity
  rw [←tr] at identity
  have re := congrArg ComplexScalar.re identity
  change ((ofReal (2:R))*_).re=_ at re
  simp only [scaledRe,re_sub,re_ofReal] at re
  change (trace xs (matMul xs (K half P) (K half C))).re=(mu i)^2*(mu j)^2
  grind
def pairAmplitude {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) (i j : Fin 7) : ComplexScalar R :=
  sumOver (PhysicalMixedFrame.pairs n) (fun x => PhysicalMixedFrame.dual p x*(A x.1 i*A x.2 j))
def pairWeight {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) (i j : Fin 7) : R :=
  normSq (pairAmplitude A p i j)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem embedSum {T : Type} (xs : List T) (f : T → R) :
    ofReal (sumOver xs f)=sumOver xs (fun x => ofReal (f x)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change ofReal (f i+sumOver xs f)=ofReal (f i)+sumOver xs _
    rw [←ih]; apply ComplexScalar.ext <;> simp <;> grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem skewAmplitude {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n)
    (hp : p∈oddWords n) (i j : Fin 7) : pairAmplitude A p j i= -pairAmplitude A p i j := by
  let xs := qubitIndices n
  have odd := (List.mem_filter.mp hp).2
  have sign : (wordSign p : ComplexScalar R)= -1 := by rw [MixedDefect.oddWordTransposeSign,odd]; rfl
  have neg (x : ComplexScalar R) : -x=(-1)*x := by grind only
  rw [neg]; unfold pairAmplitude PhysicalMixedFrame.pairs
  simp only [sumPair,sumOverMulLeft]
  rw [sumOverSwap xs xs (fun a b => PhysicalMixedFrame.dual p (a,b)*(A a j*A b i))]
  apply sumOverCongr; intro a; apply sumOverCongr; intro b
  unfold PhysicalMixedFrame.dual
  rw [wordEntryTranspose imaginaryUnit p b a,sign]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem spectralDiagonal {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R)
    (w : Fin 7 → R) (p : Word n) :
    K half (pairedState A w) p p = (ofReal half)^n*
      ofReal (sumOver (List.finRange 7) (fun i => sumOver (List.finRange 7) (fun j => w i*w j*pairWeight A p i j))) := by
  let xs := PhysicalMixedFrame.pairs n
  let lbl := List.finRange 7
  let keys := productIndices lbl lbl
  let H (x : Basis n×Basis n) (e : Fin 7×Fin 7) := A x.1 e.1*A x.2 e.2
  let weight (e : Fin 7×Fin 7) := ofReal (w e.1*w e.2)
  let f := PhysicalMixedFrame.form (n:=n) (R:=R)
  let b := PhysicalMixedFrame.dual (n:=n) (R:=R)
  let amp (e : Fin 7×Fin 7) := pairAmplitude A p e.1 e.2
  have N (x y : Basis n×Basis n) : tensor (pairedState A w) (pairedState A w) x y =
      sumOver keys (fun e => weight e*H x e*ComplexScalar.star (H y e)) := by
    unfold tensor pairedState RectangularPairedReduction.rankSevenCoefficients
    rw [sumOverMulRight,sumPair]; apply sumOverCongr; intro i; rw [sumOverMulLeft]
    apply sumOverCongr; intro j; dsimp only [H,weight,ComplexPauliMoment.conjugate]
    rw [ComplexScalar.star_mul,castMul]; grind only
  have dualStar (x : Basis n×Basis n) : ComplexScalar.star (b p x)=f x p :=
    ComplexPauliMoment.wordHermitian p x.2 x.1
  have gram (e : Fin 7×Fin 7) : (weight e*amp e*ComplexScalar.star (amp e))=
      sumOver xs (fun x => sumOver xs (fun y => b p x*(weight e*H x e*ComplexScalar.star (H y e)*f y p))) := by
    change weight e*(sumOver xs (fun x => b p x*H x e))*ComplexScalar.star (sumOver xs (fun x => b p x*H x e))=_
    rw [ComplexExterior.starSumOver,sumOverMulLeft xs (fun x => b p x*H x e) (weight e),sumOverMulRight]
    apply sumOverCongr; intro x; rw [sumOverMulLeft]
    apply sumOverCongr; intro y; rw [ComplexScalar.star_mul,dualStar]; grind only
  have data : sumOver lbl (fun i => sumOver lbl (fun j => ofReal (w i*w j*pairWeight A p i j))) =
      sumOver keys (fun e => weight e*amp e*ComplexScalar.star (amp e)) := by
    rw [sumPair]; apply sumOverCongr; intro i; apply sumOverCongr; intro j
    dsimp only [weight,amp,pairWeight]; rw [castMul,←ComplexScalar.star_mul_self]; grind only
  unfold K
  congr 1
  simp only [embedSum]
  rw [data,sumOverCongr keys gram]
  change sumOver xs (fun x => b p x * sumOver xs (fun y => tensor (pairedState A w) (pairedState A w) x y*f y p))=_
  simp only [N,sumOverMulLeft,sumOverMulRight]
  rw [cycle keys xs xs]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem pairWeightSymm {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (p : Word n) (hp : p∈oddWords n) (i j : Fin 7) : pairWeight A p j i=pairWeight A p i j := by
  unfold pairWeight; rw [skewAmplitude A p hp i j]
  simp only [normSq,re_neg,im_neg]; grind only
private theorem pairWeightSelf {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (p : Word n) (hp : p∈oddWords n) (i : Fin 7) : pairWeight A p i i=0 := by
  have f := skewAmplitude A p hp i i
  have r := congrArg ComplexScalar.re f; have t := congrArg ComplexScalar.im f
  rw [re_neg] at r; rw [im_neg] at t
  have z : pairAmplitude A p i i=0 := ComplexScalar.ext (by change _=0; grind) (by change _=0; grind)
  unfold pairWeight; rw [z]; simp [normSq]; grind only
theorem physicalPairWeight {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R)
    (i j : Fin 7) (ne : i≠j) (p : Word n) (hp : p∈oddWords n) :
    K half (pairedState A (pairSpectrum i j)) p p=ofReal (2*half^n * pairWeight A p i j) := by
  let w := pairSpectrum (R:=R) i j
  have inner (a) : sumOver (List.finRange 7) (fun b => w a*w b*pairWeight A p a b)=
      w a*(pairWeight A p a i+pairWeight A p a j) := by
    rw [←maskSum i j ne (fun b => pairWeight A p a b),sumOverMulLeft]
    apply sumOverCongr; intro b; dsimp [w]; grind only
  rw [spectralDiagonal,sumOverCongr _ inner,maskSum i j ne (fun a => pairWeight A p a i+pairWeight A p a j),
    pairWeightSelf A p hp i,pairWeightSelf A p hp j,pairWeightSymm A p hp i j]
  rw [←PhysicalPairedReduction.realEmbeddingPow,←castMul]; congr 1; grind only
end Assembly
end RankSeven.JointProbePayment
end

section
namespace RankSeven.ProjectedProbeOverlap
open Lean.Grind Pauli ComplexScalar MixedDefect PhysicalMixedFrame FourCopySectors
open PhysicalPairedReduction (diagonal dagger)
open PhysicalDefectAssembly (pairedState pairedDensity)
open JointProbePayment (pairSpectrum)
open GenericExteriorKernel (reorder)
open ExteriorPauliBase (permutations)
open ExteriorCuts (wedges Wedge7)
variable {R α : Type} [Lean.Grind.CommRing R]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def complementaryPair (i j u v : Fin 7) (r : R) : R :=
  if (u=i ∧ v=j) ∨ (u=j ∧ v=i) then r else 0
def complementaryWeight (i j : Fin 7) (t : Fin 7 → R) (w : Wedge7) : R :=
  complementaryPair i j w.i w.j (t w.k*t w.m)+
  complementaryPair i j w.i w.k (t w.j*t w.m)+
  complementaryPair i j w.i w.m (t w.j*t w.k)+
  complementaryPair i j w.j w.k (t w.i*t w.m)+
  complementaryPair i j w.j w.m (t w.i*t w.k)+
  complementaryPair i j w.k w.m (t w.i*t w.j)
def weightedFourWedge (i j : Fin 7) (t : Fin 7 → R) (diag : Wedge7 → R) : R :=
  sumOver wedges (fun w => complementaryWeight i j t w*diag w)
end Order
end RankSeven.ProjectedProbeOverlap
end
section
namespace RankSeven.JointProbeGram
open Lean.Grind Pauli ComplexScalar PhysicalMixedFrame MixedDefect JointProbePayment ProjectedProbeOverlap
open PhysicalDefectAssembly (pairedState pairedDensity)
open ExteriorCuts (wedges Wedge7)
variable {R : Type} [Lean.Grind.CommRing R]
def oddAverage (half : R) {n : Nat} (f : Word n → R) := 2*half^n*sumOver (oddWords n) f
private theorem maskSquared (i j : Fin 7) :
    (fun v => (pairSpectrum (R:=R) i j v)^2)=pairSpectrum i j := by
  funext v; unfold pairSpectrum; split <;> grind only
private theorem maskSelf (i j : Fin 7) : pairSpectrum (R:=R) i j i=1 ∧ pairSpectrum (R:=R) i j j=1 := by
  simp [pairSpectrum]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem realSum {T : Type} (xs : List T) (f : T → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun y => (f y).re) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change (f x+sumOver xs f).re=_; rw [re_add,ih]; rfl
theorem pairWeightAverage {n : Nat} (half : R) (h2 : 2*half=1)
    (A : Basis n → Fin 7 → ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (i j : Fin 7) (ne : i≠j) : oddAverage half (fun p => pairWeight A p i j)=1 := by
  let os := oddWords n
  let b := pairSpectrum (R:=R) i j
  let X := pairedState A b
  let B := K half X
  have e := pairBaseline half h2 A b orth i j ne
  have sq (p : Word n) (hp : p∈os) : matMul os B B p p=B p p := by
    have p2 := KProduct half h2 X X p p hp
    change matMul os B B p p=K half (matMul (qubitIndices n) X X) p p at p2
    rw [pairProjectionIdempotent A i j orth] at p2; exact p2
  have c : pairedDensity A b=X := by unfold pairedDensity b X; rw [maskSquared]
  dsimp only at e
  rw [c] at e
  dsimp only [b] at e
  rw [(maskSelf i j).1,(maskSelf i j).2] at e
  change (sumOver os (fun p => matMul os B B p p)).re=1^2*1^2 at e
  rw [realSum] at e
  have t : sumOver os (fun p => (matMul os B B p p).re)=oddAverage half (fun p => pairWeight A p i j) := by
    unfold oddAverage; rw [sumOverMulLeft]
    apply congrArg List.sum; apply List.map_congr_left; intro p hp
    rw [sq p hp]; change (K half (pairedState A (pairSpectrum i j)) p p).re=_
    rw [physicalPairWeight half A i j ne p hp,re_ofReal]
  rw [t] at e; grind only
def leadingGap (t : Fin 7 → R) := (t 1-t 2)*(t 0-t 3)
def sharedGap (t : Fin 7 → R) := (t 0-t 1)*(t 2-t 3)
def emptyGap (t : Fin 7 → R) := (t 1-t 5)*(t 2-t 4)
def tailGap (t : Fin 7 → R) := t 4*(t 5-t 6)
def referencePair (t : Fin 7 → R) := t 2*t 3+t 4*t 5
def referenceShared (t : Fin 7 → R) := (t 1+t 2)*t 3+t 4*(t 5+t 6)
def sixVertexMass {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) : R :=
  sumOver (SectorDefectAccounting.wedgePairs ((List.finRange 7).filter (fun i => i.val<6)))
    (fun e => pairWeight A p e.1 e.2)
end Order
end RankSeven.JointProbeGram
end
section
namespace RankSeven.PauliPairContraction
open Lean.Grind Pauli ComplexScalar JointProbePayment
open PhysicalPairedReduction (dagger)
open ComplexPauliMoment (conjugate)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
def image {α β : Type} (xs : List β) (M : α → β → ComplexScalar R) (z : β → ComplexScalar R) (a : α) :=
  sumOver xs (fun b => M a b*z b)
def normSum {α : Type} (xs : List α) (z : α → ComplexScalar R) := sumOver xs (fun a => normSq (z a))
private theorem realSum {α : Type} (xs : List α) (z : α → ComplexScalar R) :
    (sumOver xs z).re=sumOver xs (fun x => (z x).re) := by
  induction xs with
  | nil => rfl
  | cons u xs ih => change (z u+sumOver xs z).re=_; rw [re_add,ih]; rfl
theorem imageNorm {α β : Type} [DecidableEq β] (xs : List α) (ys : List β) (nd : ys.Nodup) (full : ∀ u,u∈ys)
    (M : α → β → ComplexScalar R) (gram : ∀ i j,matMul xs (dagger M) M i j=if i=j then 1 else 0)
    (z : β → ComplexScalar R) : normSum xs (image ys M z)=normSum ys z := by
  let Z (i : β) (_ : Unit) := z i
  let V := matMul ys M Z
  have id (i : β) : matMul ys (matMul xs (dagger M) M) Z i ()=z i := by
    change sumOver ys (fun j => matMul xs (dagger M) M i j*z j)=_
    simp only [gram]
    rw [←ExteriorPauliBase.sumOnIndex ys i z nd (full i)]; apply sumOverCongr; intro j
    by_cases h : i=j <;> simp [h] <;> grind only
  have c : matMul xs (dagger V) V () ()=matMul ys (dagger Z) Z () () := by
    change matMul xs (dagger (matMul ys M Z)) (matMul ys M Z) () ()=_
    rw [PhysicalPairedReduction.daggerProduct,matMulAssoc,←matMulAssoc xs ys (dagger M) M Z]
    change sumOver ys (fun i => dagger Z () i*matMul ys (matMul xs (dagger M) M) Z i ())=_
    simp only [id]; rfl
  change sumOver xs (fun i => ComplexScalar.star (image ys M z i)*image ys M z i)=sumOver ys (fun i => ComplexScalar.star (z i)*z i) at c
  have re := congrArg ComplexScalar.re c
  simpa only [realSum,re_star_mul_self,normSum] using re
private theorem unitEntry {n : Nat} (u v : Basis n) :
    wordEntry (imaginaryUnit (R:=R)) (SymmetricDefect.unitWord n) u v=if u=v then 1 else 0 := by
  induction n with
  | zero => cases u; cases v; simp [SymmetricDefect.unitWord,wordEntry]; grind only
  | succ n ih =>
    rcases u with ⟨a,u⟩; rcases v with ⟨b,v⟩
    cases a <;> cases b <;> by_cases h : u=v <;> simp [SymmetricDefect.unitWord,wordEntry,entry,ih,h] <;> grind only
theorem wordIsometry {n : Nat} (p : Word n) (z : Basis n → ComplexScalar R) :
    normSum (qubitIndices n) (image (qubitIndices n) (wordEntry imaginaryUnit p) z)=normSum (qubitIndices n) z := by
  apply imageNorm _ _ (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n)
  intro i j
  have h : dagger (wordEntry (imaginaryUnit (R:=R)) p)=wordEntry imaginaryUnit p := by
    funext a b; exact ComplexPauliMoment.wordHermitian p b a
  rw [h,PhysicalAntiQuartic.physicalWordProduct imaginaryUnit imaginaryUnit_sq,PhysicalAntiQuartic.cocycleSelf,
    PhysicalAntiQuartic.labelSelf,unitEntry,Lean.Grind.Semiring.one_mul]
private theorem pairSum {α β : Type} (xs : List α) (ys : List β) (f : α×β → ComplexScalar R) :
    sumOver (productIndices xs ys) f=sumOver xs (fun i => sumOver ys (fun j => f (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i
  simp [sumOver,List.map_map,Function.comp_def]
theorem amplitudeMatrix {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) :
    (fun i j => pairAmplitude A p j i)=matMul (qubitIndices n) (transpose A) (matMul (qubitIndices n) (wordEntry imaginaryUnit p) A) := by
  funext i j
  unfold pairAmplitude PhysicalMixedFrame.pairs
  rw [pairSum,sumOverSwap]
  change sumOver _ (fun b => sumOver _ (fun a => wordEntry imaginaryUnit p b a*(A a j*A b i)))=_
  unfold matMul transpose; simp only [sumOverMulLeft]; apply sumOverCongr; intro b; apply sumOverCongr; intro a; grind only
theorem amplitudeSkew {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n)
    (hp : p∈MixedDefect.oddWords n) (i j : Fin 7) : pairAmplitude A p j i= -pairAmplitude A p i j := by
  have odd := (List.mem_filter.mp hp).2
  have sign : (wordSign p : ComplexScalar R)= -1 := by rw [MixedDefect.oddWordTransposeSign,odd]; rfl
  have neg (x : ComplexScalar R) : -x=(-1)*x := by grind only
  rw [neg]; unfold pairAmplitude PhysicalMixedFrame.pairs
  simp only [pairSum,sumOverMulLeft]
  rw [sumOverSwap (qubitIndices n) _ (fun a b => PhysicalMixedFrame.dual p (a,b)*(A a j*A b i))]
  apply sumOverCongr; intro a; apply sumOverCongr; intro b
  unfold PhysicalMixedFrame.dual
  rw [wordEntryTranspose imaginaryUnit p b a,sign]; grind only
theorem pairWeightSymm {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n)
    (hp : p∈MixedDefect.oddWords n) (i j : Fin 7) : pairWeight A p i j=pairWeight A p j i := by
  unfold pairWeight; rw [amplitudeSkew A p hp i j]; simp only [normSq,re_neg,im_neg]; grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem conjugateOrth {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (i j : Fin 7) :
    sumOver (qubitIndices n) (fun x => ComplexScalar.star (conjugate A x i)*conjugate A x j)=if i=j then 1 else 0 := by
  unfold conjugate; simp only [ComplexScalar.star_star]
  calc
    _ = sumOver (qubitIndices n) (fun x => ComplexScalar.star (A x j)*A x i) := by apply sumOverCongr; intro x; grind only
    _ = _ := by rw [orth]; by_cases e : i=j <;> simp [e,eq_comm]
theorem physicalSkewContraction {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (p : Word n) (z : Fin 7 → ComplexScalar R) :
    let src := List.finRange 7
    normSum src (image src (fun i j => pairAmplitude A p j i) z)≤ normSum src z := by
  let src := List.finRange 7
  let xs := qubitIndices n
  let Z (i : Fin 7) (_ : Unit) := z i
  let L := image src A z
  let v := image xs (wordEntry imaginaryUnit p) L
  have normA := imageNorm xs src (List.nodup_finRange 7) (fun x => List.mem_finRange x) A orth z
  have nw := wordIsometry p L
  have b := PhysicalCutCapacities.frameBessel src xs (List.nodup_finRange 7) (fun x => List.mem_finRange x)
    (conjugate A) (conjugateOrth A orth) v
  have h (i : Fin 7) : image src (fun i j => pairAmplitude A p j i) z i=
      sumOver xs (fun t => ComplexScalar.star (conjugate A t i)*v t) := by
    change matMul src (fun i j => pairAmplitude A p j i) Z i ()=_
    rw [amplitudeMatrix,matMulAssoc,matMulAssoc]
    unfold conjugate; simp only [ComplexScalar.star_star]; rfl
  dsimp only; unfold normSum
  rw [sumOverCongr src (g:=fun i => normSq (sumOver xs (fun t => ComplexScalar.star (conjugate A t i)*v t))) (fun i => congrArg normSq (h i))]
  change _≤ normSum src z
  exact Std.le_trans b (Std.le_of_eq (nw.trans normA))
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem filterSum {C T : Type} [Lean.Grind.CommRing C] (xs : List T) (keep : T → Bool) (f : T → C) :
    sumOver (xs.filter keep) f=sumOver xs (fun i => if keep i then f i else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons]; cases h : keep a <;> simp [h,sumOver] at ih ⊢ <;> grind only
theorem subsetContraction {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (p : Word n) (keep : Fin 7 → Bool)
    (z : Fin 7 → ComplexScalar R) :
    let xs := (List.finRange 7).filter keep
    normSum xs (image xs (fun i j => pairAmplitude A p j i) z)≤ normSum xs z := by
  let all := List.finRange 7
  let sub := all.filter keep
  let ext (i : Fin 7) := if keep i then z i else 0
  let H i j := pairAmplitude A p j i
  have eq (i : Fin 7) : image all H ext i=image sub H z i := by
    unfold image sub; rw [filterSum]
    apply sumOverCongr; intro j; unfold ext; cases keep j <;> simp <;> grind only
  have nrm : normSum all ext=normSum sub z := by
    unfold normSum sub; rw [filterSum]; apply sumOverCongr; intro i; unfold ext
    cases keep i <;> simp [normSq] <;> grind only
  have restrict (v : Fin 7 → ComplexScalar R) : normSum sub v≤ normSum all v := by
    unfold normSum sub; rw [filterSum]
    have h := Compression.sumOverNonnegative all (fun i => normSq (v i)-(if keep i then normSq (v i) else 0))
      (fun i _ => by cases keep i <;> simp <;> have := normSq_nonnegative (v i) <;> grind only)
    rw [Compression.sumOverSub] at h; grind only
  have h := physicalSkewContraction A orth p ext
  change normSum all (image all H ext)≤ normSum all ext at h
  rw [nrm,funext eq] at h
  exact Std.le_trans (restrict _) h
end Order
end RankSeven.PauliPairContraction
end
section
namespace RankSeven.OddSkewContraction
open Lean.Grind Pauli ComplexScalar
open AnticommutingDefect (sumCongrMem)
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
variable {R α : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] [DecidableEq α]
def image (xs : List α) (A : α → α → ComplexScalar R) (v : α → ComplexScalar R) (i : α) :=
  sumOver xs (fun j => A i j*v j)
theorem oddKernel (xs : List α) (nodup : xs.Nodup) (odd : xs.length % 2 = 1)
    (A : α → α → ComplexScalar R) (skew : ∀ i j, A i j = -A j i) :
    ∃ v, (∃ i ∈ xs, v i≠0) ∧ ∀ i ∈ xs, image xs A v i=0 := by
  suffices strong : ∀ n, ∀ xs : List α, xs.length=n → xs.Nodup → xs.length%2=1 →
      ∀ A : α → α → ComplexScalar R, (∀ i j, A i j = -A j i) →
      ∃ v, (∃ i ∈ xs, v i≠0) ∧ ∀ i ∈ xs, image xs A v i=0 by
    exact strong xs.length xs rfl nodup odd A skew
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs length nodup odd A skew
    have diagonal (i : α) : A i i=0 := by
      have anti := skew i i
      have re := congrArg ComplexScalar.re anti
      have im := congrArg ComplexScalar.im anti
      apply ComplexScalar.ext <;> simp only [re_neg,im_neg,re_zero,im_zero] at * <;> grind only
    by_cases pivot : ∃ p∈xs, ∃ q∈xs, A p q≠0
    · obtain ⟨p,pIn,q,qIn,nonzero⟩ := pivot
      have pq : p≠q := fun h => nonzero (h ▸ diagonal p)
      let first := deleteColumn xs p
      let ys := deleteColumn first q
      have qInFirst : q ∈ first := deleteColumn_mem.mpr ⟨qIn,pq.symm⟩
      have firstND : first.Nodup := nodup.filter _
      have size₁ := (columnSplit xs p (fun _ => (0:ComplexScalar R)) nodup pIn).1
      have size₂ := (columnSplit first q (fun _ => (0:ComplexScalar R)) firstND qInFirst).1
      change first.length+1=xs.length at size₁
      change ys.length+1=first.length at size₂
      have shorter : ys.length< n := by omega
      have odd' : ys.length%2=1 := by omega
      have splitSum (f : α → ComplexScalar R) : sumOver xs f = f p+f q+sumOver ys f := by
        rw [(columnSplit xs p f nodup pIn).2,(columnSplit first q f firstND qInFirst).2]
        grind only
      let s := A p q
      let B (i j : α) := s*A i j + A i p*A q j - A i q*A p j
      have skewB (i j : α) : B i j=-B j i := by
        unfold B
        have a := skew i j
        have b := skew i p
        have c := skew j p
        have d := skew i q
        have e := skew j q
        grind only
      obtain ⟨w,⟨r,hr,hw⟩,zero⟩ := ih ys.length shorter ys rfl (firstND.filter _) odd' B skewB
      let u := image ys A w p
      let v := image ys A w q
      let z (i : α) := if i=p then v else if i=q then -u else s*w i
      have members (j : α) (h : j∈ys) : j∈xs ∧ j≠p ∧ j≠q := by
        have e := deleteColumn_mem.mp h
        have f := deleteColumn_mem.mp e.1
        exact ⟨f.1,f.2,e.2⟩
      have scaleRow (i : α) : sumOver ys (fun j => A i j*z j)=s*image ys A w i := by
        unfold image
        rw [sumOverMulLeft]
        apply sumCongrMem
        intro j hj
        have facts := members j hj
        simp only [z,if_neg facts.2.1,if_neg facts.2.2]
        grind only
      have atP : z p=v := by simp [z]
      have atQ : z q=-u := by simp [z,pq.symm]
      have nz : z r≠0 := by
        have facts := members r hr
        simpa only [z,if_neg facts.2.1,if_neg facts.2.2] using
          ComplexScalar.mul_ne_zero s (w r) nonzero hw
      refine ⟨z,⟨r,(members r hr).1,nz⟩,?_⟩
      intro i hi
      unfold image
      rw [splitSum,atP,atQ,scaleRow]
      by_cases ip : i=p
      · subst i
        rw [diagonal]
        change (0:ComplexScalar R)*v+s*(-u)+s*u=0
        grind only
      by_cases iq : i=q
      · subst i
        rw [diagonal,skew q p]
        change (-s)*v+0*(-u)+s*v=0
        grind only
      have iIn : i∈ys := deleteColumn_mem.mpr ⟨deleteColumn_mem.mpr ⟨hi,ip⟩,iq⟩
      have row := zero i iIn
      have expands : image ys B w i = s*image ys A w i+A i p*v-A i q*u := by
        dsimp only [image,u,v]
        rw [sumOverMulLeft,sumOverMulLeft,sumOverMulLeft,←sumOverAdd,←Compression.sumOverSub]
        apply sumOverCongr
        intro j
        unfold B
        grind only
      rw [expands] at row
      grind only
    · cases xs with
      | nil => simp at odd
      | cons first tail =>
        have one : (1:ComplexScalar R)≠0 := by
          intro e
          have eq := congrArg ComplexScalar.re e
          simp only [re_one,re_zero] at eq
          have lt : (0:R)<1 := Lean.Grind.OrderedRing.zero_lt_one
          grind only
        refine ⟨fun _ => 1,⟨first,List.mem_cons_self,one⟩,?_⟩
        intro i hi
        unfold image
        have allZero (ls : List α) (inXs : ∀ j∈ls, j∈first::tail) :
            sumOver ls (fun j => A i j*1)=0 := by
          induction ls with
          | nil => rfl
          | cons j js ih =>
            have e : A i j=0 := by
              by_cases bad : A i j=0
              · exact bad
              · exact False.elim (pivot ⟨i,hi,j,inXs j List.mem_cons_self,bad⟩)
            change A i j*1+sumOver js _=0
            rw [e,ih (fun a ha => inXs a (List.mem_cons_of_mem j ha))]
            grind only
        exact allZero (first::tail) (fun _ h => h)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] [DecidableEq α] in
private theorem sumConstant (xs : List α) (a : R) :
    sumOver xs (fun _ => a) = (Nat.cast xs.length : R)*a := by
  induction xs with
  | nil => simp [sumOver,Lean.Grind.Semiring.natCast_zero] <;> grind only
  | cons i xs ih =>
    change a+sumOver xs (fun _ => a)=(Nat.cast (xs.length+1):R)*a
    rw [ih,Lean.Grind.Semiring.natCast_succ]
    grind only
omit [DecidableEq α] in
private theorem sumLe (xs : List α) {f g : α → R} (pointwise : ∀ i ∈ xs, f i≤ g i) :
    sumOver xs f≤ sumOver xs g := by
  have nonnegative := Compression.sumOverNonnegative xs (fun i => g i-f i) (fun i hi => by
    have step := pointwise i hi
    grind only)
  rw [Compression.sumOverSub] at nonnegative
  grind only
theorem massLeLengthSubOneOfKernel (xs : List α) (nd : xs.Nodup)
    (A : α → α → ComplexScalar R)
    (contract : ∀ v, sumOver xs (fun i => normSq (image xs A v i))≤ sumOver xs (fun i => normSq (v i)))
    (v : α → ComplexScalar R) (nonzero : ∃ i∈xs, v i≠0) (kernel : ∀ i∈xs, image xs A v i=0) :
    sumOver xs (fun i => sumOver xs (fun j => normSq (A i j))) ≤ (Nat.cast xs.length : R)-1 := by
  let N := sumOver xs (fun j => normSq (v j))
  obtain ⟨r,hr,vr⟩ := nonzero
  have positive : 0< N := by
    unfold N
    rw [(columnSplit xs r _ nd hr).2]
    have rest := Compression.sumOverNonnegative (deleteColumn xs r) (fun i => normSq (v i))
      (fun i _ => normSq_nonnegative (v i))
    have atR := normSq_positive (v r) vr
    grind only
  let projected (i j : α) := (if i=j then ofReal N else 0)-ComplexScalar.star (v i)*v j
  have projectedImage (i : α) (hi : i∈xs) (a : α) (ha : a∈xs) :
      image xs A (projected i) a=ofReal N*A a i := by
    unfold image
    have eq (j : α) : A a j*projected i j =
        (if i=j then ofReal N*A a j else 0)-ComplexScalar.star (v i)*(A a j*v j) := by
      unfold projected
      split <;> grind only
    rw [sumOverCongr xs eq,Compression.sumOverSub,←sumOverMulLeft,
      ExteriorPauliBase.sumOnIndex xs i (fun j => ofReal N*A a j) nd hi]
    change _ - ComplexScalar.star (v i)*image xs A v a=_
    rw [kernel a ha]
    grind only
  have projectedNorm (i : α) (hi : i∈xs) :
      sumOver xs (fun j => normSq (projected i j))=N^2-N*normSq (v i) := by
    have eq (j : α) : normSq (projected i j) =
        (if i=j then N^2-2*N*normSq (v i) else 0)+normSq (v i)*normSq (v j) := by
      unfold projected
      by_cases equal : i=j
      · subst j
        simp only [ite_true,ComplexScalar.star_mul_self,normSq,re_sub,im_sub,re_ofReal,im_ofReal]
        grind only
      · simp only [if_neg equal]
        have neg : normSq ((0 : ComplexScalar R)-ComplexScalar.star (v i)*v j)=normSq (ComplexScalar.star (v i)*v j) := by
          simp only [normSq,re_sub,im_sub,re_zero,im_zero]
          grind only
        rw [neg,normSq_mul,normSq_star]
        grind only
    rw [sumOverCongr xs eq,sumOverAdd,←sumOverMulLeft,
      ExteriorPauliBase.sumOnIndex xs i (fun _ => N^2-2*N*normSq (v i)) nd hi]
    change N^2-2*N*normSq (v i)+normSq (v i)*N=_
    grind only
  have each (i : α) (hi : i∈xs) :
      N^2 * sumOver xs (fun a => normSq (A a i)) ≤ N^2-N*normSq (v i) := by
    have h := contract (projected i)
    rw [projectedNorm i hi] at h
    rw [sumCongrMem xs _ (fun a => normSq (ofReal N*A a i)) (fun a ha => by
      rw [projectedImage i hi a ha])] at h
    simp only [normSq_mul,normSq_ofReal,←sumOverMulLeft] at h
    exact h
  have added := sumLe xs each
  rw [←sumOverMulLeft,Compression.sumOverSub,sumConstant,←sumOverMulLeft] at added
  change N^2*sumOver xs (fun i => sumOver xs (fun a => normSq (A a i))) ≤
    (Nat.cast xs.length:R)*N^2-N*N at added
  rw [sumOverSwap] at added
  by_cases bound : sumOver xs (fun i => sumOver xs (fun j => normSq (A i j))) ≤
      (Nat.cast xs.length:R)-1
  · exact bound
  · have above : (Nat.cast xs.length:R)-1 <
        sumOver xs (fun i => sumOver xs (fun j => normSq (A i j))) := by grind only
    have squarePositive : 0< N^2 := by
      have := Lean.Grind.OrderedRing.mul_pos positive positive
      grind only
    have contradiction := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left above squarePositive
    grind only
theorem massLeLengthSubOne (xs : List α) (nd : xs.Nodup) (odd : xs.length%2=1)
    (A : α → α → ComplexScalar R) (skew : ∀ i j, A i j = -A j i)
    (contraction : ∀ v, sumOver xs (fun i => normSq (image xs A v i))≤ sumOver xs (fun i => normSq (v i))) :
    sumOver xs (fun i => sumOver xs (fun j => normSq (A i j))) ≤ (Nat.cast xs.length : R)-1 := by
  obtain ⟨v, hv, kills⟩ := oddKernel xs nd odd A skew
  exact massLeLengthSubOneOfKernel xs nd A contraction v hv kills
end RankSeven.OddSkewContraction
end

section
namespace RankSeven.UpperPairPfaffian
open Lean.Grind Pauli ComplexScalar ExteriorPauliBase GenericExteriorKernel FourCopySectors
open PhysicalCutCapacities JointProbePayment
open PauliPairContraction (image normSum)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
theorem wordSkew {n : Nat} (p : Word n) (hp : p ∈ MixedDefect.oddWords n) (x y : Basis n) :
    wordEntry (imaginaryUnit (R:=R)) p y x = -wordEntry imaginaryUnit p x y := by
  have s : (wordSign p : ComplexScalar R) = -1 := by
    rw [MixedDefect.oddWordTransposeSign,(List.mem_filter.mp hp).2]; rfl
  rw [wordEntryTranspose imaginaryUnit p y x,s]; grind only
private theorem signedMatching {C α : Type} [Lean.Grind.CommRing C] (M : α → α → C)
    (sk : ∀ i j, M j i = -M i j) (a b c d : α) :
    act (coefficient .antisymmetric) (fun t => M t.1.1 t.1.2*M t.2.1 t.2.2) ((a,b),c,d) =
      8*(M a b*M c d-M a c*M b d+M a d*M b c) := by
  let plus : C := Int.cast (1:Int)
  let minus : C := Int.cast (-1:Int)
  have op : plus = 1 := Lean.Grind.Ring.intCast_one
  have om : minus = -1 := by change Int.cast (R:=C) (-(1:Int)) = -1; rw [Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]
  change plus*(M a b*M c d)+(minus*(M a b*M d c)+(minus*(M a c*M b d)+(plus*(M a c*M d b)+(plus*(M a d*M b c)+(minus*(M a d*M c b)+(minus*(M b a*M c d)+(plus*(M b a*M d c)+(plus*(M b c*M a d)+(minus*(M b c*M d a)+(minus*(M b d*M a c)+(plus*(M b d*M c a)+(plus*(M c a*M b d)+(minus*(M c a*M d b)+(minus*(M c b*M a d)+(plus*(M c b*M d a)+(plus*(M c d*M a b)+(minus*(M c d*M b a)+(minus*(M d a*M b c)+(plus*(M d a*M c b)+(plus*(M d b*M a c)+(minus*(M d b*M c a)+(minus*(M d c*M a b)+(plus*(M d c*M b a)+(0)))))))))))))))))))))))) = _
  rw [op,om,sk a b,sk a c,sk a d,sk b c,sk b d,sk c d]
  grind only
private theorem ofReal_mul (a b : R) : ofReal (a*b)=ofReal a*ofReal b := by apply ComplexScalar.ext <;> simp <;> grind only
theorem physicalColumnPfaffian {n : Nat} (half : R) (unit : 2*half=1)
    (p : Word n) (hp : p∈MixedDefect.oddWords n) (a b c d : Basis n) :
    let M := wordEntry (imaginaryUnit (R:=R)) p
    WedgeSquareIntertwiner.wedgeSquareColumn half p ((a,b),c,d) =
      ofReal (2*half^n)*(M a b*M c d-M a c*M b d+M a d*M b c) := by
  let h := ofReal half
  have two : (2:ComplexScalar R)*h=1 := by
    change ofReal (2:R)*ofReal half=ofReal (1:R); rw [←ofReal_mul,unit]
  have coef : h^(n+2)*8=ofReal (2*half^n) := by
    rw [Lean.Grind.Semiring.pow_add,ofReal_mul,PhysicalPairedReduction.realEmbeddingPow]
    change h^n*h^2*8=2*h^n
    have sq := congrArg (fun z : ComplexScalar R => z*z) two
    change 2*h*(2*h)=1*1 at sq
    grind only
  change h^(n+2)*(act (coefficient .antisymmetric) (fun t =>
    wordEntry imaginaryUnit p t.1.1 t.1.2*wordEntry imaginaryUnit p t.2.1 t.2.2) ((a,b),c,d))=_
  rw [signedMatching _ (wordSkew p hp),←coef]; grind only
private theorem pairSum {C α β : Type} [Lean.Grind.CommRing C] (xs : List α) (ys : List β) (f : α×β→ C) :
    sumOver (productIndices xs ys) f=sumOver xs (fun i => sumOver ys (fun j => f (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
def pauliLeg {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) (t : Basis n) (i : Fin 7) :=
  sumOver (qubitIndices n) (fun a => ComplexScalar.star (A a i)*wordEntry imaginaryUnit p a t)
def pair {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) (i j : Fin 7) :=
  ComplexScalar.star (pairAmplitude A p i j)
theorem pairFromLeg {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) (i j : Fin 7) :
    sumOver (qubitIndices n) (fun t => ComplexScalar.star (A t j)*pauliLeg A p t i)=pair A p i j := by
  unfold pair pairAmplitude PhysicalMixedFrame.pairs pauliLeg
  simp only [pairSum,ComplexExterior.starSumOver,ComplexScalar.star_mul,PhysicalMixedFrame.dual,ComplexPauliMoment.wordHermitian,sumOverMulLeft]
  rw [sumOverSwap]; apply sumOverCongr; intro a; apply sumOverCongr; intro b; grind only
private theorem threeSum {C α : Type} [Lean.Grind.CommRing C] (xs : List α) (f g h : α → C)
    (P : α → α → C) (t : α) :
    sumOver xs (fun a => sumOver xs (fun b => sumOver xs (fun c =>
      (f a*g b*h c)*(P a b*P c t-P a c*P b t+P a t*P b c)))) =
      (sumOver xs (fun a => f a*sumOver xs (fun b => g b*P a b)))*(sumOver xs (fun c => h c*P c t))-
      (sumOver xs (fun a => f a*sumOver xs (fun c => h c*P a c)))*(sumOver xs (fun b => g b*P b t))+
      (sumOver xs (fun b => g b*sumOver xs (fun c => h c*P b c)))*(sumOver xs (fun a => f a*P a t)) := by
  let A a b c := (f a*g b*h c)*(P a b*P c t)
  let B a b c := (f a*g b*h c)*(P a c*P b t)
  let D a b c := (f a*g b*h c)*(P a t*P b c)
  have re (a b c : α) : (f a*g b*h c)*(P a b*P c t-P a c*P b t+P a t*P b c)=A a b c-B a b c+D a b c := by dsimp [A,B,D]; grind only
  simp only [re,sumOverAdd,Compression.sumOverSub]
  congr 1
  · congr 1
    · conv => lhs; arg 2; intro a; rw [sumOverSwap]
      conv => lhs; rw [sumOverSwap]
      simp only [sumOverMulRight,sumOverMulLeft]; apply sumOverCongr; intro c; apply sumOverCongr; intro a; apply sumOverCongr; intro b; dsimp [A]; grind only
    · conv => lhs; rw [sumOverSwap]
      simp only [sumOverMulRight,sumOverMulLeft]; apply sumOverCongr; intro b; apply sumOverCongr; intro a; apply sumOverCongr; intro c; dsimp [B]; grind only
  · simp only [sumOverMulRight,sumOverMulLeft]; apply sumOverCongr; intro a; apply sumOverCongr; intro b; apply sumOverCongr; intro c; dsimp [D]; grind only
theorem anchoredLeg {n : Nat} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (p : Word n) (hp : p∈MixedDefect.oddWords n) (i j l : Fin 7) (t : Basis n) :
    leg half A ((i,j),l) t p = ofReal (2*half^n)*
      (pair A p i j*pauliLeg A p t l-pair A p i l*pauliLeg A p t j+pair A p j l*pauliLeg A p t i) := by
  let L := qubitIndices n
  let P := wordEntry (imaginaryUnit (R:=R)) p
  let f (i : Fin 7) (a : Basis n) := ComplexScalar.star (A a i)
  have pairs (r s : Fin 7) : pair A p r s=sumOver L (fun a => f r a*sumOver L (fun b => f s b*P a b)) := by
    rw [←pairFromLeg]; unfold pauliLeg; rw [sumOverCongr L (g:=fun t => sumOver L (fun a => f r a*(f s t*P a t))) (fun t => by
      rw [sumOverMulLeft]; apply sumOverCongr; intro a; dsimp [f,P]; grind only),sumOverSwap]
    simp only [sumOverMulLeft]
  change sumOver (triples L) (fun z => ComplexScalar.star (tensorThree A z ((i,j),l))*WedgeSquareIntertwiner.wedgeSquareColumn half p (extend z t))=_
  unfold triples
  simp only [pairSum,tensorThree,extend,ComplexScalar.star_mul,physicalColumnPfaffian half unit p hp]
  have re (a b c : Basis n) : (f i a*f j b*f l c)*(ofReal (2*half^n)*(P a b*P c t-P a c*P b t+P a t*P b c)) =
    ofReal (2*half^n)*((f i a*f j b*f l c)*(P a b*P c t-P a c*P b t+P a t*P b c)) := by grind only
  change sumOver L (fun a => sumOver L (fun b => sumOver L (fun c => (f i a*f j b*f l c)*(ofReal (2*half^n)*(P a b*P c t-P a c*P b t+P a t*P b c)))))=_
  simp only [re,←sumOverMulLeft,threeSum,pairs,pauliLeg]
  rfl
private theorem negStar (u : ComplexScalar R) : ComplexScalar.star (-u) = -ComplexScalar.star u := by apply ComplexScalar.ext <;> simp
theorem pairSkew {n} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) (hp : p∈MixedDefect.oddWords n) (i j : Fin 7) :
    pair A p j i= -pair A p i j := by unfold pair; rw [PauliPairContraction.amplitudeSkew A p hp i j,negStar]
theorem anchoredColumn {n} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (p : Word n) (hp : p∈MixedDefect.oddWords n) (i j l m : Fin 7) :
    columnCoef half A ((i,j),l,m) p = ofReal (2*half^n)*
      (pair A p i j*pair A p l m-pair A p i l*pair A p j m+pair A p j l*pair A p i m) := by
  change columnCoef half A (extend ((i,j),l) m) p = _
  rw [coefficientFromLeg half A ((i,j),l) m p]
  simp only [anchoredLeg half unit A p hp]
  have f (t : Basis n) : ComplexScalar.star (A t m)*(ofReal (2*half^n)*(pair A p i j*pauliLeg A p t l-pair A p i l*pauliLeg A p t j+pair A p j l*pauliLeg A p t i)) =
      ofReal (2*half^n)*(pair A p i j*(ComplexScalar.star (A t m)*pauliLeg A p t l)-pair A p i l*(ComplexScalar.star (A t m)*pauliLeg A p t j)+pair A p j l*(ComplexScalar.star (A t m)*pauliLeg A p t i)) := by grind only
  simp only [f,←sumOverMulLeft,sumOverAdd,Compression.sumOverSub,pairFromLeg]
theorem anchoredSkew {n} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (p : Word n) (hp : p∈MixedDefect.oddWords n) (i j : Fin 7) :
    columnCoef half A ((0,1),i,j) p = -columnCoef half A ((0,1),j,i) p := by
  rw [anchoredColumn half unit A p hp,anchoredColumn half unit A p hp,pairSkew A p hp j i]
  grind only
end RankSeven.UpperPairPfaffian
end

section
namespace RankSeven.PauliMatchingPrices
open Lean.Grind Pauli JointProbePayment JointProbeGram
open SectorDefectAccounting (wedgePairs)
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
abbrev Edges := Fin 7 → Fin 7 → R
inductive OddSet | headThree | splitThree | headFive | allSeven
def OddSet.labels : OddSet → List (Fin 7)
  | .headThree => [0,1,2]
  | .splitThree => [0,1,3]
  | .headFive => [0,1,2,3,4]
  | .allSeven => [0,1,2,3,4,5,6]
def OddSet.cap : OddSet → R
  | .headThree => 1
  | .splitThree => 1
  | .headFive => 2
  | .allSeven => 3
def mass (x : Edges (R:=R)) (edges : List (Fin 7×Fin 7)) := sumOver edges (fun e => x e.1 e.2)
def OddRows (x : Edges (R:=R)) : Prop := ∀ s : OddSet, mass x (wedgePairs s.labels) ≤ s.cap
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem sumAppend {α : Type} (xs ys : List α) (f : α → R) :
    sumOver (xs++ys) f=sumOver xs f+sumOver ys f := by
  induction xs with
  | nil => simp [sumOver]; grind only
  | cons a xs ih => simp only [sumOver,List.cons_append,List.map_cons,List.sum_cons] at *; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem doubleMass (xs : List (Fin 7)) (x : Edges (R:=R)) (sym : ∀ i j,x j i=x i j) (zero : ∀ i,x i i=0) :
    sumOver xs (fun i => sumOver xs (fun j => x j i))=2*mass x (wedgePairs xs) := by
  induction xs with
  | nil => simp [wedgePairs,mass,sumOver]; grind only
  | cons a xs ih =>
    change x a a+sumOver xs (fun j => x j a)+sumOver xs (fun i => x a i+sumOver xs (fun j => x j i))=_
    rw [sumOverAdd,ih,zero a]
    have t : sumOver xs (fun j => x j a)=sumOver xs (x a) := sumOverCongr _ (fun j => sym a j)
    change _=2*sumOver (wedgePairs (a::xs)) (fun e => x e.1 e.2)
    rw [wedgePairs,sumAppend,t]
    change _=2*(sumOver (xs.map (fun b => (a,b))) (fun e => x e.1 e.2)+mass x (wedgePairs xs))
    have e : sumOver (xs.map (fun b => (a,b))) (fun e => x e.1 e.2)=sumOver xs (x a) := by
      simp only [sumOver,List.map_map,Function.comp_def]
    rw [e]; grind only
theorem physicalOddCapacity {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (p : Word n) (hp : p∈MixedDefect.oddWords n)
    (keep : Fin 7 → Bool) (odd : ((List.finRange 7).filter keep).length%2=1) :
    let xs := (List.finRange 7).filter keep
    2*mass (pairWeight A p) (wedgePairs xs)≤(Nat.cast xs.length:R)-1 := by
  let xs := (List.finRange 7).filter keep
  let H (i j : Fin 7) := pairAmplitude A p j i
  have sym (i j : Fin 7) : H i j= -H j i := PauliPairContraction.amplitudeSkew A p hp i j
  have c := OddSkewContraction.massLeLengthSubOne xs ((List.nodup_finRange 7).filter _) odd H sym
    (fun v => PauliPairContraction.subsetContraction A orth p keep v)
  have diag (i : Fin 7) : pairWeight A p i i=0 := by
    have z := sym i i
    have x := congrArg ComplexScalar.re z; have y := congrArg ComplexScalar.im z
    change (H i i).re= -(H i i).re at x; change (H i i).im= -(H i i).im at y
    have zero (v : R) (h : v= -v) : v=0 := by grind
    change (H i i).re^2+(H i i).im^2=0
    rw [zero _ x,zero _ y]; grind only
  change sumOver xs (fun i => sumOver xs (fun j => pairWeight A p j i))≤_ at c
  rw [doubleMass xs _ (fun i j => PauliPairContraction.pairWeightSymm A p hp j i) diag] at c
  exact c
theorem physicalOddRows {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (p : Word n) (hp : p∈MixedDefect.oddWords n) :
    OddRows (pairWeight A p) := by
  intro s
  let keep (i : Fin 7) := s.labels.contains i
  have labels : (List.finRange 7).filter keep=s.labels := by cases s <;> decide
  have odd : ((List.finRange 7).filter keep).length%2=1 := by rw [labels]; cases s <;> decide
  have e := physicalOddCapacity A orth p hp keep odd
  dsimp only at e; rw [labels] at e
  have cap : (Nat.cast s.labels.length:R)-1=2*s.cap := by
    cases s <;> simp only [OddSet.labels,OddSet.cap,List.length_cons,List.length_nil,
      Lean.Grind.Semiring.natCast_succ,Lean.Grind.Semiring.natCast_zero] <;> grind only
  rw [cap] at e; grind only
end RankSeven.PauliMatchingPrices
end
section
namespace RankSeven.WeightedProbeShift
open Lean.Grind Pauli ComplexScalar JointProbePayment JointProbeGram PauliMatchingPrices
open MixedDefect (oddWords)
open PhysicalDefectAssembly (pairedState pairedDensity)
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
structure Payment (R : Type) where
  kappa : R
  kappaOne : R
  cross : R
  emptyMass : R
  sixMass : R
  highest : R
  shared : R
def physicalPayment (half : R) (h2 : 2*half=1) (k : Nat)
    (A : Basis (k+3) → Fin 7 → ComplexScalar R) (mu : Fin 7 → R) : Payment R :=
  let t := fun i => (mu i)^2
  let E := PhysicalCompressionEffect.physicalEntries half h2 k A
  let W i := ProjectedProbeOverlap.weightedFourWedge 0 i t (fun w => E.realPart w w)
  let p1 := fun p => pairWeight A p 0 1
  let p := fun w => p1 w+pairWeight A w 0 2
  let κ := oddAverage half (fun w => p w*(1-p w))
  let κ1 := oddAverage half (fun w => p1 w*(1-p1 w))
  let cross := oddAverage half (fun w => p1 w*(1-p w))
  let empty := oddAverage half (fun w => p w*(1-p w-pairWeight A w 1 2))
  let six := oddAverage half (fun w => p w*sixVertexMass A w)
  ⟨κ,κ1,cross,empty,six,W 1-referencePair t+leadingGap t*κ1,
    W 1+W 2-referenceShared t+sharedGap t*κ+leadingGap t*cross+emptyGap t*empty-tailGap t*(six-5)⟩
private theorem averageNonnegative (half : R) (h2 : 2*half=1) {n : Nat} (f : Word n → R)
    (hf : ∀ p∈oddWords n,0≤ f p) : 0≤ oddAverage half f := by
  have hh : 0≤ half := by grind only
  have pos (m : Nat) : 0≤ half^m := by
    induction m with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_le_one
    | succ m ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih hh
  exact Lean.Grind.OrderedRing.mul_nonneg (by have := pos n; grind only) (Compression.sumOverNonnegative (oddWords n) f hf)
private theorem averageLe (half : R) (h2 : 2*half=1) {n : Nat} (f g : Word n → R)
    (h : ∀ p∈oddWords n, f p≤ g p) : oddAverage half f≤ oddAverage half g := by
  have e := averageNonnegative half h2 (fun p => g p-f p) (fun p hp => by have := h p hp; grind only)
  unfold oddAverage at *; rw [Compression.sumOverSub] at e; grind only
theorem leadingTriangle {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (p : Word n) (hp : p∈oddWords n) :
    pairWeight A p 0 1+pairWeight A p 0 2+pairWeight A p 1 2≤1 := by
  have e := physicalOddRows A orth p hp .headThree
  have l : SectorDefectAccounting.wedgePairs OddSet.headThree.labels=[(0,1),(0,2),(1,2)] := by decide
  simp only [mass,l,OddSet.cap,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at e
  grind only
theorem physicalMomentOrder (half : R) (h2 : 2*half=1) (k : Nat)
    (A : Basis (k+3) → Fin 7 → ComplexScalar R) (mu : Fin 7 → R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    let M := physicalPayment half h2 k A mu
    0≤ M.cross ∧ M.cross≤ M.kappa ∧ M.cross≤ M.kappaOne ∧ 0≤ M.emptyMass := by
  let os := oddWords (k+3)
  let P1 p := pairWeight A p 0 1
  let P2 p := pairWeight A p 0 2
  let P p := P1 p+P2 p
  let T p := pairWeight A p 1 2
  have h1 (p) : 0≤ P1 p := normSq_nonnegative _
  have h2' (p) : 0≤ P2 p := normSq_nonnegative _
  have hm (p) : 0≤ T p := normSq_nonnegative _
  have v (p) (hp : p∈os) : 0≤ P p ∧ 0≤1-P p ∧ P1 p≤ P p ∧ 0≤1-P p-T p := by
    have tr := leadingTriangle A orth p hp
    change P1 p+P2 p+T p≤1 at tr
    have := h1 p; have := h2' p; have := hm p; dsimp only [P]; grind only
  refine ⟨averageNonnegative half h2 _ (fun p hp => Lean.Grind.OrderedRing.mul_nonneg (h1 p) (v p hp).2.1),?_,?_,?_⟩
  · apply averageLe half h2; intro p hp
    exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (v p hp).2.2.1 (v p hp).2.1
  · apply averageLe half h2; intro p hp
    exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (by have := (v p hp).2.2.1; grind only) (h1 p)
  · exact averageNonnegative half h2 _ (fun p hp => Lean.Grind.OrderedRing.mul_nonneg (v p hp).1 (v p hp).2.2.2)
end RankSeven.WeightedProbeShift
end

section
namespace RankSeven.SlaterUnionBound
open Lean.Grind Pauli ComplexScalar
open PhysicalPairedReduction (dagger)
open PauliPairContraction (image normSum)
variable {R α β γ : Type} [Lean.Grind.CommRing R]
abbrev Mx (α R : Type) := α → α → ComplexScalar R
def ident [DecidableEq α] (i j : α) : ComplexScalar R := if i=j then 1 else 0
def Gram (G : Mx α R) : Prop :=
  ∃ (ι : Type) (rows : List ι) (F : ι → α → ComplexScalar R),G=matMul rows (dagger F) F
def energy (xs : List α) (M : Mx α R) (z : α → ComplexScalar R) :=
  let Z (i : α) (_ : Unit) := z i
  (matMul xs (dagger Z) (matMul xs M Z) () ()).re
private theorem reSum {a : Type} (xs : List a) (f : a → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons u xs ih => change (f u+sumOver xs f).re=_; rw [re_add,ih]; rfl
theorem energyGram {a : Type} (xs : List α) (rows : List a) (F : a → α → ComplexScalar R) (z : α → ComplexScalar R) :
    energy xs (matMul rows (dagger F) F) z=normSum rows (image xs F z) := by
  let Z (i : α) (_ : Unit) := z i
  let V := matMul xs F Z
  have e : matMul xs (dagger Z) (matMul xs (matMul rows (dagger F) F) Z)=matMul rows (dagger V) V := by
    unfold V; rw [PhysicalPairedReduction.daggerProduct]; simp only [matMulAssoc]
  unfold energy; change (matMul xs (dagger Z) (matMul xs (matMul rows (dagger F) F) Z) () ()).re=_
  rw [e]; change (sumOver rows (fun a => ComplexScalar.star (V a ())*V a ())).re=_
  rw [reSum]; simp only [re_star_mul_self]; rfl
theorem energyNonnegative [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (xs : List α) {M : Mx α R} (gram : Gram M) (z : α → ComplexScalar R) : 0≤ energy xs M z := by
  obtain ⟨a,rows,F,rfl⟩ := gram; rw [energyGram]
  exact Compression.sumOverNonnegative rows _ (fun i _ => normSq_nonnegative _)
private theorem ifIndex [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀ i,i∈xs) (i : α) (f : α→ ComplexScalar R) :
    sumOver xs (fun j => ident i j*f j)=f i := by
  rw [←ExteriorPauliBase.sumOnIndex xs i f nd (full i)]
  apply sumOverCongr; intro j; by_cases h : i=j <;> simp only [ident,h,ite_true,ite_false,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul]
theorem energyEigen (xs : List α) (M : Mx α R) (z : α → ComplexScalar R) (c : ComplexScalar R)
    (eigen : ∀ i∈xs, z i≠0 → image xs M z i=z i*c) :
    energy xs M z=normSum xs z*c.re := by
  unfold energy; change (sumOver xs (fun i => ComplexScalar.star (z i)*image xs M z i)).re=_
  rw [reSum]
  change _=sumOver xs (fun i => normSq (z i))*c.re
  rw [sumOverMulRight]
  unfold sumOver; congr 1; apply List.map_congr_left; intro i hi
  by_cases h : z i=0
  · rw [h,normSq_zero]; simp only [Lean.Grind.Semiring.zero_mul]
    have e : ComplexScalar.star (0:ComplexScalar R)=0 := by apply ComplexScalar.ext <;> simp <;> grind only
    rw [e,Lean.Grind.Semiring.zero_mul,re_zero]
  · rw [eigen i hi h,←Lean.Grind.Semiring.mul_assoc,ComplexScalar.star_mul_self]
    simp only [re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul]; grind only
theorem energyIdentity [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀ i,i∈xs) (z : α → ComplexScalar R) :
    energy xs ident z=normSum xs z := by
  have h := energyEigen xs ident z 1 (fun i _ _ => (ifIndex xs nd full i z).trans (Lean.Grind.Semiring.mul_one _).symm)
  simpa only [re_one,Lean.Grind.Semiring.mul_one] using h
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.SlaterUnionBound
end

section
namespace RankSeven.PhysicalOddLeakage
open Lean.Grind Pauli ComplexScalar SlaterUnionBound
open PhysicalPairedReduction (dagger)
open PauliPairContraction (image normSum)
open PhysicalCompressionEffect (OrthonormalFrame)
variable {R α β γ : Type} [Lean.Grind.CommRing R]
def word {n : Nat} (p : Word n) := wordEntry (imaginaryUnit (R:=R)) p
def compression {n m : Nat} (A : Basis n → Fin m → ComplexScalar R) (p : Word n) :=
  let xs := qubitIndices n
  matMul xs (dagger A) (matMul xs (word p) A)
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.PhysicalOddLeakage
end

section
namespace RankSeven.HeadPauliFourier
open Lean.Grind Pauli ComplexScalar SymmetricDefect
open PhysicalMixedFrame (pairs Pair)
open JointProbePayment (pairWeight pairAmplitude)
variable {R C α β : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
def element {n : Nat} (x y : Basis n → ComplexScalar R) (p : Word n) :=
  sumOver (pairs n) (fun e => (ComplexScalar.star (x e.1)*y e.2)*wordEntry imaginaryUnit p e.1 e.2)
private theorem sumPairs (xs : List α) (ys : List β) (f : α×β → C) :
    sumOver (productIndices xs ys) f=sumOver xs (fun i => sumOver ys (fun j => f (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
theorem elementFrame {n m : Nat} (A : Basis n → Fin m → ComplexScalar R) (p : Word n) (i j : Fin m) :
    element (fun x => A x i) (fun x => A x j) p=PhysicalOddLeakage.compression A p i j := by
  unfold element pairs; rw [sumPairs]; apply sumOverCongr; intro a
  change _=ComplexScalar.star (A a i)*sumOver (qubitIndices n) (fun b => wordEntry imaginaryUnit p a b*A b j)
  rw [sumOverMulLeft]; apply sumOverCongr; intro b
  change ComplexScalar.star (A a i)*A b j*wordEntry imaginaryUnit p a b=ComplexScalar.star (A a i)*(wordEntry imaginaryUnit p a b*A b j)
  grind only
def expectation {n : Nat} (x : Basis n → ComplexScalar R) (p : Word n) := (element x x p).re
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.HeadPauliFourier
end
section
namespace RankSeven.HeavyPauliGroup
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeadPauliFourier
open PhysicalCompressionEffect (OrthonormalFrame)
variable {R α : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
structure MaximalFamily (n : Nat) where
  labels : List (Word n)
  nodup : labels.Nodup
  criterion : ∀ p : Word n, p∈labels ↔ ∀ q∈labels,anti p q=false
private def Commutes (xs : List (Word n)) := ∀ p∈xs,∀ q∈xs,anti p q=false
private theorem extend (candidates seed : List (Word n)) (nd : seed.Nodup) (comm : Commutes seed) :
    ∃ xs : List (Word n),xs.Nodup ∧ Commutes xs ∧ seed⊆xs ∧
      ∀ p∈candidates,(∀ q∈xs,anti p q=false) → p∈xs := by
  classical
  induction candidates generalizing seed with
  | nil => exact ⟨seed,nd,comm,fun _ h => h,by simp⟩
  | cons a cs ih =>
    by_cases existing : a∈seed
    · obtain ⟨xs,n,c,sub,full⟩ := ih seed nd comm
      refine ⟨xs,n,c,sub,?_⟩; intro p hp h
      exact (List.mem_cons.mp hp).elim (fun eq => eq ▸ sub existing) (fun inCs => full p inCs h)
    · by_cases ok : ∀ q∈seed,anti a q=false
      · have pair : Commutes (a::seed) := by
          intro p hp q hq
          cases List.mem_cons.mp hp with
          | inl e =>
            subst p; cases List.mem_cons.mp hq with
            | inl e => subst q; exact antiSelf a
            | inr h => exact ok q h
          | inr h =>
            cases List.mem_cons.mp hq with
            | inl e => subst q; rw [antiSymm]; exact ok p h
            | inr j => exact comm p h q j
        obtain ⟨xs,n,c,sub,full⟩ := ih (a::seed) (List.nodup_cons.mpr ⟨existing,nd⟩) pair
        refine ⟨xs,n,c,fun _ h => sub (List.mem_cons_of_mem _ h),?_⟩; intro p hp h
        exact (List.mem_cons.mp hp).elim (fun eq => eq ▸ sub List.mem_cons_self) (fun inCs => full p inCs h)
      · obtain ⟨xs,n,c,sub,full⟩ := ih seed nd comm
        refine ⟨xs,n,c,sub,?_⟩; intro p hp h
        cases List.mem_cons.mp hp with
        | inl eq => subst p; exact False.elim (ok fun q hq => h q (sub hq))
        | inr j => exact full p j h
theorem maximalExtension (seed : List (Word n)) (nd : seed.Nodup)
    (commute : ∀ p∈seed,∀ q∈seed,anti p q=false) :
    ∃ G : MaximalFamily n, seed⊆G.labels := by
  obtain ⟨xs,nodup,cs,subs,full⟩ := extend (words n) seed nd commute
  exact ⟨⟨xs,nodup,fun p => ⟨cs p,full p (AntiPairIncidence.wordsComplete p)⟩⟩,subs⟩
theorem zeroMem (G : MaximalFamily n) : unitWord n∈G.labels :=
  (G.criterion _).mpr (fun p _ => by rw [antiSymm,antiZero])
theorem addMem (G : MaximalFamily n) (a b : Word n) (ha : a∈G.labels) (hb : b∈G.labels) :
    wordAdd a b∈G.labels := by
  apply (G.criterion _).mpr; intro q hq; rw [antiAddLeft,(G.criterion a).mp ha q hq,(G.criterion b).mp hb q hq]; rfl
theorem shiftPerm (G : MaximalFamily n) (a : Word n) (ha : a∈G.labels) :
    (G.labels.map (fun v => wordAdd v a)).Perm G.labels := by
  let f v := wordAdd v a
  have inj (v w : Word n) (h : f v=f w) : v=w := by
    have e := congrArg (fun u => wordAdd u a) h
    simpa only [f,wordAddCancel] using e
  have nd : (G.labels.map f).Nodup := List.Pairwise.map f (fun v w (ne : v≠w) e => ne (inj v w e)) G.nodup
  have equiv (v : Word n) : v∈G.labels.map f ↔ v∈G.labels := by
    refine ⟨?_,?_⟩
    · intro h; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h; exact addMem G w a hw ha
    · intro h; exact List.mem_map.mpr ⟨f v,addMem G v a h ha,wordAddCancel v a⟩
  change (G.labels.map f).Perm G.labels
  apply List.perm_iff_count.mpr; intro v; rw [nd.count,G.nodup.count]; simp only [equiv]
private theorem sumPerm {xs ys : List α} (p : xs.Perm ys) (f : α → R) : sumOver xs f=sumOver ys f := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (fun z => f a+z) ih
  | swap a b xs => change f b+(f a+_)=f a+(f b+_); grind only
  | trans _ _ ih jh => exact ih.trans jh
theorem groupSumShift (G : MaximalFamily n) (a : Word n) (ha : a∈G.labels) (f : Word n → R) :
    sumOver G.labels (fun v => f (wordAdd v a))=sumOver G.labels f := by
  simpa only [sumOver,List.map_map,Function.comp_def] using sumPerm (shiftPerm G a ha) f
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
private theorem ones (xs : List α) : sumOver xs (fun _ => (1:R))=Nat.cast xs.length := by
  induction xs with
  | nil => change 0=Nat.cast 0; rw [Lean.Grind.Semiring.natCast_zero]
  | cons a xs ih => change 1+sumOver xs _=Nat.cast (xs.length+1); rw [ih,Lean.Grind.Semiring.natCast_succ]; grind only
theorem characterSum [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (G : MaximalFamily n) (p : Word n) :
    sumOver G.labels (fun q => (chi p q:R))=if p∈G.labels then Nat.cast G.labels.length else 0 := by
  by_cases h : p∈G.labels
  · rw [if_pos h,←ones]
    unfold sumOver; congr 1; apply List.map_congr_left; intro q hq
    have a := (G.criterion p).mp h q hq; simp only [chi,a,phase,Bool.false_eq_true,ite_false]
  · rw [if_neg h]
    have witness : ∃q∈G.labels,anti p q=true := by
      apply Classical.byContradiction; intro no; apply h; apply (G.criterion p).mpr; intro q hq
      cases c : anti p q with
      | false => rfl
      | true => exact False.elim (no ⟨q,hq,c⟩)
    obtain ⟨q,hq,eq⟩ := witness
    have moved := groupSumShift G q hq (fun v => (chi p v:R))
    have s (v : Word n) : chi p (wordAdd v q)=(-1:R)*chi p v := by
      simp only [chi,antiAddRight,eq]; cases anti p v <;> simp [phase] <;> grind only
    rw [sumOverCongr _ s,←sumOverMulLeft] at moved; grind only
private theorem filterSum {δ : Type} (xs : List δ) (f : δ → R) (pred : δ → Bool) :
    sumOver (xs.filter pred) f=sumOver xs (fun a => if pred a then f a else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.filter_cons]; cases e : pred a <;> simp [e,sumOver] at ih ⊢ <;> grind only
theorem sumMembership (G : MaximalFamily n) (f : Word n → R) :
    sumOver (words n) (fun p => if p∈G.labels then f p else 0)=sumOver G.labels f := by
  let pred (p : Word n) := decide (p∈G.labels)
  have perm : ((words n).filter pred).Perm G.labels := by
    have nd : ((words n).filter pred).Nodup := (MixedDefect.allWordsNodup n).filter pred
    apply List.perm_iff_count.mpr; intro v
    rw [nd.count,G.nodup.count]
    simp [pred,AntiPairIncidence.wordsComplete]
  rw [←sumPerm perm f,filterSum]; simp [pred]
theorem cardinalSquared [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (G : MaximalFamily n) : (Nat.cast G.labels.length:R)^2=(4:R)^n := by
  let J := unitWord n
  have freq (q : Word n) : sumOver (words n) (fun p => (chi p q:R))=if q=J then (4:R)^n else 0 := by
    have e := characterOrthogonality (C:=R) q J
    have zero (p : Word n) : (chi p J:R)=1 := by simp only [J,chi,antiZero,phase,Bool.false_eq_true,ite_false]
    simpa only [zero,Lean.Grind.Semiring.mul_one] using e
  have swap := sumOverSwap (words n) G.labels (fun p q => (chi p q:R))
  simp only [freq,characterSum] at swap
  rw [sumMembership G (fun _ => Nat.cast G.labels.length)] at swap
  have constant (xs : List (Word n)) (c : R) : sumOver xs (fun _ => c)=Nat.cast xs.length*c := by
    have e := sumOverMulRight xs (fun _ => (1:R)) c; rw [ones] at e; simpa only [Lean.Grind.Semiring.one_mul] using e.symm
  rw [constant] at swap
  have sel := ExteriorPauliBase.sumOnIndex G.labels J (fun _ => (4:R)^n) G.nodup (zeroMem G)
  have eq (p : Word n) : (if p=J then (4:R)^n else 0)=(if J=p then (4:R)^n else 0) := by by_cases h : p=J <;> simp [h,Eq.comm]
  rw [sumOverCongr _ eq,sel] at swap; grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem cardinalCast (G : MaximalFamily n) : (Nat.cast G.labels.length:R)=(2:R)^n := by
  have power (m : Nat) : (4:R)^m=((2:R)^m)^2 := by
    induction m with
    | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind only
    | succ n ih => simp only [Lean.Grind.Semiring.pow_succ,ih]; grind only
  have p := power n
  have eq := cardinalSquared (R:=R) G
  have positive (m : Nat) : 0<(2:R)^m := by
    induction m with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_lt_one
    | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_pos ih (by grind only)
  have pos := positive n
  have nonneg : 0≤(Nat.cast G.labels.length:R) := by
    rw [←ones]; exact Compression.sumOverNonnegative _ _ (fun _ _ => Lean.Grind.OrderedRing.zero_le_one)
  have f : (Nat.cast G.labels.length-(2:R)^n)*(Nat.cast G.labels.length+(2:R)^n)=0 := by grind only
  by_cases h : Nat.cast G.labels.length=(2:R)^n
  · exact h
  · have signs : Nat.cast G.labels.length<(2:R)^n ∨ (2:R)^n< Nat.cast G.labels.length := by grind only
    rcases signs with h'|h'
    · have u := Lean.Grind.OrderedRing.mul_pos (show 0<(2:R)^n-Nat.cast G.labels.length by grind only)
          (show 0< Nat.cast G.labels.length+(2:R)^n by grind only)
      grind only
    · have u := Lean.Grind.OrderedRing.mul_pos (show 0< Nat.cast G.labels.length-(2:R)^n by grind only)
          (show 0< Nat.cast G.labels.length+(2:R)^n by grind only)
      grind only
variable [DecidableRel ((·≤·) : R→ R→ Prop)]
end Order
end RankSeven.HeavyPauliGroup
end
section
namespace RankSeven.StabilizerCharacterBasis
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup PhysicalAntiQuartic
variable {R : Type} [Lean.Grind.CommRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
def act {n : Nat} (p : Word n) (x : Basis n → ComplexScalar R) (i : Basis n) :=
  sumOver (qubitIndices n) (fun j => wordEntry imaginaryUnit p i j*x j)
theorem actProduct {n : Nat} (p q : Word n) (x : Basis n → ComplexScalar R) (i : Basis n) :
    act p (act q x) i=cocycle imaginaryUnit p q*act (wordAdd p q) x i := by
  let xs := qubitIndices n
  let X (i : Basis n) (_ : Unit) := x i
  let W (a : Word n) := wordEntry (imaginaryUnit (R:=R)) a
  change matMul xs (W p) (matMul xs (W q) X) i ()=_
  rw [←matMulAssoc]
  change sumOver xs (fun j => matMul xs (W p) (W q) i j*x j)=_
  have m (j : Basis n) := physicalWordProduct (imaginaryUnit (R:=R)) imaginaryUnit_sq p q i j
  simp only [xs,W,m,PhysicalEdgeSwitching.productLabelIsWordAdd,act,sumOverMulLeft]
  apply sumOverCongr; intro j; grind only
theorem actScale {n : Nat} (p : Word n) (s : ComplexScalar R) (x : Basis n → ComplexScalar R) (i : Basis n) :
    act p (fun j => s*x j) i=s*act p x i := by
  unfold act; rw [sumOverMulLeft]; apply sumOverCongr; intro j; grind only
theorem actAdd {n : Nat} (p : Word n) (x y : Basis n → ComplexScalar R) (i : Basis n) :
    act p (fun j => x j+y j) i=act p x i+act p y i := by
  unfold act; rw [←sumOverAdd]; apply sumOverCongr; intro j; grind only
theorem actIdentity {n : Nat} (x : Basis n → ComplexScalar R) (i : Basis n) :
    act (unitWord n) x i=x i := by
  have id (m : Nat) (u v : Basis m) : wordEntry (imaginaryUnit (R:=R)) (unitWord m) u v=if u=v then 1 else 0 := by
    induction m with
    | zero => cases u; cases v; rfl
    | succ m ih => rcases u with ⟨u,i⟩; rcases v with ⟨v,j⟩; cases u <;> cases v <;> by_cases h : i=j <;> simp [wordEntry,unitWord,entry,ih,h] <;> grind only
  unfold act
  rw [←ExteriorPauliBase.sumOnIndex (qubitIndices n) i x (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n i)]
  apply sumOverCongr; intro j; rw [id]; by_cases h : i=j <;> simp [h] <;> grind only
theorem actSquare {n : Nat} (p : Word n) (x : Basis n → ComplexScalar R) (i : Basis n) : act p (act p x) i=x i := by
  rw [actProduct,wordAddSelf,cocycleSelf,actIdentity,Lean.Grind.Semiring.one_mul]
theorem commuteAct {n : Nat} (p q : Word n) (h : anti p q=false) (x : Basis n → ComplexScalar R) (i : Basis n) :
    act p (act q x) i=act q (act p x) i := by
  rw [actProduct,actProduct,cocycleSwap (imaginaryUnit (R:=R)) p q,wordAddComm p q]
  simp only [chi,h,phase,Bool.false_eq_true,ite_false,Lean.Grind.Semiring.one_mul]
private def origin : (m : Nat) → Basis m
  | 0 => ()
  | m+1 => (false,origin m)
theorem jointEigenvector {n : Nat} (xs : List (Word n)) (comm : ∀ p∈xs,∀ q∈xs,anti p q=false) :
    ∃ (x : Basis n→ ComplexScalar Int) (sgn : Word n→ Bool), (∃i,x i≠0) ∧
      ∀ p∈xs,∀i,act p x i=phase (sgn p)*x i := by
  classical
  induction xs with
  | nil =>
    refine ⟨fun _ => 1,fun _ => false,⟨origin n,?_⟩,by simp⟩
    intro eq; have e := congrArg (fun z : ComplexScalar Int => z.re) eq
    simp only [re_one,re_zero] at e; omega
  | cons a xs ih =>
    obtain ⟨x,sgn,hx,eig⟩ := ih (fun p hp q hq => comm p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq))
    let y (i : Basis n) := x i+act a x i
    by_cases nonzero : ∃i,y i≠0
    · refine ⟨y,fun p => if p=a then false else sgn p,nonzero,?_⟩
      intro p hp i; by_cases e : p=a
      · subst p; simp only [ite_true,phase,Bool.false_eq_true,ite_false,Lean.Grind.Semiring.one_mul]
        dsimp only [y]; rw [actAdd,actSquare]; grind only
      · simp only [e,ite_false]
        have ht := (List.mem_cons.mp hp).resolve_left e
        have px : act p x=fun j => phase (sgn p)*x j := funext (eig p ht)
        have c := commuteAct p a (comm p hp a List.mem_cons_self) x i
        rw [px,actScale] at c
        dsimp only [y]; rw [actAdd,c,eig p ht i]; grind only
    · refine ⟨x,fun p => if p=a then true else sgn p,hx,?_⟩
      intro p hp i; by_cases e : p=a
      · subst p; have z : y i=0 := Classical.byContradiction (fun ne => nonzero ⟨i,ne⟩)
        change x i+act a x i=0 at z; simp only [ite_true,phase]; grind only
      · simp only [e,ite_false]; exact eig p ((List.mem_cons.mp hp).resolve_left e) i
structure Lift (G : MaximalFamily n) where
  sign : Word n → Bool
  identity : sign (unitWord n)=false
  product : ∀ p∈G.labels,∀ q∈G.labels,sign (wordAdd p q)=((sign p ^^ sign q) ^^ negativeProduct p q)
private theorem oppositeImpossible (x : ComplexScalar Int) (ne : x≠0) (eq : x= -x) : False := by
  have re := congrArg ComplexScalar.re eq; have im := congrArg ComplexScalar.im eq
  simp only [re_neg,im_neg] at re im
  apply ne; apply ComplexScalar.ext <;> simp <;> omega
theorem liftExists (G : MaximalFamily n) : Nonempty (Lift G) := by
  obtain ⟨x,sgn,⟨i,ne⟩,eig⟩ := jointEigenvector G.labels (fun p hp => (G.criterion _).mp hp)
  refine ⟨⟨sgn,?_,?_⟩⟩
  · have e := eig (unitWord n) (zeroMem G) i; rw [actIdentity] at e
    cases h : sgn (unitWord n) with
    | false => rfl
    | true => rw [h] at e; simp only [phase,ite_true] at e
              exact False.elim (oppositeImpossible (x i) ne (by grind only))
  · intro p hp q hq
    have c := (G.criterion p).mp hp q hq
    have eq := actProduct p q x i
    have qx : act q x=fun j => phase (sgn q)*x j := funext (eig q hq)
    rw [qx,actScale,eig p hp,eig _ (addMem G p q hp hq),cocyclePhaseBits imaginaryUnit imaginaryUnit_sq,c] at eq
    cases e : sgn (wordAdd p q) <;> cases a : sgn p <;> cases b : sgn q <;> cases f : negativeProduct p q <;>
      first | rfl | (simp only [e,a,b,f,phase,Bool.false_eq_true,ite_true,ite_false] at eq
                     exact False.elim (oppositeImpossible (x i) ne (by grind only)))
def lifted {n : Nat} {G : MaximalFamily n} (L : Lift G) (p : Word n) (i j : Basis n) : ComplexScalar R :=
  phase (L.sign p)*wordEntry imaginaryUnit p i j
theorem liftProduct {n : Nat} {G : MaximalFamily n} (L : Lift G) (p q : Word n) (hp : p∈G.labels) (hq : q∈G.labels)
    (i j : Basis n) : matMul (qubitIndices n) (lifted (R:=R) L p) (lifted L q) i j=lifted L (wordAdd p q) i j := by
  let W (p : Word n) := wordEntry (imaginaryUnit (R:=R)) p
  have eq : matMul (qubitIndices n) (lifted (R:=R) L p) (lifted L q) i j=
      phase (L.sign p)*phase (L.sign q)*matMul (qubitIndices n) (W p) (W q) i j := by
    unfold matMul lifted W; rw [sumOverMulLeft]; apply sumOverCongr; intro k; grind only
  rw [eq]; unfold W lifted
  rw [physicalWordProduct imaginaryUnit imaginaryUnit_sq,PhysicalEdgeSwitching.productLabelIsWordAdd,
    cocyclePhaseBits imaginaryUnit imaginaryUnit_sq,(G.criterion p).mp hp q hq,L.product p hp q hq]
  cases L.sign p <;> cases L.sign q <;> cases negativeProduct p q <;> simp [phase] <;> grind only
def raw {n : Nat} {G : MaximalFamily n} (L : Lift G) (a : Word n) (i j : Basis n) : ComplexScalar R :=
  sumOver G.labels (fun p => chi a p*lifted L p i j)
def block {n : Nat} {G : MaximalFamily n} (half : R) (L : Lift G) (a : Word n) (i j : Basis n) :=
  (ofReal half)^n*raw L a i j
private theorem matSumRight {α β : Type} (xs : List α) (ys : List β) (A : α→α→ ComplexScalar R)
    (F : β→α→α→ ComplexScalar R) (c : β→ ComplexScalar R) (i j : α) :
    matMul xs A (fun v w => sumOver ys (fun p => c p*F p v w)) i j=
    sumOver ys (fun p => c p*matMul xs A (F p) i j) := by
  unfold matMul; simp only [sumOverMulLeft]; rw [sumOverSwap]
  apply sumOverCongr; intro p; apply sumOverCongr; intro v; grind only
private theorem matSumLeft {α β : Type} (xs : List α) (ys : List β) (A : α→α→ ComplexScalar R)
    (F : β→α→α→ ComplexScalar R) (c : β→ ComplexScalar R) (i j : α) :
    matMul xs (fun v w => sumOver ys (fun p => c p*F p v w)) A i j=
    sumOver ys (fun p => c p*matMul xs (F p) A i j) := by
  unfold matMul; simp only [sumOverMulRight,sumOverMulLeft]; rw [sumOverSwap]
  apply sumOverCongr; intro p; apply sumOverCongr; intro v; grind only
theorem rawEigen {n : Nat} {G : MaximalFamily n} (L : Lift G) (a p : Word n) (hp : p∈G.labels) (i j : Basis n) :
    matMul (qubitIndices n) (lifted (R:=R) L p) (raw L a) i j=chi a p*raw L a i j := by
  unfold raw; rw [matSumRight]
  have eq (q : Word n) (hq : q∈G.labels) :
      chi a q*matMul (qubitIndices n) (lifted (R:=R) L p) (lifted L q) i j=
      chi a p*(chi a (wordAdd q p)*lifted L (wordAdd q p) i j) := by
    rw [liftProduct L p q hp hq,wordAddComm p q,characterAddRight a q p]
    cases h : anti a p <;> simp only [chi,h,phase,Bool.false_eq_true,ite_true,ite_false] <;> grind only
  rw [AnticommutingDefect.sumCongrMem G.labels _ _ eq,←sumOverMulLeft]
  rw [groupSumShift G p hp (fun q => (chi a q:ComplexScalar R)*lifted L q i j)]
private theorem chiIdentity {n : Nat} (a : Word n) : (chi a (unitWord n):ComplexScalar R)=1 := by
  simp only [chi,antiZero,phase,Bool.false_eq_true,ite_false]
theorem rawTrace {n : Nat} {G : MaximalFamily n} (L : Lift G) (a : Word n) :
    trace (qubitIndices n) (raw (R:=R) L a)=(2:ComplexScalar R)^n := by
  unfold trace raw lifted; rw [sumOverSwap]
  have e (p : Word n) :
      sumOver (qubitIndices n) (fun i => chi a p*(phase (L.sign p)*wordEntry (imaginaryUnit (R:=R)) p i i))=
      if unitWord n=p then (2:ComplexScalar R)^n else 0 := by
    rw [←sumOverMulLeft,←sumOverMulLeft]
    change chi a p*(phase (L.sign p)*trace (qubitIndices n) (wordEntry (imaginaryUnit (R:=R)) p))=_
    rw [physicalWordTrace]; by_cases h : p=unitWord n
    · subst p; rw [chiIdentity,L.identity]; simp only [phase,Bool.false_eq_true,ite_true,ite_false,Lean.Grind.Semiring.one_mul]
    · simp [h,Ne.symm h,Lean.Grind.Semiring.mul_zero]
  rw [sumOverCongr _ e]; exact ExteriorPauliBase.sumOnIndex G.labels (unitWord n) _ G.nodup (zeroMem G)
private theorem starSum {α : Type} (xs : List α) (f : α→ ComplexScalar R) :
    ComplexScalar.star (sumOver xs f)=sumOver xs (fun i => ComplexScalar.star (f i)) := by
  induction xs with
  | nil => change ComplexScalar.star (0:ComplexScalar R)=0; apply ComplexScalar.ext <;> simp <;> grind only
  | cons i xs ih => change ComplexScalar.star (f i+sumOver xs f)=ComplexScalar.star (f i)+_; rw [ComplexScalar.star_add,ih]; rfl
private theorem starPhase (b : Bool) : ComplexScalar.star (phase b : ComplexScalar R)=phase b := by
  cases b <;> apply ComplexScalar.ext <;> simp [phase] <;> grind only
theorem rawHerm {n : Nat} {G : MaximalFamily n} (L : Lift G) (a : Word n) :
    PhysicalPairedReduction.dagger (raw (R:=R) L a)=raw L a := by
  funext i j; change ComplexScalar.star (raw L a j i)=raw L a i j
  unfold raw lifted chi
  simp only [starSum,ComplexScalar.star_mul,starPhase,ComplexPauliMoment.wordHermitian]
private theorem embeddedSum {α : Type} (xs : List α) (f : α→ R) : ofReal (sumOver xs f)=sumOver xs (fun i => ofReal (f i)) := by
  induction xs with
  | nil => change ofReal (0:R)=0; rfl
  | cons i xs ih =>
    change ofReal (f i+sumOver xs f)=ofReal (f i)+sumOver xs _
    rw [←ih]; apply ComplexScalar.ext <;> simp <;> grind only
private theorem ofRealPhase (b : Bool) : ofReal (phase b:R)=(phase b:ComplexScalar R) := by
  cases b <;> apply ComplexScalar.ext <;> simp [phase] <;> grind only
private theorem dimension (m : Nat) : ofReal ((2:R)^m)=(2:ComplexScalar R)^m := by
  rw [PhysicalPairedReduction.realEmbeddingPow]; rfl
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
theorem chiSum {n : Nat} (G : MaximalFamily n) (a : Word n) :
    sumOver G.labels (fun g => (chi a g:ComplexScalar R))=if a∈G.labels then (2:ComplexScalar R)^n else 0 := by
  have h := congrArg (fun u : R => ofReal u) (HeavyPauliGroup.characterSum G a)
  rw [embeddedSum] at h
  simp only [chi,ofRealPhase] at h ⊢
  rw [h,cardinalCast (R:=R)]
  by_cases e : a∈G.labels <;> simp only [e,ite_true,ite_false,dimension] <;> rfl
theorem rawProduct {n : Nat} {G : MaximalFamily n} (L : Lift G) (a b : Word n) (i j : Basis n) :
    matMul (qubitIndices n) (raw (R:=R) L a) (raw L b) i j=
      (if wordAdd a b∈G.labels then (2:ComplexScalar R)^n else 0)*raw L b i j := by
  change matMul _ (fun x y => sumOver G.labels (fun p => chi a p*lifted L p x y)) (raw (R:=R) L b) i j=_
  rw [matSumLeft]
  have eq (q : Word n) (hq : q∈G.labels) : chi a q*matMul (qubitIndices n) (lifted (R:=R) L q) (raw L b) i j=
      chi (wordAdd a b) q*raw L b i j := by
    rw [rawEigen L b q hq,chiSymm (wordAdd a b) q,characterAddRight q a b,chiSymm q a,chiSymm q b]; grind only
  rw [AnticommutingDefect.sumCongrMem G.labels _ _ eq,←sumOverMulRight,chiSum]
private theorem dimensionInv (half : R) (h2 : 2*half=1) (n : Nat) :
    (ofReal half)^n*(2:ComplexScalar R)^n=1 := by
  have e := SectorDefectAccounting.dimensionInverse half h2 n
  have r : ofReal (((2:R)^n)*(half^n))=ofReal ((2:R)^n)*ofReal (half^n) := by apply ComplexScalar.ext <;> simp <;> grind only
  rw [e,dimension,PhysicalPairedReduction.realEmbeddingPow] at r
  change 1=(2:ComplexScalar R)^n*(ofReal half)^n at r; grind only
theorem blockTrace {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (a : Word n) :
    trace (qubitIndices n) (block half L a)=1 := by
  unfold trace block; rw [←sumOverMulLeft]; change _*trace _ (raw L a)=_
  rw [rawTrace,dimensionInv half h2]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem blockHerm {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (a : Word n) :
    PhysicalPairedReduction.dagger (block half L a)=block half L a := by
  funext i j; change ComplexScalar.star ((ofReal half)^n*raw L a j i)=_
  have s (m : Nat) : ComplexScalar.star ((ofReal half)^m)=(ofReal half)^m := by
    induction m with
    | zero => simp only [Lean.Grind.Semiring.pow_zero]; apply ComplexScalar.ext <;> simp <;> grind only
    | succ m ih => rw [Lean.Grind.Semiring.pow_succ,ComplexScalar.star_mul,ih,ComplexScalar.star_ofReal]
  have rh := congrFun (congrFun (rawHerm (R:=R) L a) i) j
  change ComplexScalar.star (raw L a j i)=raw L a i j at rh
  rw [ComplexScalar.star_mul,s,rh]; rfl
theorem blockProduct {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (a b : Word n) :
    matMul (qubitIndices n) (block half L a) (block half L b)=
      if wordAdd a b∈G.labels then block half L b else fun _ _ => 0 := by
  funext i j
  let h := (ofReal half)^n
  have e : matMul (qubitIndices n) (block half L a) (block half L b) i j=
      (h*h)*matMul (qubitIndices n) (raw L a) (raw L b) i j := by
    unfold block matMul; rw [sumOverMulLeft]; apply sumOverCongr; intro v; unfold h; grind only
  rw [e,rawProduct]; have inv := dimensionInv half h2 n
  by_cases mem : wordAdd a b∈G.labels <;> simp only [mem,ite_false,ite_true,block,h] <;> grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem sameCoset {n : Nat} {G : MaximalFamily n} (L : Lift G) (a b : Word n) (mem : wordAdd a b∈G.labels) :
    raw (R:=R) L a=raw L b := by
  funext i j; unfold raw; apply AnticommutingDefect.sumCongrMem; intro q hq
  have c := (G.criterion _).mp mem q hq; rw [antiAddLeft] at c
  cases g : anti a q <;> cases f : anti b q <;> simp [g,f,chi] at c ⊢
theorem blockIsometry {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (a : Word n) :
    matMul (qubitIndices n) (PhysicalPairedReduction.dagger (block half L a)) (block half L a)=block half L a := by
  rw [blockHerm,blockProduct half h2,wordAddSelf,if_pos (zeroMem G)]
end Order
end RankSeven.StabilizerCharacterBasis
end

section
namespace RankSeven.StabilizerCosetTransform
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis
variable {C R : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
def equiv (G : MaximalFamily n) (a b : Word n) : Prop := wordAdd a b∈G.labels
theorem refl (G : MaximalFamily n) (a : Word n) : equiv G a a := by
  unfold equiv; rw [wordAddSelf]; exact zeroMem G
theorem symm {G : MaximalFamily n} {a b : Word n} (h : equiv G a b) : equiv G b a := by
  unfold equiv at *; rwa [wordAddComm b a]
theorem trans {G : MaximalFamily n} {a b c : Word n} (h : equiv G a b) (j : equiv G b c) : equiv G a c := by
  have x := addMem G _ _ h j
  have t : wordAdd (wordAdd a b) (wordAdd b c)=wordAdd a c := by rw [←wordAddAssoc,wordAddCancel]
  rwa [t] at x
structure Transversal (G : MaximalFamily n) where
  reps : List (Word n)
  nodup : reps.Nodup
  separated : ∀ a∈reps,∀ b∈reps,equiv G a b → a=b
  cover : ∀ p,∃ a∈reps,equiv G p a
theorem transversalExists (G : MaximalFamily n) : Nonempty (Transversal G) := by
  classical
  have f (xs : List (Word n)) : ∃ ys : List (Word n), ys.Nodup ∧ (∀ a∈ys,∀ b∈ys,equiv G a b → a=b) ∧
      ∀p∈xs,∃a∈ys,equiv G p a := by
    induction xs with
    | nil => exact ⟨[],by simp,by simp,by simp⟩
    | cons p xs ih =>
      obtain ⟨ys,nd,sep,cov⟩ := ih
      by_cases haveP : ∃a∈ys,equiv G p a
      · exact ⟨ys,nd,sep,fun q h => (List.mem_cons.mp h).elim (fun e => e ▸ haveP) (cov q)⟩
      · have absent : p∉ys := fun hp => haveP ⟨p,hp,refl G p⟩
        refine ⟨p::ys,List.nodup_cons.mpr ⟨absent,nd⟩,?_,?_⟩
        · intro a ha b hb h
          rcases List.mem_cons.mp ha with ea|ma <;> rcases List.mem_cons.mp hb with eb|mb
          · exact ea.trans eb.symm
          · subst a; exact False.elim (haveP ⟨b,mb,h⟩)
          · subst b; exact False.elim (haveP ⟨a,ma,symm h⟩)
          · exact sep a ma b mb h
        · intro a ha; cases List.mem_cons.mp ha with
          | inl e => subst a; exact ⟨p,List.mem_cons_self,refl G p⟩
          | inr h => obtain ⟨b,mb,h⟩ := cov a h; exact ⟨b,List.mem_cons_of_mem p mb,h⟩
  obtain ⟨ys,nd,sep,cover⟩ := f (words n)
  exact ⟨⟨ys,nd,sep,fun p => cover p (AntiPairIncidence.wordsComplete p)⟩⟩
theorem enumerate {n : Nat} {G : MaximalFamily n} (T : Transversal G) (f : Word n → C) :
    sumOver (words n) f=sumOver T.reps (fun a => sumOver G.labels (fun g => f (wordAdd g a))) := by
  classical
  have count (p : Word n) : f p=sumOver T.reps (fun a => if equiv G p a then f p else 0) := by
    obtain ⟨r,hr,hpr⟩ := T.cover p
    conv => lhs; rw [←ExteriorPauliBase.sumOnIndex T.reps r (fun _ => f p) T.nodup hr]
    apply AnticommutingDefect.sumCongrMem; intro a ha
    have e : equiv G p a ↔ r=a := ⟨fun h => T.separated r hr a ha (trans (symm hpr) h),fun h => h ▸ hpr⟩
    by_cases h : r=a <;> simp [e,h]
  rw [sumOverCongr (words n) count,sumOverSwap]
  apply sumOverCongr; intro a
  let F p := if equiv G p a then f p else 0
  change sumOver (words n) F=_
  rw [←AntiPairIncidence.sumShift a F]
  simp only [F,equiv,wordAddCancel]
  rw [←sumMembership G (fun p => f (wordAdd p a))]
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
private theorem sumConst {α : Type} (xs : List α) (c : C) : sumOver xs (fun _ => c)=Nat.cast xs.length*c := by
  induction xs with
  | nil => change 0=Nat.cast 0*c; rw [Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul]
  | cons a xs ih => change c+sumOver xs _=Nat.cast (xs.length+1)*c; rw [ih,Lean.Grind.Semiring.natCast_succ]; grind only
theorem classFunction {n : Nat} {G : MaximalFamily n} (T : Transversal G) (f : Word n → C)
    (invariant : ∀p,∀g∈G.labels,f (wordAdd g p)=f p) :
    sumOver (words n) f=(Nat.cast G.labels.length:C)*sumOver T.reps f := by
  rw [enumerate T, sumOverMulLeft]; apply sumOverCongr; intro p
  rw [←sumConst]; apply AnticommutingDefect.sumCongrMem; intro g hg; exact invariant p g hg
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem dimensionSq (m : Nat) : (4:R)^m=((2:R)^m)^2 := by
  induction m with
  | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind only
  | succ m ih => simp only [Lean.Grind.Semiring.pow_succ,ih]; grind only
theorem quotientSum {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G)
    (g : Word n) (hg : g∈G.labels) :
    sumOver T.reps (fun a => (chi a g:R))=if g=unitWord n then (2:R)^n else 0 := by
  have unit (a : Word n) : (chi a (unitWord n):R)=1 := by simp only [chi,antiZero,phase,Bool.false_eq_true,ite_false]
  have e := characterOrthogonality (C:=R) g (unitWord n)
  simp only [unit,Lean.Grind.Semiring.mul_one] at e
  have same (p h : Word n) (hh : h∈G.labels) : (chi (wordAdd h p) g:R)=chi p g := by
    have c := (G.criterion h).mp hh g hg
    simp only [chi,antiAddLeft,c,Bool.false_bne]
  rw [classFunction T _ same,cardinalCast (R:=R),dimensionSq] at e
  have inv := SectorDefectAccounting.dimensionInverse half h2 n
  have m := congrArg (fun u : R => half^n*u) e
  by_cases h : g=unitWord n <;> simp only [h,ite_true,ite_false] at e m ⊢ <;> grind only
theorem parseval {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G)
    (f : Word n→ R) :
    sumOver T.reps (fun a => (half^n*sumOver G.labels (fun g => chi a g*f g))^2)=
      half^n*sumOver G.labels (fun g => (f g)^2) := by
  let χ (a g : Word n) : R := chi a g
  let F (a g : Word n) := χ a g*f g
  have sq (a : Word n) : (half^n*sumOver G.labels (F a))^2=
      (half^n)^2*sumOver G.labels (fun p => sumOver G.labels (fun q => (χ a p*χ a q)*(f p*f q))) := by
    have expand : sumOver G.labels (F a)*sumOver G.labels (F a)=
        sumOver G.labels (fun p => sumOver G.labels (fun q => (χ a p*χ a q)*(f p*f q))) := by
      rw [sumOverMulRight]; apply sumOverCongr; intro p; rw [sumOverMulLeft]; apply sumOverCongr; intro q; unfold F; grind only
    grind only
  change sumOver T.reps (fun a => (half^n*sumOver G.labels (F a))^2)=_
  rw [sumOverCongr _ sq,←sumOverMulLeft,sumOverSwap T.reps G.labels]
  have inside (p : Word n) (hp : p∈G.labels) :
      sumOver T.reps (fun a => sumOver G.labels (fun q => (χ a p*χ a q)*(f p*f q)))=(2:R)^n*(f p)^2 := by
    rw [sumOverSwap]
    have inner (q : Word n) (hq : q∈G.labels) :
        sumOver T.reps (fun a => (χ a p*χ a q)*(f p*f q))=if p=q then (2:R)^n*(f p)^2 else 0 := by
      rw [←sumOverMulRight]
      have pr (a : Word n) : χ a p*χ a q=chi a (wordAdd p q) := (characterAddRight _ _ _).symm
      rw [sumOverCongr _ pr,quotientSum half h2 T _ (addMem G _ _ hp hq)]
      simp only [wordAddEqZero]
      by_cases h : p=q <;> simp only [h,ite_true,ite_false] <;> grind only
    rw [AnticommutingDefect.sumCongrMem _ _ _ inner]
    exact ExteriorPauliBase.sumOnIndex G.labels p (fun _ => (2:R)^n*(f p)^2) G.nodup hp
  rw [AnticommutingDefect.sumCongrMem _ _ _ inside,←sumOverMulLeft]
  have inv := SectorDefectAccounting.dimensionInverse half h2 n; grind only
theorem transformSum {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G)
    (f : Word n→ R) :
    sumOver T.reps (fun a => half^n*sumOver G.labels (fun g => chi a g*f g))=f (unitWord n) := by
  rw [←sumOverMulLeft,sumOverSwap]
  have e (g : Word n) (hg : g∈G.labels) : sumOver T.reps (fun a => chi a g*f g)=
      if unitWord n=g then (2:R)^n*f g else 0 := by
    rw [←sumOverMulRight,quotientSum half h2 T _ hg]
    by_cases h : g=unitWord n <;> simp [h,Eq.comm,Lean.Grind.Semiring.zero_mul]
  rw [AnticommutingDefect.sumCongrMem _ _ _ e,ExteriorPauliBase.sumOnIndex _ _ _ G.nodup (zeroMem G)]
  have inv := SectorDefectAccounting.dimensionInverse half h2 n; grind only
end Order
end RankSeven.StabilizerCosetTransform
end
section
namespace RankSeven.StabilizerPopulationRounding
open Lean.Grind Pauli ComplexScalar SymmetricDefect HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open SlaterUnionBound (energy)
open HeadPauliFourier (expectation element)
open PhysicalPairedReduction (dagger)
open PhysicalCompressionEffect (OrthonormalFrame)
open PauliPairContraction (normSum image)
variable {R : Type} [Lean.Grind.CommRing R]
def pop {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (a : Word n) (x : Basis n→ ComplexScalar R) :=
  energy (qubitIndices n) (block half L a) x
private theorem reSum {α : Type} (xs : List α) (f : α→ ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun a => (f a).re) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change (f a+sumOver xs f).re=_; rw [re_add,ih]; rfl
private theorem elements {n : Nat} (x : Basis n→ ComplexScalar R) (p : Word n) :
    element x x p=sumOver (qubitIndices n) (fun i => ComplexScalar.star (x i)*StabilizerCharacterBasis.act p x i) := by
  exact HeadPauliFourier.elementFrame (fun t (_ : Fin 1) => x t) p 0 0
theorem popFourier {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (a : Word n) (x : Basis n→ ComplexScalar R) :
    pop half L a x=half^n*sumOver G.labels (fun p => (chi a p:R)*(phase (L.sign p)*expectation x p)) := by
  let xs := qubitIndices n
  let h := (ofReal half)^n
  let c (p : Word n) : ComplexScalar R := chi a p*phase (L.sign p)
  have eq (i : Basis n) : sumOver xs (fun j => block half L a i j*x j)=
      h*sumOver G.labels (fun p => c p*StabilizerCharacterBasis.act p x i) := by
    unfold block raw lifted; simp only [h,Lean.Grind.Semiring.mul_assoc,sumOverMulRight,sumOverMulLeft]
    rw [sumOverSwap]; apply sumOverCongr; intro p
    unfold StabilizerCharacterBasis.act; simp only [sumOverMulLeft]; apply sumOverCongr; intro j; unfold c; grind only
  have ev : sumOver xs (fun i => ComplexScalar.star (x i)*sumOver xs (fun j => block half L a i j*x j))=
      h*sumOver G.labels (fun p => c p*element x x p) := by
    simp only [eq,elements,sumOverMulLeft]; rw [sumOverSwap]
    apply sumOverCongr; intro p; apply sumOverCongr; intro i; grind only
  change (sumOver xs (fun i => ComplexScalar.star (x i)*sumOver xs (fun j => block half L a i j*x j))).re=_
  rw [ev]; have ch : h=ofReal (half^n) := (PhysicalPairedReduction.realEmbeddingPow _ _).symm
  have sub0 (u : R) : u-0=u := by grind only
  rw [ch]; simp only [re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul,sub0,reSum]
  congr 1; apply sumOverCongr; intro p
  unfold c chi expectation phase; cases anti a p <;> cases L.sign p <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,re_mul,im_mul,re_neg,im_neg,re_one,im_one] <;> grind only
private theorem unitExpect {n : Nat} (x : Basis n→ ComplexScalar R) :
    expectation x (unitWord n)=normSum (qubitIndices n) x := by
  unfold expectation normSum; rw [elements]; simp only [actIdentity,reSum,re_star_mul_self]
theorem popTotal {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (x : Basis n→ ComplexScalar R) [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] :
    sumOver T.reps (fun a => pop half L a x)=normSum (qubitIndices n) x := by
  simp only [popFourier]; rw [transformSum half h2 T,L.identity,unitExpect]; simp only [phase,Bool.false_eq_true,ite_false,Lean.Grind.Semiring.one_mul]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem popNonnegative {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (a : Word n) (x : Basis n→ ComplexScalar R) :
    0≤ pop half L a x := SlaterUnionBound.energyNonnegative _ ⟨Basis n,qubitIndices n,block half L a,(blockIsometry half h2 L a).symm⟩ x
end Order
end RankSeven.StabilizerPopulationRounding
end
section
namespace RankSeven.StabilizerPairedCharacters
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform StabilizerPopulationRounding
open PhysicalCompressionEffect (OrthonormalFrame)
variable {R : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
noncomputable def representative {n : Nat} {G : MaximalFamily n} (T : Transversal G) (v : Word n) : Word n :=
  (T.cover v).choose
theorem represents {n : Nat} {G : MaximalFamily n} (T : Transversal G) (v : Word n) :
    representative T v∈T.reps ∧ equiv G v (representative T v) := (T.cover v).choose_spec
theorem charConstant {n : Nat} {G : MaximalFamily n} {a b : Word n} (same : equiv G a b) (g : Word n) (hg : g∈G.labels) :
    (chi a g:R)=chi b g := by
  have h := (G.criterion _).mp same g hg; rw [antiAddLeft] at h
  cases x : anti a g <;> cases y : anti b g <;> simp [x,y,chi] at h ⊢
def transform {n : Nat} (half : R) (G : MaximalFamily n) (f : Word n → R) (a : Word n) :=
  half^n*sumOver G.labels (fun g => chi a g*f g)
theorem shifted {n : Nat} (half : R) {G : MaximalFamily n} (T : Transversal G) (f : Word n→ R) (a t : Word n) :
    transform half G f (representative T (wordAdd a t))=transform half G (fun g => chi t g*f g) a := by
  unfold transform; congr 1; apply AnticommutingDefect.sumCongrMem; intro g hg
  rw [←charConstant (represents T _).2 g hg,chiSymm (wordAdd a t) g,characterAddRight g a t,chiSymm g a,chiSymm g t]
  grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem transformProduct {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G)
    (f u : Word n → R) : sumOver T.reps (fun a => transform half G f a*transform half G u a)=
    half^n*sumOver G.labels (fun g => f g*u g) := by
  let F := transform half G f
  let U := transform half G u
  have add (a : Word n) : transform half G (fun g => f g+u g) a=F a+U a := by
    unfold F U transform; simp only [Lean.Grind.Semiring.left_distrib,sumOverAdd]
  have s := parseval half h2 T (fun g => f g+u g)
  change sumOver T.reps (fun a => (transform half G (fun g => f g+u g) a)^2)=_ at s
  have p (a : Word n) : (F a+U a)^2=(F a)^2+(U a)^2+2*(F a*U a) := by grind only
  have q (g : Word n) : (f g+u g)^2=(f g)^2+(u g)^2+2*(f g*u g) := by grind only
  simp only [add,p,q,sumOverAdd,←sumOverMulLeft] at s
  have fc : sumOver T.reps (fun a => (F a)^2)=_ := parseval half h2 T f
  have uc : sumOver T.reps (fun a => (U a)^2)=_ := parseval half h2 T u
  change sumOver T.reps (fun a => F a*U a)=half^n*sumOver G.labels (fun g => f g*u g)
  grind only
theorem inversion {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G)
    (f : Word n → R) (g : Word n) (hg : g∈G.labels) :
    sumOver T.reps (fun a => chi a g*transform half G f a)=f g := by
  let point (p : Word n) := if g=p then (2:R)^n else 0
  have one (a : Word n) : transform half G point a=chi a g := by
    unfold transform
    have e (p : Word n) : chi a p*point p=if g=p then chi a p*(2:R)^n else 0 := by
      by_cases h : g=p <;> simp [point,h] <;> grind only
    rw [sumOverCongr _ e,ExteriorPauliBase.sumOnIndex G.labels g _ G.nodup hg]
    have inv := SectorDefectAccounting.dimensionInverse half h2 n; grind only
  have tr := transformProduct half h2 T point f
  rw [sumOverCongr T.reps (fun a => congrArg (fun z => z*transform half G f a) (one a))] at tr
  rw [tr]
  have e (p : Word n) : point p*f p=if g=p then (2:R)^n*f p else 0 := by by_cases h : g=p <;> simp [point,h] <;> grind only
  rw [sumOverCongr _ e,ExteriorPauliBase.sumOnIndex G.labels g _ G.nodup hg]
  have inv := SectorDefectAccounting.dimensionInverse half h2 n; grind only
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
theorem halfGroup {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (t : Word n) (ht : t∉G.labels) :
    2*half^n*sumOver G.labels (fun g => if anti t g then (0:R) else 1)=1 := by
  have e := HeavyPauliGroup.characterSum (R:=R) G t; rw [if_neg ht] at e
  have constant : sumOver G.labels (fun _ => (1:R))=(2:R)^n := by
    have s (xs : List (Word n)) : sumOver xs (fun _ => (1:R))=@Nat.cast R Lean.Grind.Semiring.natCast xs.length := by
      induction xs with
      | nil => change 0=Nat.cast 0; rw [Lean.Grind.Semiring.natCast_zero]
      | cons a xs ih => change 1+sumOver xs _=Nat.cast (xs.length+1); rw [ih,Lean.Grind.Semiring.natCast_succ]; grind only
    rw [s,cardinalCast (R:=R)]
  have a (g : Word n) : 1+(chi t g:R)=2*(if anti t g then 0 else 1) := by cases h : anti t g <;> simp [chi,phase,h] <;> grind only
  have eq := sumOverCongr G.labels a; rw [sumOverAdd,←sumOverMulLeft,constant,e] at eq
  have inv := SectorDefectAccounting.dimensionInverse half h2 n; grind only
theorem mateDifferent {n : Nat} {G : MaximalFamily n} (T : Transversal G) (t : Word n) (ht : t∉G.labels) (a : Word n) :
    a≠representative T (wordAdd a t) := by
  intro e; have q := (represents T (wordAdd a t)).2; rw [←e] at q
  change wordAdd (wordAdd a t) a∈G.labels at q; rw [wordAddComm a t,wordAddCancel] at q; exact ht q
end Order
end RankSeven.StabilizerPairedCharacters
end
section
namespace RankSeven.StabilizerSmallCodes
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPopulationRounding StabilizerPairedCharacters HeadPauliFourier
open PhysicalCompressionEffect (OrthonormalFrame)
open WeightedProbeShift (physicalPayment)
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
omit [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem repClass {n : Nat} {G : MaximalFamily n} (T : Transversal G) (p q : Word n) (hq : q∈T.reps) (eq : equiv G p q) :
    representative T p=q := T.separated _ (represents T p).1 q hq (StabilizerCosetTransform.trans (StabilizerCosetTransform.symm (represents T p).2) eq)
omit [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem mateInvol {n : Nat} {G : MaximalFamily n} (T : Transversal G) (t c : Word n) (hc : c∈T.reps) :
    representative T (wordAdd (representative T (wordAdd c t)) t)=c := by
  let d := representative T (wordAdd c t)
  have h := (represents T (wordAdd c t)).2
  have e : wordAdd (wordAdd d t) c=wordAdd (wordAdd c t) d := by
    rw [wordAddComm (wordAdd c t) d,wordAddAssoc,wordAddComm t c]
  exact repClass T _ _ hc (show wordAdd (wordAdd d t) c∈G.labels by rw [e]; exact h)
end RankSeven.StabilizerSmallCodes
end
section
namespace RankSeven.StabilizerOddSector
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPopulationRounding StabilizerPairedCharacters StabilizerSmallCodes
open MixedDefect (oddWord oddWords)
variable {R C : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
theorem oddAdd {n : Nat} (p q : Word n) : oddWord (wordAdd p q)=((oddWord p ^^ oddWord q) ^^ anti p q) := by
  induction p with
  | empty => cases q; rfl
  | cons a p ih => cases q with
    | cons b q => simp only [wordAdd,oddWord,anti,ih]
                  cases a <;> cases b <;> cases oddWord p <;> cases oddWord q <;> cases anti p q <;> rfl
theorem oddId (n : Nat) : oddWord (unitWord n)=false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [unitWord,oddWord,ih]; rfl
theorem signAdd {n : Nat} (p q : Word n) : (wordSign (wordAdd p q):C)=wordSign p*wordSign q*chi p q := by
  simp only [MixedDefect.oddWordTransposeSign,oddAdd,chi]
  cases oddWord p <;> cases oddWord q <;> cases anti p q <;> simp [phase] <;> grind only
theorem charAddLeft {n : Nat} (a b g : Word n) : (chi (wordAdd a b) g:C)=chi a g*chi b g := by
  rw [chiSymm (wordAdd a b) g,characterAddRight,chiSymm g a,chiSymm g b]
structure TransposeOffset (G : MaximalFamily n) where
  offset : Word n
  agrees : ∀g∈G.labels,oddWord g=anti offset g
theorem offsetExists [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G) : Nonempty (TransposeOffset G) := by
  let F a := transform half G (fun g => (wordSign g:R)) a
  have tot : sumOver T.reps F=1 := by
    have e := transformSum half h2 T (fun g => (wordSign g:R))
    change sumOver T.reps F=_ at e; rw [e,MixedDefect.oddWordTransposeSign,oddId]; rfl
  have somePos : ∃a∈T.reps,F a≠0 := by
    apply Classical.byContradiction; intro no
    have zero (a : Word n) (ha : a∈T.reps) : F a=0 := Classical.byContradiction (fun ne => no ⟨a,ha,ne⟩)
    have absent (xs : List (Word n)) : sumOver xs (fun _ => (0:R))=0 := by
      induction xs with
      | nil => rfl
      | cons i xs ih => change 0+sumOver xs _=0; rw [ih]; grind only
    rw [AnticommutingDefect.sumCongrMem T.reps F (fun _ => (0:R)) zero,absent] at tot; grind only
  obtain ⟨z,_,hz⟩ := somePos
  refine ⟨⟨z,?_⟩⟩; intro q hq
  have shift := groupSumShift G q hq (fun v => (chi z v:R)*wordSign v)
  have eq (v : Word n) (hv : v∈G.labels) :
      (chi z (wordAdd v q):R)*wordSign (wordAdd v q)=(chi z q*wordSign q)*(chi z v*wordSign v) := by
    rw [characterAddRight,signAdd]; have h := (G.criterion v).mp hv q hq
    unfold chi; rw [h]; simp only [phase,Bool.false_eq_true,ite_false]; grind only
  rw [AnticommutingDefect.sumCongrMem G.labels _ _ eq,←sumOverMulLeft] at shift
  have eqF : (chi z q*wordSign q)*F z=F z := by
    change (chi z q*wordSign q)*(half^n*sumOver G.labels (fun v => chi z v*wordSign v))=_
    dsimp only [F,transform]; have m := congrArg (fun u : R => half^n*u) shift; grind only
  rw [MixedDefect.oddWordTransposeSign] at eqF; unfold chi phase at eqF
  cases h : oddWord q <;> cases e : anti z q <;> first | rfl | (simp only [h,e,Bool.false_eq_true,ite_true,ite_false] at eqF; exact False.elim (hz (by grind only)))
theorem conjugateBlock {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (z : TransposeOffset G) (a : Word n) :
    transpose (block half L a)=block half L (wordAdd a z.offset) := by
  funext i j; unfold transpose block raw; congr 1; apply AnticommutingDefect.sumCongrMem; intro g hg
  unfold lifted; rw [wordEntryTranspose (imaginaryUnit (R:=R)) g i j,MixedDefect.oddWordTransposeSign,z.agrees g hg,charAddLeft]
  unfold chi; grind only
theorem wordBlock {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (p a : Word n) :
    matMul (qubitIndices n) (wordEntry imaginaryUnit p) (block half L a)=
      matMul (qubitIndices n) (block half L (wordAdd a p)) (wordEntry imaginaryUnit p) := by
  funext i j
  let h := (ofReal half)^n
  let W (v : Word n) := wordEntry (imaginaryUnit (R:=R)) v
  let c (a g : Word n) : ComplexScalar R := chi a g*phase (L.sign g)
  have right (a : Word n) : matMul (qubitIndices n) (W p) (block half L a) i j=
      sumOver G.labels (fun g => h*c a g*matMul (qubitIndices n) (W p) (W g) i j) := by
    unfold matMul block raw lifted; simp only [sumOverMulLeft,Lean.Grind.Semiring.mul_assoc]; rw [sumOverSwap]
    apply sumOverCongr; intro g; apply sumOverCongr; intro k; unfold h c W; grind only
  have left (b : Word n) : matMul (qubitIndices n) (block half L b) (W p) i j=
      sumOver G.labels (fun g => h*c b g*matMul (qubitIndices n) (W g) (W p) i j) := by
    unfold matMul block raw lifted; simp only [sumOverMulRight,sumOverMulLeft,Lean.Grind.Semiring.mul_assoc]; rw [sumOverSwap]
    apply sumOverCongr; intro g; apply sumOverCongr; intro k; unfold h c W; grind only
  change matMul _ (W p) (block half L a) i j=matMul _ (block half L _) (W p) i j
  rw [right,left]; apply sumOverCongr; intro g; unfold c W; rw [PhysicalAntiQuartic.wordCommutation imaginaryUnit imaginaryUnit_sq p g i j,charAddLeft]; grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.StabilizerOddSector
end

section
namespace RankSeven.CharacterFourOrbits
open Lean.Grind Pauli
variable {α R : Type} [Lean.Grind.CommRing R]
structure Action (α : Type) where
  x : α→α
  y : α→α
  xx : ∀i,x (x i)=i
  yy : ∀i,y (y i)=i
  commute : ∀i,y (x i)=x (y i)
  xFree : ∀i,i≠x i
  yFree : ∀i,i≠y i
  different : ∀i,x i≠y i
def orbit (H : Action α) (i : α) := [i,H.x i,H.y i,H.x (H.y i)]
theorem orbitNodup (H : Action α) (i : α) : (orbit H i).Nodup := by
  have first : i≠H.x (H.y i) := by intro h; have m := congrArg H.x h; rw [H.xx] at m; exact H.different i m
  have both : H.x i≠H.x (H.y i) := by intro h; have m := congrArg H.x h; rw [H.xx,H.xx] at m; exact H.yFree i m
  simp [orbit,H.xFree,H.yFree,H.different,first,both]
private theorem sumPerm {xs ys : List α} (p : xs.Perm ys) (f : α→ R) : sumOver xs f=sumOver ys f := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (fun v => f a+v) ih
  | swap a b xs => change f b+(f a+_)=f a+(f b+_); grind only
  | trans _ _ ih jh => exact ih.trans jh
open PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform StabilizerPairedCharacters
open StabilizerSmallCodes StabilizerOddSector
abbrev Line {n : Nat} {G : MaximalFamily n} (T : Transversal G) := {p : Word n // p∈T.reps}
noncomputable def shift {n : Nat} {G : MaximalFamily n} (T : Transversal G) (w : Word n) (i : Line T) : Line T :=
  ⟨representative T (wordAdd i.val w),(represents T _).1⟩
private theorem cancelRight {n : Nat} (x y w : Word n) : wordAdd (wordAdd x w) (wordAdd y w)=wordAdd x y := by
  rw [wordAddComm y w,←wordAddAssoc,wordAddCancel]
private theorem cancelLeft {n : Nat} (w x y : Word n) : wordAdd (wordAdd w x) (wordAdd w y)=wordAdd x y := by
  rw [wordAddComm w x,wordAddComm w y,cancelRight]
theorem repCongr {n : Nat} {G : MaximalFamily n} (T : Transversal G) {x y : Word n} (h : equiv G x y) :
    representative T x=representative T y := repClass T _ _ (represents T y).1 (StabilizerCosetTransform.trans h (represents T y).2)
theorem shiftSum {n : Nat} {G : MaximalFamily n} (T : Transversal G) (v w : Word n) (i : Line T) :
    shift T w (shift T v i)=shift T (wordAdd v w) i := by
  apply Subtype.ext; apply repCongr
  change wordAdd (wordAdd (representative T (wordAdd i.val v)) w) (wordAdd i.val (wordAdd v w))∈G.labels
  rw [←wordAddAssoc i.val v w,cancelRight]; exact StabilizerCosetTransform.symm (represents T _).2
theorem shiftTwice {n : Nat} {G : MaximalFamily n} (T : Transversal G) (w : Word n) (i : Line T) : shift T w (shift T w i)=i :=
  Subtype.ext (mateInvol T w i.val i.property)
theorem shiftFree {n : Nat} {G : MaximalFamily n} (T : Transversal G) (w : Word n) (hw : w∉G.labels) (i : Line T) : i≠shift T w i :=
  fun e => mateDifferent T w hw i.val (congrArg Subtype.val e)
theorem shiftDifferent {n : Nat} {G : MaximalFamily n} (T : Transversal G) (v w : Word n) (h : wordAdd v w∉G.labels) (i : Line T) :
    shift T v i≠shift T w i := by
  intro e; apply h
  have f := (represents T (wordAdd i.val v)).2
  have j := (represents T (wordAdd i.val w)).2
  have k := congrArg Subtype.val e
  change representative T (wordAdd i.val v)=representative T (wordAdd i.val w) at k
  rw [k] at f
  have m := StabilizerCosetTransform.trans f (StabilizerCosetTransform.symm j)
  change wordAdd (wordAdd i.val v) (wordAdd i.val w)∈G.labels at m; rwa [cancelLeft] at m
noncomputable def characterAction {n : Nat} {G : MaximalFamily n} (T : Transversal G) (v w : Word n)
    (hv : v∉G.labels) (hw : w∉G.labels) (hvw : wordAdd v w∉G.labels) : Action (Line T) :=
  ⟨shift T v,shift T w,shiftTwice T v,shiftTwice T w,fun i => by rw [shiftSum,shiftSum,wordAddComm v w],
    shiftFree T v hv,shiftFree T w hw,shiftDifferent T v w hvw⟩
theorem linesNodup {n : Nat} {G : MaximalFamily n} (T : Transversal G) : T.reps.attach.Nodup := by
  have nd : (T.reps.attach.map Subtype.val).Nodup := by rw [List.attach_map_subtype_val]; exact T.nodup
  exact List.Pairwise.of_map Subtype.val (fun _ _ h e => h (congrArg Subtype.val e)) nd
theorem lineSum {n : Nat} {G : MaximalFamily n} (T : Transversal G) (f : Word n→ R) :
    sumOver T.reps.attach (fun a => f a.val)=sumOver T.reps f := by
  conv => rhs; rw [←List.attach_map_subtype_val T.reps]
  simp only [sumOver,List.map_map,Function.comp_def]
theorem translationSum {n : Nat} {G : MaximalFamily n} (T : Transversal G) (w : Word n) (f : Line T→ R) :
    sumOver T.reps.attach (fun a => f (shift T w a))=sumOver T.reps.attach f := by
  classical
  let xs := T.reps.attach
  have invol := shiftTwice T w
  have nd : (xs.map (shift T w)).Nodup := List.Pairwise.map _ (fun a b (ne : a≠b) eq =>
    ne (by have e := congrArg (shift T w) eq; simpa only [invol] using e)) (linesNodup T)
  have perm : (xs.map (shift T w)).Perm xs := by
    apply List.perm_iff_count.mpr; intro a; rw [nd.count,(linesNodup T).count]
    have moved : a∈xs.map (shift T w) := List.mem_map.mpr ⟨shift T w a,List.mem_attach _ _,invol a⟩
    simp only [moved,List.mem_attach,ite_true]
  simpa only [sumOver,List.map_map,Function.comp_def] using sumPerm perm f
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end RankSeven.CharacterFourOrbits
end
section
namespace RankSeven.FiniteProjectionAngles
open Lean.Grind Pauli ComplexScalar SlaterUnionBound
open PhysicalPairedReduction (dagger)
open PauliPairContraction (image normSum)
variable {R α β γ : Type} [Lean.Grind.CommRing R]
def addM (A B : α→β→ ComplexScalar R) (i : α) (j : β) := A i j+B i j
def subM (A B : α→β→ ComplexScalar R) (i : α) (j : β) := A i j-B i j
def compl [DecidableEq α] (P : Mx α R) := subM ident P
structure Projection (xs : List α) (P : Mx α R) : Prop where
  herm : dagger P=P
  square : matMul xs P P=P
theorem addLeft (xs : List β) (A B : α→β→ ComplexScalar R) (M : β→γ→ ComplexScalar R) :
    matMul xs (addM A B) M=addM (matMul xs A M) (matMul xs B M) := by
  funext i j; unfold matMul addM; simp only [Lean.Grind.Semiring.right_distrib,sumOverAdd]
theorem subLeft (xs : List β) (A B : α→β→ ComplexScalar R) (M : β→γ→ ComplexScalar R) :
    matMul xs (subM A B) M=subM (matMul xs A M) (matMul xs B M) := by
  funext i j; unfold matMul subM; rw [←Compression.sumOverSub]; apply sumOverCongr; intro k; grind only
theorem addRight (xs : List β) (M : α→β→ ComplexScalar R) (A B : β→γ→ ComplexScalar R) :
    matMul xs M (addM A B)=addM (matMul xs M A) (matMul xs M B) := by
  funext i j; unfold matMul addM; simp only [Lean.Grind.Semiring.left_distrib,sumOverAdd]
theorem subRight (xs : List β) (M : α→β→ ComplexScalar R) (A B : β→γ→ ComplexScalar R) :
    matMul xs M (subM A B)=subM (matMul xs M A) (matMul xs M B) := by
  funext i j; unfold matMul subM; rw [←Compression.sumOverSub]; apply sumOverCongr; intro k; grind only
theorem idLeft [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (A : α→β→ ComplexScalar R) : matMul xs ident A=A := by
  funext i j; change sumOver xs (fun k => ident i k*A k j)=A i j
  conv => rhs; rw [←ExteriorPauliBase.sumOnIndex xs i (fun k => A k j) nd (full i)]
  apply sumOverCongr; intro k; by_cases eq : i=k <;> simp [ident,eq] <;> grind only
theorem idRight [DecidableEq β] (xs : List β) (nd : xs.Nodup) (full : ∀i,i∈xs) (A : α→β→ ComplexScalar R) : matMul xs A ident=A := by
  funext i j; change sumOver xs (fun k => A i k*ident k j)=A i j
  conv => rhs; rw [←ExteriorPauliBase.sumOnIndex xs j (fun k => A i k) nd (full j)]
  apply sumOverCongr; intro k; by_cases eq : k=j <;> simp [ident,eq,Eq.comm] <;> grind only
theorem dagAdd (A B : α→β→ ComplexScalar R) : dagger (addM A B)=addM (dagger A) (dagger B) := by
  funext i j; exact ComplexScalar.star_add _ _
theorem dagSub (A B : α→β→ ComplexScalar R) : dagger (subM A B)=subM (dagger A) (dagger B) := by
  funext i j; change ComplexScalar.star (A j i-B j i)=ComplexScalar.star (A j i)-ComplexScalar.star (B j i)
  apply ComplexScalar.ext <;> simp <;> grind only
theorem dagId [DecidableEq α] : dagger (ident (R:=R) (α:=α))=ident := by
  funext i j; change ComplexScalar.star (ident j i)=ident i j
  by_cases e : i=j <;> simp [ident,e,Eq.comm] <;> apply ComplexScalar.ext <;> simp <;> grind only
theorem complement [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (P : Mx α R) (p : Projection xs P) :
    Projection xs (compl P) := by
  constructor
  · unfold compl; rw [dagSub,dagId,p.herm]
  · unfold compl; rw [subLeft,subRight,subRight,idLeft xs nd full,idLeft xs nd full,idRight xs nd full,p.square]
    funext i j; unfold subM; grind only
theorem energySub (xs : List α) (A B : Mx α R) (z : α→ ComplexScalar R) : energy xs (subM A B) z=energy xs A z-energy xs B z := by
  let Z (i : α) (_ : Unit) := z i
  change (matMul xs (dagger Z) (matMul xs (subM A B) Z) () ()).re=_
  rw [subLeft,subRight]; exact re_sub _ _
theorem energyAdd (xs : List α) (A B : Mx α R) (z : α→ ComplexScalar R) : energy xs (addM A B) z=energy xs A z+energy xs B z := by
  let Z (i : α) (_ : Unit) := z i
  change (matMul xs (dagger Z) (matMul xs (addM A B) Z) () ()).re=_
  rw [addLeft,addRight]; exact re_add _ _
theorem energyNorm (xs : List α) (P : Mx α R) (p : Projection xs P) (z : α→ ComplexScalar R) :
    energy xs P z=normSum xs (image xs P z) := by
  have e : matMul xs (dagger P) P=P := by rw [p.herm,p.square]
  conv => lhs; rw [←e]
  exact energyGram xs xs P z
theorem imageComp (xs : List β) (ys : List γ) (A : α→β→ ComplexScalar R) (B : β→γ→ ComplexScalar R) (z : γ→ ComplexScalar R) :
    image xs A (image ys B z)=image ys (matMul xs A B) z := by
  let Z (i : γ) (_ : Unit) := z i
  funext i; exact (congrFun (congrFun (matMulAssoc xs ys A B Z).symm i) ())
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem contract [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (P : Mx α R) (p : Projection xs P) (z : α→ ComplexScalar R) :
    normSum xs (image xs P z)≤ normSum xs z := by
  have q := complement xs nd full P p
  have non := energyNonnegative xs (show Gram (compl P) from ⟨α,xs,compl P,by rw [q.herm,q.square]⟩) z
  rw [compl,energySub,energyIdentity xs nd full,energyNorm xs P p] at non; grind only
end RankSeven.FiniteProjectionAngles
end
section
namespace RankSeven.PhysicalProjectionAngles
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPairedCharacters StabilizerPopulationRounding StabilizerOddSector StabilizerSmallCodes CharacterFourOrbits
open FiniteProjectionAngles SlaterUnionBound
open PauliPairContraction (normSum image)
open PhysicalPairedReduction (dagger)
open PhysicalCompressionEffect (OrthonormalFrame)
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def code {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (a b : Word n) := addM (block half L a) (block half L b)
def test {n : Nat} (p : Word n) (x : Basis n→ ComplexScalar R) (t : Basis n) := ComplexScalar.star (StabilizerCharacterBasis.act p x t)
theorem lineProjection {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (a : Word n) :
    Projection (qubitIndices n) (block half L a) := by
  refine ⟨blockHerm half L a,?_⟩; have e := blockIsometry half h2 L a; rwa [blockHerm] at e
theorem codeProjection {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (a b : Word n)
    (apart : ¬equiv G a b) : Projection (qubitIndices n) (code half L a b) := by
  have ab : wordAdd a b∉G.labels := apart; have ba : wordAdd b a∉G.labels := fun h => apart (StabilizerCosetTransform.symm h)
  constructor
  · unfold code; rw [dagAdd,blockHerm,blockHerm]
  · unfold code; rw [addLeft,addRight,addRight,(lineProjection half h2 L a).square,(lineProjection half h2 L b).square,
      blockProduct half h2 L a b,blockProduct half h2 L b a,if_neg ab,if_neg ba]
    funext i j; unfold addM; grind only
theorem lineTransport {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (z : TransposeOffset G)
    (p a : Word n) (x : Basis n→ ComplexScalar R) :
    pop half L a (test p x)=pop half L (wordAdd (wordAdd a z.offset) p) x := by
  let amb := qubitIndices n
  let B a := block half L a
  let W := wordEntry (imaginaryUnit (R:=R)) p
  let u := StabilizerCharacterBasis.act p x
  let b := wordAdd a z.offset
  have flip (i j : Basis n) : B a i j=ComplexScalar.star (B b i j) := by
    have tr := congrFun (congrFun (conjugateBlock half L z a) i) j
    change B a j i=B b i j at tr; rw [←tr]; exact (congrFun (congrFun (blockHerm (R:=R) half L a) i) j).symm
  have conjugate (i : Basis n) : image amb (B a) (test p x) i=ComplexScalar.star (image amb (B b) u i) := by
    unfold image; rw [ComplexExterior.starSumOver]; apply sumOverCongr; intro j; rw [flip,ComplexScalar.star_mul]; rfl
  have b' := wordAddCancel b p
  have exchanged := wordBlock half L p (wordAdd b p)
  rw [b'] at exchanged
  change matMul amb W (B (wordAdd b p))=matMul amb (B b) W at exchanged
  have move : image amb (B b) u=image amb W (image amb (B (wordAdd b p)) x) := by
    change image amb (B b) (image amb W x)=_; rw [imageComp,←exchanged,←imageComp]
  have normEq (v : Basis n→ ComplexScalar R) : normSum amb (fun j => ComplexScalar.star (v j))=normSum amb v := by unfold normSum; simp only [normSq_star]
  unfold pop; rw [energyNorm _ _ (lineProjection half h2 L a),energyNorm _ _ (lineProjection half h2 L _)]
  change normSum amb (image amb (B a) (test p x))=normSum amb (image amb (B (wordAdd b p)) x)
  rw [funext conjugate,normEq,move]; exact PauliPairContraction.wordIsometry p _
end RankSeven.PhysicalProjectionAngles
end

section
namespace RankSeven.AnchorSteiner
open Pauli PauliEdgeBlocks HeavyPauliGroup CharacterFourOrbits StabilizerCosetTransform
variable {n : Nat} {G : MaximalFamily n} {T : Transversal G}
def plane (a r b c : Line T) :=
  wordAdd (wordAdd (wordAdd a.val r.val) b.val) c.val ∈ G.labels
theorem swapAnchorTriple (a r b c : Line T) : plane a r b c ↔ plane a b r c := by
  unfold plane
  rw [wordAddAssoc a.val r.val b.val,wordAddComm r.val b.val,←wordAddAssoc]
theorem swapTail (a r b c : Line T) : plane a r b c ↔ plane a r c b := by
  unfold plane
  rw [wordAddAssoc _ b.val c.val,wordAddComm b.val c.val,←wordAddAssoc]
theorem uniqueMate (a r b c y : Line T) (hc : plane a r b c) (hy : plane a r b y) :
    c=y := by
  let w:=wordAdd (wordAdd a.val r.val) b.val
  have together:=addMem G (wordAdd w c.val) (wordAdd w y.val) hc hy
  have ce : wordAdd (wordAdd w c.val) (wordAdd w y.val)=wordAdd c.val y.val := by
    rw [wordAddComm w c.val,←wordAddAssoc,wordAddCancel]
  rw [ce] at together
  exact Subtype.ext (T.separated _ c.property _ y.property together)
def row (p : α → Bool) : List α → Nat
  | [] => 0
  | b::bs => (if p b then 1 else 0)+row p bs
def pairs (p : α → α → Bool) : List α → Nat
  | [] => 0
  | b::bs => row (p b) bs + pairs p bs
def triples (p : α → α → α → Bool) : List α → Nat
  | [] => 0
  | b::bs => pairs (p b) bs + triples p bs
def degree (p : α → α → Bool) (target : List α) : List α → Nat
  | [] => 0
  | b::bs => row (p b) target + degree p target bs
private theorem rowZero {p : α → Bool} {xs : List α} (h : ∀ x ∈ xs, p x=false) : row p xs=0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [row,h b List.mem_cons_self,ih (fun x hx=> h x (List.mem_cons_of_mem _ hx))]
private theorem rowOne (p : α → Bool) (unique : ∀ u v, p u=true → p v=true → u=v)
    (xs : List α) (nd : xs.Nodup) : row p xs ≤ 1 := by
  induction xs with
  | nil => simp [row]
  | cons b bs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    cases hb : p b with
    | false => simpa [row,hb] using ih tail
    | true =>
      have zero : row p bs=0 := rowZero (fun y hy => by
        cases e : p y
        · rfl
        · exact False.elim (out ((unique y b e hb) ▸ hy)))
      simp [row,hb,zero]
private theorem degreeMore (p : α → α → Bool) (symm : ∀u v, p u v=p v u)
    (b : α) (xs ys : List α) :
    degree p (b::xs) ys = row (p b) ys + degree p xs ys := by
  induction ys with
  | nil => rfl
  | cons c cs ih => simp only [degree,row,ih,symm c b]; omega
private theorem doublePairs (p : α → α → Bool) (symm : ∀u v,p u v=p v u) (xs : List α) :
    2*pairs p xs ≤ degree p xs xs := by
  induction xs with
  | nil => simp [pairs,degree]
  | cons b bs ih => simp only [pairs,degree,row,degreeMore p symm]; omega
private theorem degreeBound (p : α → α → Bool)
    (unique : ∀ b u v,p b u=true → p b v=true → u=v) (xs : List α) (nd : xs.Nodup) (ys : List α) :
    degree p xs ys≤ ys.length := by
  induction ys with
  | nil => simp [degree]
  | cons y ys ih =>
    have h:=rowOne _ (unique y) xs nd
    simp only [degree,List.length_cons]; omega
theorem pairsBound (p : α → α → Bool) (symm : ∀u v,p u v=p v u)
    (unique : ∀ b u v,p b u=true → p b v=true → u=v) (xs : List α) (nd : xs.Nodup) :
    2*pairs p xs≤ xs.length := Nat.le_trans (doublePairs p symm xs) (degreeBound p unique xs nd xs)
noncomputable def hit (a r b c : Line T) : Bool := @decide (plane a r b c) (Classical.propDecidable _)
private theorem hitProp (a r b c : Line T) : hit a r b c = true ↔ plane a r b c := @decide_eq_true_eq (plane a r b c) (Classical.propDecidable _) |> Iff.of_eq
private theorem eqHitBool {u v : Bool} (h : u=true ↔ v=true) : u=v := by cases u <;> cases v <;> simp_all
noncomputable def score (a : Line T) := triples (hit a)
theorem addedAtHead (a r : Line T) (xs : List (Line T)) (nd : xs.Nodup) :
    score a (r::xs) ≤ score a xs + xs.length/2 := by
  have symm (u v : Line T) : hit a r u v=hit a r v u :=
    by apply eqHitBool; rw [hitProp,hitProp]; exact swapTail a r u v
  have unique (b u v : Line T) (hu : hit a r b u=true) (hv : hit a r b v=true) : u=v :=
    uniqueMate a r b u v ((hitProp _ _ _ _).mp hu) ((hitProp _ _ _ _).mp hv)
  have bound := pairsBound _ symm unique xs nd
  change pairs (hit a r) xs + triples (hit a) xs ≤ triples (hit a) xs + xs.length/2
  omega
private theorem rowPerm {x y : List α} (h : x.Perm y) (p : α → Bool) : row p x=row p y := by
  induction h with
  | nil => rfl
  | cons z _ ih => simp [row,ih]
  | swap u v w => simp only [row]; omega
  | trans _ _ ih ij => exact ih.trans ij
private theorem pairsPerm (p : α → α → Bool) (symm : ∀u v,p u v=p v u) {xs ys : List α}
    (h : xs.Perm ys) : pairs p xs=pairs p ys := by
  induction h with
  | nil => rfl
  | cons z h ih => simp [pairs,ih,rowPerm h]
  | swap u v w => simp only [pairs,row,symm u v]; omega
  | trans _ _ ih ij => exact ih.trans ij
theorem scorePerm (a : Line T) {xs ys : List (Line T)} (h : xs.Perm ys) : score a xs=score a ys := by
  have swap (r u v : Line T) : hit a r u v=hit a r v u := by apply eqHitBool; rw [hitProp,hitProp]; exact swapTail a r u v
  unfold score
  induction h with
  | nil => rfl
  | cons z h ih => simp only [triples,pairsPerm (hit a z) (swap z) h,ih]
  | swap u v w =>
    have e : hit a u v=hit a v u := funext (fun c=> by apply eqHitBool; rw [hitProp,hitProp]; exact swapAnchorTriple a u v c)
    simp only [triples,pairs,e]; omega
  | trans _ _ ih ij => exact ih.trans ij
theorem insertion (a r : Line T) {xs ys : List (Line T)} (related : ys.Perm (r::xs)) (nd : xs.Nodup) :
    score a ys ≤ score a xs + xs.length/2 :=
  (scorePerm a related).symm ▸ addedAtHead a r xs nd
end RankSeven.AnchorSteiner
end
section
namespace RankSeven.AnchorSteinerTest
open Lean.Grind Pauli ComplexScalar CharacterFourOrbits HeavyPauliGroup StabilizerCosetTransform AnchorSteiner
variable {R I J : Type} [Lean.Grind.CommRing R]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance : NatCast R := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
def mass (L : List I) (v : I → (ComplexScalar R)) : R := sumOver L fun i => normSq (v i)
def mask (s : I → Nat) (k : Nat) (v : I → (ComplexScalar R)) (i : I) : (ComplexScalar R) := if k < s i then v i else 0
def total (L : List I) (s : I → Nat) (v : I → (ComplexScalar R)) : R := sumOver L fun i => (s i:R) * normSq (v i)
def levels (L : List I) (s : I → Nat) (v : I → (ComplexScalar R)) : Nat → R
  | 0 => 0
  | k+1 => levels L s v k + mass L (mask s k v)
private theorem sumLe (L : List I) {f g : I→ R} (h : ∀i∈L, f i≤ g i) :
    sumOver L f≤ sumOver L g := by
  induction L with
  | nil => exact Std.le_refl _
  | cons i L ih =>
    have e:=h i List.mem_cons_self
    have t:=ih (fun a ha=> h a (List.mem_cons_of_mem _ ha))
    change f i+sumOver L f≤ g i+sumOver L g; grind only
private theorem sumEq {V : Type} [Lean.Grind.CommRing V] (L : List I) {f g : I→ V}
    (h : ∀i∈L, f i=g i) : sumOver L f=sumOver L g := by
  unfold sumOver; rw [List.map_congr_left (fun i hi=> h i hi)]
theorem maskMassLe (L : List I) (s : I→ Nat) (k : Nat) (v : I→(ComplexScalar R)) :
    mass L (mask s k v) ≤ mass L v := by
  apply sumLe; intro i _; unfold mask; split
  · exact Std.le_refl _
  · rw [normSq_zero]; exact normSq_nonnegative _
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem layerEq (L : List I) (s : I→ Nat) (v : I→(ComplexScalar R)) (k : Nat) :
    levels L s v k = sumOver L (fun i=>(Nat.cast (min (s i) k):R) * normSq (v i)) := by
  induction k with
  | zero =>
    change 0=_
    rw [sumEq L (g:=fun _=>(0:R)) (fun _ _=> by simp; grind only)]
    induction L with
    | nil => rfl
    | cons i L h => change 0 = 0 + sumOver L _; rw [←h]; grind only
  | succ k ih =>
    change levels L s v k + mass L (mask s k v) = _
    rw [ih]; unfold mass; rw [←sumOverAdd]; apply sumOverCongr; intro i
    by_cases e : k< s i
    · have p : min (s i) k=k := Nat.min_eq_right (by omega)
      have q : min (s i) (k+1)=k+1 := Nat.min_eq_right (by omega)
      rw [p,q]; simp only [mask,e,ite_true]; grind
    · have p : min (s i) k=s i := Nat.min_eq_left (by omega)
      have q : min (s i) (k+1)=s i := Nat.min_eq_left (by omega)
      rw [p,q]; simp only [mask,e,ite_false,normSq_zero]; grind only
private def top (L : List I) (s : I→ Nat) := (L.map s).foldr max 0
private theorem topBound (L : List I) (s : I→ Nat) (i : I) (hi : i∈L) : s i≤ top L s := by
  induction L with
  | nil => contradiction
  | cons a L h =>
    change s i≤ max (s a) (top L s)
    rcases List.mem_cons.mp hi with e|e
    · subst i; omega
    · have := h e; omega
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem levelsFull (L : List I) (s : I→ Nat) (v : I→(ComplexScalar R)) {N : Nat} (enough : top L s≤ N) :
    levels L s v N=total L s v := by
  rw [layerEq]; apply sumEq; intro i hi
  have h:=topBound L s i hi; rw [Nat.min_eq_left (Nat.le_trans h enough)]
end RankSeven.AnchorSteinerTest
end
section
namespace RankSeven.AnchorExteriorCreation
open Lean.Grind Pauli ComplexScalar AnchorSteinerTest
variable {R I : Type} [Lean.Grind.CommRing R]
def raise (y : I→(ComplexScalar R)) : (L : List I) → (Basis L.length→(ComplexScalar R)) → (Basis L.length→(ComplexScalar R))
  | [],_,_ => 0
  | _::L,v,(false,z) => raise y L (fun w=> v (false,w)) z
  | i::L,v,(true,z) => y i*v (false,z)-raise y L (fun w=> v (true,w)) z
def lower (y : I→(ComplexScalar R)) : (L : List I) → (Basis L.length→(ComplexScalar R)) → (Basis L.length→(ComplexScalar R))
  | [],_,_ => 0
  | i::L,v,(false,z) => ComplexScalar.star (y i)*v (true,z)+lower y L (fun w=> v (false,w)) z
  | _::L,v,(true,z) => -lower y L (fun w=> v (true,w)) z
def gram {d : Nat} (f g : Basis d→(ComplexScalar R)) := sumOver (qubitIndices d) fun z=> ComplexScalar.star (f z)*g z
private theorem sumBits {V : Type} [Lean.Grind.CommRing V] {d : Nat} (f : Basis (d+1)→ V) :
    sumOver (qubitIndices (d+1)) f = sumOver (qubitIndices d) (fun z=> f (false,z))+
      sumOver (qubitIndices d) (fun z=> f (true,z)) := by
  change Bool × Basis d → V at f
  change sumOver (productIndices [false,true] (qubitIndices d)) f=_
  have app (xs ys : List V) : (xs++ys).sum=xs.sum+ys.sum := by
    induction xs with
    | nil => change ys.sum=0+ys.sum; grind only
    | cons v xs ih => change v+(xs++ys).sum=v+xs.sum+ys.sum; rw [ih]; grind only
  simp [sumOver,productIndices,List.map_append,app,List.map_map,Function.comp_def]
private theorem gramBits {d : Nat} (f g : Basis (d+1)→(ComplexScalar R)) :
    gram f g=gram (fun z=> f (false,z)) (fun z=> g (false,z))+gram (fun z=> f (true,z)) (fun z=> g (true,z)) := sumBits _
private theorem leftAdd {d : Nat} (f g v : Basis d→(ComplexScalar R)) :
    gram (fun z=> f z+g z) v=gram f v+gram g v := by
  unfold gram; rw [←sumOverAdd]; apply sumOverCongr; intro z; rw [ComplexScalar.star_add]; grind only
private theorem rightAdd {d : Nat} (f g v : Basis d→(ComplexScalar R)) :
    gram v (fun z=> f z+g z)=gram v f+gram v g := by
  unfold gram; rw [←sumOverAdd]; apply sumOverCongr; intro z; grind only
private theorem leftScale {d : Nat} (c : (ComplexScalar R)) (f v : Basis d→(ComplexScalar R)) :
    gram (fun z=> c*f z) v=ComplexScalar.star c*gram f v := by
  unfold gram; rw [sumOverMulLeft]; apply sumOverCongr; intro z; rw [ComplexScalar.star_mul]; grind only
private theorem rightScale {d : Nat} (c : (ComplexScalar R)) (f v : Basis d→(ComplexScalar R)) :
    gram v (fun z=> c*f z)=c*gram v f := by
  unfold gram; rw [sumOverMulLeft]; apply sumOverCongr; intro z; grind only
private theorem starNeg (z : (ComplexScalar R)) : ComplexScalar.star (-z) = -ComplexScalar.star z := by apply ComplexScalar.ext <;> simp <;> grind only
private theorem leftNeg {d : Nat} (f v : Basis d→(ComplexScalar R)) : gram (fun z=> -f z) v= -gram f v := by
  have e (z:Basis d) : -f z=(-1)*f z := by grind only
  rw [show (fun z=> -f z)=fun z=>(-1)*f z from funext e,leftScale,starNeg]
  have one : ComplexScalar.star (1:(ComplexScalar R))=1 := by apply ComplexScalar.ext <;> simp <;> grind only
  rw [one]; grind only
private theorem rightNeg {d : Nat} (f v : Basis d→(ComplexScalar R)) : gram v (fun z=> -f z)= -gram v f := by
  have e (z:Basis d) : -f z=(-1)*f z := by grind only
  rw [show (fun z=> -f z)=fun z=>(-1)*f z from funext e,rightScale]; grind only
private theorem leftSub {d : Nat} (f g v : Basis d→(ComplexScalar R)) :
    gram (fun z=> f z-g z) v=gram f v-gram g v := by
  have e (z:Basis d) : f z-g z=f z+-g z := by grind only
  rw [show (fun z=> f z-g z)=fun z=> f z+-g z from funext e,leftAdd,leftNeg]; grind only
private theorem rightSub {d : Nat} (f g v : Basis d→(ComplexScalar R)) :
    gram v (fun z=> f z-g z)=gram v f-gram v g := by
  have e (z:Basis d) : f z-g z=f z+-g z := by grind only
  rw [show (fun z=> f z-g z)=fun z=> f z+-g z from funext e,rightAdd,rightNeg]; grind only
theorem adjoint (y : I→(ComplexScalar R)) (L : List I) (f g : Basis L.length→(ComplexScalar R)) :
    gram (raise y L f) g=gram f (lower y L g) ∧ gram (lower y L f) g=gram f (raise y L g) := by
  induction L with
  | nil =>
    have zero : ComplexScalar.star (0:(ComplexScalar R))=0 := by apply ComplexScalar.ext <;> simp <;> grind only
    change (ComplexScalar.star 0*g ()+0=ComplexScalar.star (f ())*0+0) ∧ (ComplexScalar.star 0*g ()+0=ComplexScalar.star (f ())*0+0)
    rw [zero]; grind only
  | cons i L ih =>
    rw [gramBits (raise y (i::L) f) g,gramBits f (lower y (i::L) g),
        gramBits (lower y (i::L) f) g,gramBits f (raise y (i::L) g)]
    simp only [raise,lower,leftSub,rightSub,leftAdd,rightAdd,leftNeg,rightNeg,leftScale,rightScale,ComplexScalar.star_star]
    have e:=ih (fun z=> f (false,z)) (fun z=> g (false,z))
    have h:=ih (fun z=> f (true,z)) (fun z=> g (true,z))
    grind only
theorem carGram (y : I→(ComplexScalar R)) (L : List I) (f g : Basis L.length→(ComplexScalar R)) :
    gram (raise y L f) (raise y L g)+gram (lower y L f) (lower y L g)=
      ofReal (sumOver L (fun i=> normSq (y i)))*gram f g := by
  induction L with
  | nil =>
    have zero : ofReal (0:R)=(0:(ComplexScalar R)) := rfl
    change (ComplexScalar.star 0*0+0)+(ComplexScalar.star 0*0+0)=ofReal 0*(ComplexScalar.star (f ())*g ()+0)
    rw [zero]; grind only
  | cons i L ih =>
    rw [gramBits (raise y (i::L) f) (raise y (i::L) g),gramBits (lower y (i::L) f) (lower y (i::L) g),gramBits f g]
    simp only [raise,lower,leftSub,rightSub,leftAdd,rightAdd,leftNeg,rightNeg,leftScale,rightScale,ComplexScalar.star_star]
    have e:=ih (fun z=> f (false,z)) (fun z=> g (false,z))
    have h:=ih (fun z=> f (true,z)) (fun z=> g (true,z))
    have c:=adjoint y L (fun z=> f (false,z)) (fun z=> g (true,z))
    have d:=adjoint y L (fun z=> f (true,z)) (fun z=> g (false,z))
    have prod:=ComplexScalar.star_mul_self (y i)
    have emb : ofReal (sumOver (i::L) (fun j=> normSq (y j)))=
      ofReal (normSq (y i))+ofReal (sumOver L (fun j=> normSq (y j))) := by
      apply ComplexScalar.ext <;> simp [sumOver]; grind only
    rw [emb]; grind only
end RankSeven.AnchorExteriorCreation
end
section
namespace RankSeven.AnchorExteriorFive
open Lean.Grind Pauli ComplexScalar CharacterFourOrbits HeavyPauliGroup StabilizerCosetTransform
open AnchorSteiner AnchorSteinerTest AnchorExteriorCreation
variable {R I : Type} [Lean.Grind.CommRing R]
def occupied : (L : List I) → Basis L.length → List I
  | [],_ => []
  | _::L,(false,z) => occupied L z
  | i::L,(true,z) => i::occupied L z
private theorem occSub (L : List I) (z : Basis L.length) : occupied L z ⊆ L := by
  induction L with
  | nil => exact List.Subset.refl _
  | cons i L ih =>
    rcases z with ⟨b,z⟩; cases b
    · exact fun _ h=> List.mem_cons_of_mem i (ih z h)
    · intro j hj; rcases List.mem_cons.mp hj with h|h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem i (ih z h)
theorem occNodup (L : List I) (nd : L.Nodup) (z : Basis L.length) : (occupied L z).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons i L ih =>
    obtain ⟨off,tail⟩:=List.nodup_cons.mp nd; rcases z with ⟨b,z⟩; cases b
    · exact ih tail z
    · exact List.nodup_cons.mpr ⟨fun h=> off (occSub L z h),ih tail z⟩
theorem raiseLocal (y : I→(ComplexScalar R)) (L : List I) (f g : Basis L.length→(ComplexScalar R)) (U : Basis L.length)
    (h : ∀r : I,∀S : Basis L.length,(occupied L U).Perm (r::occupied L S) → f S=g S) :
    raise y L f U=raise y L g U := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rcases U with ⟨b,z⟩; cases b
    · exact ih _ _ z (fun r S hs=> h r (false,S) hs)
    · have same:=h i (false,z) (List.Perm.refl _)
      have rest:=ih (fun w=> f (true,w)) (fun w=> g (true,w)) z (fun r S hs=> h r (true,S)
        ((hs.cons i).trans (List.Perm.swap r i _)))
      change y i*f (false,z)-_ = y i*g (false,z)-_; rw [same,rest]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end RankSeven.AnchorExteriorFive
end
section
namespace RankSeven.AnchorExteriorHomogeneous
open Lean.Grind Pauli ComplexScalar CharacterFourOrbits HeavyPauliGroup StabilizerCosetTransform
open AnchorSteiner AnchorSteinerTest AnchorExteriorCreation AnchorExteriorFive
variable {R I : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem realSum {A : Type} (L : List A) (f : A→(ComplexScalar R)) : (sumOver L f).re=sumOver L (fun i=>(f i).re) := by
  induction L with
  | nil => rfl
  | cons i L ih => change (f i+sumOver L f).re=(f i).re+sumOver L (fun i=>(f i).re); rw [re_add,ih]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem diag {d : Nat} (v : Basis d→(ComplexScalar R)) : (gram v v).re=mass (qubitIndices d) v := by
  unfold gram mass; rw [realSum]; simp only [re_star_mul_self]
theorem raiseHomogeneous (y : I→(ComplexScalar R)) (L : List I) (v : Basis L.length→(ComplexScalar R)) :
    mass (qubitIndices L.length) (raise y L v) ≤ sumOver L (fun i=> normSq (y i))*mass (qubitIndices L.length) v := by
  have sq:=congrArg ComplexScalar.re (carGram y L v v)
  simp only [re_add,diag,re_mul,im_ofReal,re_ofReal] at sq
  have pos : 0 ≤ mass (qubitIndices L.length) (lower y L v) :=
    Compression.sumOverNonnegative _ _ (fun _ _=> normSq_nonnegative _)
  grind only
theorem homogeneousCharacterFive {n : Nat} {G : MaximalFamily n} {T : Transversal G}
    (a : Line T) (L : List (Line T)) (nd : L.Nodup) (y : Line T→(ComplexScalar R))
    (v : Basis L.length→(ComplexScalar R))
    (cap : ∀S, v S≠0 → (occupied L S).length≤5) :
    let sc := fun U=> score a (occupied L U)
    let B := qubitIndices L.length
    total B sc (raise y L v) ≤ sumOver L (fun i=> normSq (y i))*(total B sc v + 2*mass B v) := by
  let sc:=fun U=> score a (occupied L U)
  let B:=qubitIndices L.length
  change total B sc (raise y L v) ≤ sumOver L (fun i=> normSq (y i))*(total B sc v + 2*mass B v)
  let e:=sumOver L (fun i=> normSq (y i))
  have pos : 0≤ e := Compression.sumOverNonnegative _ _ (fun _ _=> normSq_nonnegative _)
  have level (k : Nat) : mass B (mask sc (k+2) (raise y L v))≤ e*mass B (mask sc k v) := by
    have replace : mass B (mask sc (k+2) (raise y L v))=
        mass B (mask sc (k+2) (raise y L (mask sc k v))) := by
      apply sumOverCongr; intro U
      by_cases high : k+2 < sc U
      · simp only [mask,high,ite_true]; congr 1; apply raiseLocal; intro r S add
        by_cases sk : k< sc S
        · simp [mask,sk]
        · have van : v S=0 := Classical.byContradiction (fun nz=> by
            have len:=cap S nz
            have ins:=insertion a r add (occNodup L nd S)
            change k+2< score a (occupied L U) at high
            change ¬k< score a (occupied L S) at sk
            omega)
          simp [mask,sk,van]
      · simp only [mask,high,ite_false]
    rw [replace]
    exact Std.le_trans (maskMassLe ..) (raiseHomogeneous y L _)
  have layers (k : Nat) : levels B sc (raise y L v) (k+2)≤ e*(levels B sc v k + 2*mass B v) := by
    induction k with
    | zero =>
      simp only [levels]; have p:=maskMassLe B sc 0 (raise y L v)
      have q:=maskMassLe B sc 1 (raise y L v); have l:=raiseHomogeneous y L v
      change mass B _≤ e*mass B v at l; grind only
    | succ k ih =>
      have p:=level k
      change levels B sc _ (k+2)+_≤ e*(levels B sc _ k+_+_)
      grind only
  let N:=(B.map sc).foldr max 0
  have bound:=layers N
  rw [levelsFull B sc _ (by change N≤ N+2; omega),levelsFull B sc _ (by exact Nat.le_refl N)] at bound
  exact bound
end RankSeven.AnchorExteriorHomogeneous
end
section
namespace RankSeven.AnchorMixedCAR
open Lean.Grind Pauli ComplexScalar AnchorExteriorCreation
variable {R I : Type} [Lean.Grind.CommRing R]
def dot (L : List I) (x y : I→(ComplexScalar R)) := sumOver L fun i=> ComplexScalar.star (x i)*y i
theorem linearRaise (y : I→(ComplexScalar R)) (L : List I) (a b : (ComplexScalar R)) (f g : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    raise y L (fun w=> a*f w+b*g w) z=a*raise y L f z+b*raise y L g z := by
  induction L with
  | nil => change 0=a*0+b*0; grind only
  | cons i L ih =>
    rcases z with ⟨t,z⟩; cases t <;> simp only [raise,ih] <;> grind only
theorem linearLower (y : I→(ComplexScalar R)) (L : List I) (a b : (ComplexScalar R)) (f g : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    lower y L (fun w=> a*f w+b*g w) z=a*lower y L f z+b*lower y L g z := by
  induction L with
  | nil => change 0=a*0+b*0; grind only
  | cons i L ih =>
    rcases z with ⟨t,z⟩; cases t <;> simp only [lower,ih] <;> grind only
theorem zeroLower (y : I→(ComplexScalar R)) (L : List I) : lower y L (fun _=>0) = fun _=>0 := by
  funext z; induction L with
  | nil => rfl
  | cons _ L ih => rcases z with ⟨b,z⟩; cases b <;> simp only [lower,ih] <;> grind only
theorem negRaise (y : I→(ComplexScalar R)) (L : List I) (f : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    raise y L (fun w=> -f w) z= -raise y L f z := by
  have e : (fun w=> -f w) = (fun w=>(-1)*f w+0*f w) := by funext w; grind only
  rw [e,linearRaise]; grind only
theorem negLower (y : I→(ComplexScalar R)) (L : List I) (f : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    lower y L (fun w=> -f w) z= -lower y L f z := by
  have e : (fun w=> -f w) = (fun w=>(-1)*f w+0*f w) := by funext w; grind only
  rw [e,linearLower]; grind only
private theorem loSub (y : I→(ComplexScalar R)) (L : List I) (a : (ComplexScalar R)) (f g : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    lower y L (fun w=> a*f w-g w) z=a*lower y L f z-lower y L g z := by
  have e : (fun w=> a*f w-g w)=(fun w=> a*f w+(-1)*g w) := by funext w; grind only
  rw [e,linearLower]; grind only
private theorem loAdd (y : I→(ComplexScalar R)) (L : List I) (a : (ComplexScalar R)) (f g : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    lower y L (fun w=> a*f w+g w) z=a*lower y L f z+lower y L g z := by
  have e : (fun w=> a*f w+g w)=(fun w=> a*f w+1*g w) := by funext w; grind only
  rw [e,linearLower]; grind only
private theorem upAdd (y : I→(ComplexScalar R)) (L : List I) (a : (ComplexScalar R)) (f g : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    raise y L (fun w=> a*f w+g w) z=a*raise y L f z+raise y L g z := by
  have e : (fun w=> a*f w+g w)=(fun w=> a*f w+1*g w) := by funext w; grind only
  rw [e,linearRaise]; grind only
theorem lowerRaise (x y : I→(ComplexScalar R)) (L : List I) (f : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    lower x L (raise y L f) z+raise y L (lower x L f) z=dot L x y*f z := by
  induction L with
  | nil => change 0+0=0*f z; grind only
  | cons i L ih =>
    rcases z with ⟨b,z⟩
    have h (b : Bool) := ih (fun w=> f (b,w)) z
    have d : dot (i::L) x y=ComplexScalar.star (x i)*y i+dot L x y := rfl
    cases b <;> simp only [lower,raise,loSub,upAdd,negRaise,d] <;>
      first | (have eq:=h false; grind only) | (have eq:=h true; grind only)
theorem lowerLower (x y : I→(ComplexScalar R)) (L : List I) (f : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    lower x L (lower y L f) z= -lower y L (lower x L f) z := by
  induction L with
  | nil => change 0= -0; grind only
  | cons i L ih =>
    rcases z with ⟨b,z⟩
    have h (b : Bool) := ih (fun w=> f (b,w)) z
    cases b <;> simp only [lower,loAdd,negLower] <;>
      first | (have eq:=h false; grind only) | (have eq:=h true; grind only)
theorem push (x y : I→(ComplexScalar R)) (L : List I) (f : Basis L.length→(ComplexScalar R)) :
    lower x L (raise y L f)=fun z=> dot L x y*f z-raise y L (lower x L f) z := by
  funext z; have h:=lowerRaise x y L f z; grind only
def three (L : List I) (a b c : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) := lower c L (lower b L (lower a L f))
def two (L : List I) (a b : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) := lower b L (lower a L f)
def contracted (L : List I) (y a b c : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) (z:Basis L.length) :=
    dot L a y*two L b c f z-dot L b y*two L a c f z+dot L c y*two L a b f z
theorem triplePush (L : List I) (y a b c : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    three L a b c (raise y L f) z = contracted L y a b c f z-raise y L (three L a b c f) z := by
  unfold three contracted two
  rw [push a y L f,funext (loSub b L (dot L a y) f (raise y L (lower a L f)))]
  rw [loSub,push b y L (lower a L f),loSub]
  have h:=lowerRaise c y L (lower b L (lower a L f)) z; grind only
theorem twoLower (L : List I) (y a b : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    lower y L (two L a b f) z=two L a b (lower y L f) z := by
  unfold two; rw [lowerLower y b,show lower y L (lower a L f)=(fun w=> -lower a L (lower y L f) w) from funext (lowerLower y a L f),negLower]; grind only
theorem threeLower (L : List I) (y a b c : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    lower y L (three L a b c f) z= -three L a b c (lower y L f) z := by
  change lower y L (lower c L (two L a b f)) z=_
  rw [lowerLower y c,show lower y L (two L a b f)=two L a b (lower y L f) from funext (twoLower L y a b f)]; rfl
theorem contractedLower (L : List I) (y a b c : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    lower y L (contracted L y a b c f) z = contracted L y a b c (lower y L f) z := by
  have simpForm (h : Basis L.length→(ComplexScalar R)) (w : Basis L.length) : contracted L y a b c h w =
      dot L c y*two L a b h w +(-1)*(dot L b y*two L a c h w+(-dot L a y)*two L b c h w) := by
    unfold contracted; grind only
  rw [funext (simpForm f),simpForm (lower y L f) z,linearLower,linearLower]; simp only [twoLower]
end RankSeven.AnchorMixedCAR
end
section
namespace RankSeven.AnchorTripleEnergy
open Lean.Grind Pauli ComplexScalar AnchorSteinerTest AnchorExteriorCreation AnchorMixedCAR
variable {R I : Type} [Lean.Grind.CommRing R]
private theorem reSum {J : Type} (B : List J) (f : J→(ComplexScalar R)) :
    (sumOver B f).re=sumOver B (fun i=>(f i).re) := by
  induction B with
  | nil => rfl
  | cons i B ih => change (f i+sumOver B f).re=(f i).re+sumOver B (fun i=>(f i).re); rw [re_add,ih]
theorem reGram {d : Nat} (f : Basis d→(ComplexScalar R)) : (gram f f).re = mass (qubitIndices d) f := by
  unfold gram mass; rw [reSum]; simp only [re_star_mul_self]
private theorem sumZero {V J : Type} [Lean.Grind.CommRing V] (B : List J) : sumOver B (fun _=>(0:V))=0 := by
  induction B with
  | nil => rfl
  | cons i B ih => change 0+sumOver B _=0; rw [ih]; grind only
private theorem gramZero {d : Nat} (f : Basis d→(ComplexScalar R)) :
    gram (fun _=>0) f=0 ∧ gram f (fun _=>0)=0 := by
  have z : ComplexScalar.star (0:(ComplexScalar R))=0 := by apply ComplexScalar.ext <;> simp <;> grind only
  unfold gram; simp only [z,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,sumZero,true_and]
private theorem gramDiff {d : Nat} (f g : Basis d→(ComplexScalar R)) :
    gram (fun z=> f z-g z) (fun z=> f z-g z)=gram f f+gram g g-gram f g-gram g f := by
  unfold gram; rw [←sumOverAdd,←Compression.sumOverSub,←Compression.sumOverSub]
  apply sumOverCongr; intro z
  have e : ComplexScalar.star (f z-g z)= ComplexScalar.star (f z)-ComplexScalar.star (g z) := by apply ComplexScalar.ext <;> simp <;> grind only
  rw [e]; grind only
theorem threeVacant (L : List I) (y a b c : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) (vac : lower y L f=fun _=>0) :
    lower y L (three L a b c f)=fun _=>0 := by
  funext z; rw [threeLower,vac]; unfold three; simp only [zeroLower]; grind only
theorem contractedVacant (L : List I) (y a b c : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) (vac : lower y L f=fun _=>0) :
    lower y L (contracted L y a b c f)=fun _=>0 := by
  funext z; rw [contractedLower,vac]; unfold contracted two; simp only [zeroLower]; grind only
theorem tripleEnergy (L : List I) (y a b c : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) (vac : lower y L f=fun _=>0) :
    mass (qubitIndices L.length) (contracted L y a b c f) =
    mass (qubitIndices L.length) (three L a b c (raise y L f)) -
      sumOver L (fun i=> normSq (y i))*mass (qubitIndices L.length) (three L a b c f) := by
  let v:=contracted L y a b c f
  let w:=three L a b c f
  have vz : lower y L v=fun _=>0 := contractedVacant L y a b c f vac
  have wz : lower y L w=fun _=>0 := threeVacant L y a b c f vac
  have left := (adjoint y L w v).1
  have right := (adjoint y L v w).2
  rw [vz,(gramZero w).2] at left
  rw [vz,(gramZero w).1] at right
  have car:=carGram y L w w
  rw [wz,(gramZero (fun _=>0)).1] at car
  have eq : three L a b c (raise y L f)=fun z=> v z-raise y L w z := funext (triplePush L y a b c f)
  have d := gramDiff v (raise y L w)
  rw [←eq,left,←right] at d
  have en:=congrArg ComplexScalar.re car
  have res:=congrArg ComplexScalar.re d
  simp only [re_add,re_sub,re_zero,re_mul,re_ofReal,im_ofReal,reGram] at en res
  change mass _ v = _-_ * mass _ w; grind only
end RankSeven.AnchorTripleEnergy
end
section
namespace RankSeven.HighestTailReplacement
open Lean.Grind Pauli ComplexScalar AnchorSteinerTest AnchorExteriorCreation AnchorExteriorFive AnchorMixedCAR AnchorTripleEnergy
variable {R I : Type} [Lean.Grind.CommRing R]
abbrev energy {d : Nat} (f : Basis d→(ComplexScalar R)) : R := mass (qubitIndices d) f
abbrev modeMass (L : List I) (y : I→(ComplexScalar R)) : R := sumOver L (fun i=> normSq (y i))
private theorem raiseLinear (L : List I) (y : I→(ComplexScalar R)) (a b : (ComplexScalar R)) (f g : Basis L.length→(ComplexScalar R)) :
    raise y L (fun z=> a*f z+b*g z)=fun z=> a*raise y L f z+b*raise y L g z :=
  funext (linearRaise y L a b f g)
private theorem lowerLinear (L : List I) (y : I→(ComplexScalar R)) (a b : (ComplexScalar R)) (f g : Basis L.length→(ComplexScalar R)) :
    lower y L (fun z=> a*f z+b*g z)=fun z=> a*lower y L f z+b*lower y L g z :=
  funext (linearLower y L a b f g)
theorem raiseSquare (L : List I) (y : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) :
    raise y L (raise y L f)=fun _=>0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    funext ⟨j,z⟩; cases j
    · exact congrFun (ih (fun u=> f (false,u))) z
    · simp only [raise]
      have e (u : Basis L.length) : y i * f (false,u)-raise y L (fun w=> f (true,w)) u =
          y i*f (false,u)+(-1)*raise y L (fun w=> f (true,w)) u := by grind only
      rw [funext e,raiseLinear L y (y i) (-1) (fun u=> f (false,u)) (raise y L (fun u=> f (true,u))),ih]
      grind only
theorem lowerSquare (L : List I) (y : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) :
    lower y L (lower y L f)=fun _=>0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    funext ⟨j,z⟩; cases j
    · simp only [lower]
      have e (u : Basis L.length) : ComplexScalar.star (y i)*f (true,u)+lower y L (fun w=> f (false,w)) u =
          ComplexScalar.star (y i)*f (true,u)+1*lower y L (fun w=> f (false,w)) u := by grind only
      rw [funext e,lowerLinear L y (ComplexScalar.star (y i)) 1 (fun u=> f (true,u)) (lower y L (fun u=> f (false,u))),ih]
      grind only
    · simp only [lower]
      have e (u : Basis L.length) : -lower y L (fun w=> f (true,w)) u =
          (-1)*lower y L (fun w=> f (true,w)) u+0*f (true,u) := by grind only
      rw [funext e,lowerLinear L y (-1) 0 (lower y L (fun u=> f (true,u))) (fun u=> f (true,u)),ih]
      grind only
theorem energyZero (d : Nat) : energy (R:=R) (d:=d) (fun _=>0)=0 := by
  change sumOver (qubitIndices d) (fun _=> normSq (0:(ComplexScalar R)))=0
  have e : normSq (0:(ComplexScalar R))=0 := by simp only [normSq,re_zero,im_zero]; grind only
  rw [e]
  generalize qubitIndices d=B
  induction B with
  | nil => rfl
  | cons i B ih => change 0+sumOver B _=0; rw [ih]; grind only
theorem energyCAR (L : List I) (y : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) :
    energy (raise y L f)+energy (lower y L f)=modeMass L y*energy f := by
  have h:=congrArg ComplexScalar.re (carGram y L f f)
  simp only [re_add,reGram,re_mul,im_ofReal,re_ofReal] at h
  change mass _ _+mass _ _=sumOver _ _*mass _ _; grind only
theorem energyReplacement (L : List I) (y : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) :
    modeMass L y*modeMass L y*energy f=
      energy (lower y L (raise y L f))+modeMass L y*energy (lower y L f) := by
  have a:=energyCAR L y f
  have b:=energyCAR L y (raise y L f)
  rw [raiseSquare,energyZero] at b
  grind only
theorem contractedRaise (L : List I) (y a b c : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) :
    contracted L y a b c (raise y L f)=raise y L (contracted L y a b c f) := by
  have ii:=triplePush L y a b c (raise y L f)
  rw [raiseSquare] at ii
  have form : three L a b c (raise y L f)=fun z=>1*contracted L y a b c f z+
      (-1)*raise y L (three L a b c f) z := by
    funext z; rw [triplePush]; grind only
  rw [form,raiseLinear,raiseSquare] at ii
  unfold three at ii
  simp only [zeroLower] at ii
  funext z; have h:=ii z; grind only
theorem testReplacement (L : List I) (y a b c : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R)) :
    modeMass L y*modeMass L y*energy (contracted L y a b c f)=
      energy (contracted L y a b c (lower y L (raise y L f)))+
      modeMass L y*energy (contracted L y a b c (lower y L f)) := by
  have h:=energyReplacement L y (contracted L y a b c f)
  rw [←contractedRaise,funext (contractedLower L y a b c _),funext (contractedLower L y a b c _)] at h
  exact h
theorem lowerLocal (y : I→(ComplexScalar R)) (L : List I) (f g : Basis L.length→(ComplexScalar R)) (U : Basis L.length)
    (h : ∀r : I,∀S : Basis L.length,(occupied L S).Perm (r::occupied L U) → f S=g S) :
    lower y L f U=lower y L g U := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rcases U with ⟨b,z⟩; cases b
    · have same:=h i (true,z) (List.Perm.refl _)
      have rest:=ih (fun w=> f (false,w)) (fun w=> g (false,w)) z (fun r S hs=> h r (false,S) hs)
      change ComplexScalar.star (y i)*f (true,z)+_ = ComplexScalar.star (y i)*g (true,z)+_; rw [same,rest]
    · have rest:=ih (fun w=> f (true,w)) (fun w=> g (true,w)) z (fun r S hs=> h r (true,S)
        ((hs.cons i).trans (List.Perm.swap r i _)))
      change -_ = -_; rw [rest]
theorem raiseZero (L : List I) (y : I→(ComplexScalar R)) : raise y L (fun _=>0)=fun _=>0 := by
  funext z; induction L with
  | nil => rfl
  | cons i L ih => rcases z with ⟨b,z⟩; cases b <;> simp only [raise,ih] <;> grind only
def cap (L : List I) (k : Nat) (f : Basis L.length→(ComplexScalar R)) : Prop :=
  ∀ S, f S≠0 → (occupied L S).length≤ k
theorem capRaise (L : List I) (k : Nat) (y : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R))
    (hf : cap L k f) : cap L (k+1) (raise y L f) := by
  intro U nz; apply Classical.byContradiction; intro bad
  apply nz
  rw [←congrFun (raiseZero L y) U]
  apply raiseLocal; intro r S hs
  apply Classical.byContradiction; intro ns
  have hc:=hf S ns; have eq:=hs.length_eq
  simp only [List.length_cons] at eq; omega
theorem capLower (L : List I) (k : Nat) (y : I→(ComplexScalar R)) (f : Basis L.length→(ComplexScalar R))
    (hf : cap L (k+1) f) : cap L k (lower y L f) := by
  intro U nz; apply Classical.byContradiction; intro bad
  apply nz
  rw [←congrFun (zeroLower y L) U]
  apply lowerLocal; intro r S hs
  apply Classical.byContradiction; intro ns
  have hc:=hf S ns; have eq:=hs.length_eq
  simp only [List.length_cons] at eq; omega
theorem vacantSuffices {J : Type} (L : List I) (y : I→(ComplexScalar R)) (T : List J) (a b c : J→ I→(ComplexScalar R))
    (f : Basis L.length→(ComplexScalar R)) (hf : cap L 5 f)
    [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (hn : 0< modeMass L y)
    (vacant : ∀g : Basis L.length→(ComplexScalar R), cap L 5 g → lower y L g=(fun _=>0) →
      sumOver T (fun t=> energy (contracted L y (a t) (b t) (c t) g))≤2*modeMass L y*energy g) :
    sumOver T (fun t=> energy (contracted L y (a t) (b t) (c t) f))≤2*modeMass L y*energy f := by
  let u:=lower y L (raise y L f)
  let w:=lower y L f
  let n:=modeMass L y
  let cost (g : Basis L.length→(ComplexScalar R)):=sumOver T fun t=> energy (contracted L y (a t) (b t) (c t) g)
  have hu : cap L 5 u:=capLower L 5 y _ (capRaise L 5 y f hf)
  have hw : cap L 4 w:=capLower L 4 y f hf
  have hu' := vacant u hu (lowerSquare L y _)
  have hw' := vacant w (fun S nz=> Nat.le_trans (hw S nz) (by decide)) (lowerSquare L y _)
  change cost u≤2*n*energy u at hu'
  change cost w≤2*n*energy w at hw'
  have eq : n*n*cost f=cost u+n*cost w := by
    unfold cost; rw [sumOverMulLeft T _ (n*n),sumOverMulLeft T _ n,←sumOverAdd]; apply sumOverCongr
    intro t; exact testReplacement L y (a t) (b t) (c t) f
  have ee:=energyReplacement L y f
  change n*n*energy f=energy u+n*energy w at ee
  change 0< n at hn
  have ee' : n*n*(2*n*energy f)=2*n*energy u+n*(2*n*energy w) := by grind only
  have mul:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hw' (Std.le_of_lt hn)
  have h : n*n*cost f ≤ n*n*(2*n*energy f) := by grind only
  have nn : 0< n*n:=Lean.Grind.OrderedRing.mul_pos hn hn
  change cost f≤2*n*energy f
  apply Classical.byContradiction; intro neg
  have strict : 2*n*energy f< cost f:=by grind only
  have bad := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left strict nn
  grind only
end RankSeven.HighestTailReplacement
end
section
namespace RankSeven.HighestSlaterCoordinates
open Lean.Grind Pauli ComplexScalar AnchorSteinerTest AnchorExteriorCreation AnchorExteriorFive
open AnchorMixedCAR AnchorTripleEnergy HighestTailReplacement
variable {R I J : Type} [Lean.Grind.CommRing R]
def vacuum : (d : Nat)→ Basis d→(ComplexScalar R)
  | 0,_ => 1
  | _+1,(false,z) => vacuum _ z
  | _+1,(true,_) => 0
theorem lowerVacuum (y : I→(ComplexScalar R)) (L : List I) : lower y L (vacuum L.length)=fun _=>0 := by
  funext z; induction L with
  | nil => rfl
  | cons i L ih => rcases z with ⟨j,z⟩; cases j <;> simp only [lower,vacuum,List.length_cons,ih,zeroLower] <;> grind only
private theorem zeroGram {d : Nat} (f : Basis d→(ComplexScalar R)) : gram f (fun _=>0)=0 ∧ gram (fun _=>0) f=0 := by
  have h : ComplexScalar.star (0:(ComplexScalar R))=0 := by apply ComplexScalar.ext <;> simp <;> grind only
  unfold gram; simp only [h,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,and_self]
  generalize qubitIndices d=B
  induction B with
  | nil => rfl
  | cons i B ih => change 0+sumOver B _=0; rw [ih]; grind only
private theorem scaleGram {d : Nat} (a b : (ComplexScalar R)) (f g : Basis d→(ComplexScalar R)) :
    gram (fun z=> a*f z) (fun z=> b*g z)=ComplexScalar.star a*b*gram f g := by
  unfold gram; rw [sumOverMulLeft]; apply sumOverCongr; intro z; rw [ComplexScalar.star_mul]; grind only
private theorem gramBits {d : Nat} (f g : Basis (d+1)→(ComplexScalar R)) :
    gram f g=gram (fun z=> f (false,z)) (fun z=> g (false,z))+gram (fun z=> f (true,z)) (fun z=> g (true,z)) := by
  change Bool×Basis d→(ComplexScalar R) at f g
  unfold gram
  change sumOver (productIndices [false,true] (qubitIndices d)) _=_
  have split {A B : Type} (xs : List A) (ys : List B) (F : A×B→(ComplexScalar R)) :
      sumOver (productIndices xs ys) F=sumOver xs (fun i=> sumOver ys (fun j=> F (i,j))) := by
    unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
  exact (split [false,true] (qubitIndices d) (fun z=> ComplexScalar.star (f z)*g z)).trans (by change _+(_+0)=_; grind only)
theorem vacuumGram (d : Nat) : gram (vacuum (R:=R) d) (vacuum d)=1 := by
  induction d with
  | zero =>
    change ComplexScalar.star (1:(ComplexScalar R))*1+0=1
    have z : ComplexScalar.star (1:(ComplexScalar R))=1:=by apply ComplexScalar.ext <;> simp <;> grind only
    rw [z]; grind only
  | succ d ih => rw [gramBits]; change gram (vacuum d) (vacuum d)+gram (fun _=>0) (fun _ : Basis d=>0)=1; rw [ih,(zeroGram _).1]; grind only
def synth (L : List I) (Y : J→ I→(ComplexScalar R)) : (js : List J)→(Basis js.length→(ComplexScalar R))→ Basis L.length→(ComplexScalar R)
  | [],f,z => f ()*vacuum L.length z
  | j::js,f,z => synth L Y js (fun u=> f (false,u)) z+
      raise (Y j) L (synth L Y js (fun u=> f (true,u))) z
theorem synthLinear (L : List I) (Y : J→ I→(ComplexScalar R)) (js : List J) (a b : (ComplexScalar R)) (f g : Basis js.length→(ComplexScalar R)) :
    synth L Y js (fun w=> a*f w+b*g w)=fun w=> a*synth L Y js f w+b*synth L Y js g w := by
  induction js with
  | nil => funext z; simp only [synth]; grind only
  | cons j js ih =>
    funext z; simp only [synth]
    rw [ih (fun u=> f (false,u)) (fun u=> g (false,u)), ih (fun u=> f (true,u)) (fun u=> g (true,u)),linearRaise]; grind only
def coordinate (L : List I) (Y : J→ I→(ComplexScalar R)) (a : I→(ComplexScalar R)) (j : J) := ComplexScalar.star (dot L a (Y j))
theorem lowerSynth (L : List I) (Y : J→ I→(ComplexScalar R)) (js : List J) (a : I→(ComplexScalar R)) (f : Basis js.length→(ComplexScalar R)) :
    lower a L (synth L Y js f)=synth L Y js (lower (coordinate L Y a) js f) := by
  induction js with
  | nil =>
    change lower a L (fun w=> f ()*vacuum L.length w)=fun w=>(0:(ComplexScalar R))*vacuum L.length w
    have e : (fun w=> f ()*vacuum L.length w)=(fun w=> f ()*vacuum L.length w+0*vacuum L.length w) := by funext w; grind only
    funext z; rw [e,linearLower,lowerVacuum]; grind only
  | cons j js ih =>
    let f0 := fun u=> f (false,u)
    let f1 := fun u=> f (true,u)
    let y := coordinate L Y a
    have d : ComplexScalar.star (y j)=dot L a (Y j):=ComplexScalar.star_star _
    have h : synth L Y (j::js) f=fun z=>1*synth L Y js f0 z+1*raise (Y j) L (synth L Y js f1) z := by
      funext z; change _+_= _; grind only
    have eq0 : (fun u=> lower y (j::js) f (false,u))=(fun u=> dot L a (Y j)*f1 u+1*lower y js f0 u) := by
      funext u; change ComplexScalar.star (y j)*f1 u+lower y js f0 u=_; rw [d]; grind only
    have eq1 : (fun u=> lower y (j::js) f (true,u))=(fun u=>(-1)*lower y js f1 u+0*f1 u) := by
      funext u; change -lower y js f1 u=_; grind only
    funext z
    change lower a L _ z=synth L Y js (fun u=> lower y (j::js) f (false,u)) z+
      raise (Y j) L (synth L Y js (fun u=> lower y (j::js) f (true,u))) z
    rw [h,linearLower,push,ih f0,ih f1,eq0,eq1,synthLinear,synthLinear,linearRaise]; grind only
theorem synthZero (L : List I) (Y : J→ I→(ComplexScalar R)) (js : List J) : synth L Y js (fun _=>0)=fun _=>0 := by
  induction js with
  | nil => funext z; simp only [synth]; grind only
  | cons j js ih => funext z; simp only [synth,ih,raiseZero]; grind only
theorem lowerOff (L : List I) (a : I→(ComplexScalar R)) (away : ∀i∈L,a i=0) (f : Basis L.length→(ComplexScalar R)) :
    lower a L f=fun _=>0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have p:=away i (by simp)
    have q:=ih (fun j hj=> away j (List.mem_cons_of_mem i hj))
    funext ⟨j,z⟩; cases j <;> simp only [lower,p,q]
    · have zz : ComplexScalar.star (0:(ComplexScalar R))=0:=by apply ComplexScalar.ext <;> simp <;> grind only
      rw [zz]; grind only
    · grind only
private theorem gramAdd {d : Nat} (f g h t : Basis d→(ComplexScalar R)) :
    gram (fun z=> f z+g z) (fun z=> h z+t z)=gram f h+gram f t+gram g h+gram g t := by
  unfold gram; rw [←sumOverAdd,←sumOverAdd,←sumOverAdd]; apply sumOverCongr; intro z; rw [ComplexScalar.star_add]; grind only
theorem synthGram (L : List I) (Y : J→ I→(ComplexScalar R)) (js : List J) (nd : js.Nodup)
    (unit : ∀j∈js, dot L (Y j) (Y j)=1)
    (apart : ∀i∈js,∀j∈js,i≠j → dot L (Y i) (Y j)=0)
    (f g : Basis js.length→(ComplexScalar R)) : gram (synth L Y js f) (synth L Y js g)=gram f g := by
  induction js with
  | nil =>
    change gram (fun z=> f ()*vacuum L.length z) (fun z=> g ()*vacuum L.length z)=ComplexScalar.star (f ())*g ()+0
    rw [scaleGram,vacuumGram]; grind only
  | cons i js ih =>
    obtain ⟨absent,nd'⟩:=List.nodup_cons.mp nd
    have tail:=ih nd' (fun j hj=> unit j (List.mem_cons_of_mem i hj))
        (fun j hj k hk=> apart j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk))
    have unitI:=unit i (by simp)
    have away : ∀j∈js,coordinate L Y (Y i) j=0 := by
      intro j hj; unfold coordinate
      rw [apart i (by simp) j (List.mem_cons_of_mem i hj) (fun eq=> absent (eq ▸ hj))]
      apply ComplexScalar.ext <;> simp <;> grind only
    have vacant (h : Basis js.length→(ComplexScalar R)) : lower (Y i) L (synth L Y js h)=fun _=>0 := by
      rw [lowerSynth,lowerOff _ _ away,synthZero]
    let f0:=synth L Y js (fun w=> f (false,w))
    let f1:=synth L Y js (fun w=> f (true,w))
    let g0:=synth L Y js (fun w=> g (false,w))
    let g1:=synth L Y js (fun w=> g (true,w))
    have e1:gram (raise (Y i) L f1) g0=0:=by rw [(adjoint ..).1,vacant,(zeroGram _).1]
    have e2:gram f0 (raise (Y i) L g1)=0:=by rw [←(adjoint ..).2,vacant,(zeroGram _).2]
    have p:=push (Y i) (Y i) L g1
    rw [vacant,raiseZero,unitI] at p
    have p' : lower (Y i) L (raise (Y i) L g1)=g1 := p.trans (by funext z; grind only)
    have e3 : gram (raise (Y i) L f1) (raise (Y i) L g1)=gram f1 g1:=by rw [(adjoint ..).1,p']
    change gram (fun z=> f0 z+raise (Y i) L f1 z) (fun z=> g0 z+raise (Y i) L g1 z)=_
    rw [gramAdd,e1,e2,e3,gramBits f g]
    change gram (synth L Y js _) (synth L Y js _)+0+0+gram (synth L Y js _) (synth L Y js _)=_
    rw [tail,tail]; grind only
def filled : (d : Nat)→ Basis d→(ComplexScalar R)
  | 0,_ => 1
  | _+1,(false,_) => 0
  | _+1,(true,z) => filled _ z
theorem vacuumCap (L : List I) : cap L 0 (vacuum (R:=R) L.length) := by
  induction L with
  | nil => intro u _; exact Nat.le_refl 0
  | cons i L ih =>
    rintro ⟨b,z⟩ nz; cases b
    · exact ih z nz
    · exact False.elim (nz rfl)
theorem synthCap (L : List I) (Y : J→ I→(ComplexScalar R)) (js : List J) (f : Basis js.length→(ComplexScalar R)) :
    cap L js.length (synth L Y js f) := by
  induction js with
  | nil =>
    intro z nz; apply vacuumCap (R:=R) L z; intro eq; apply nz; change _*vacuum L.length z=0; rw [eq]; grind only
  | cons j js ih =>
    intro z nz
    have cap0:=ih (fun u=> f (false,u))
    have cap1:=capRaise L js.length (Y j) _ (ih (fun u=> f (true,u)))
    by_cases h:synth L Y js (fun u=> f (false,u)) z=0
    · apply cap1 z; intro eq; apply nz; change _+_=0; rw [h,eq]; grind only
    · exact Nat.le_succ_of_le (cap0 z h)
def pullContract (L : List I) (Y : J→ I→(ComplexScalar R)) (js : List J) (y a b c : I→(ComplexScalar R))
    (f : Basis js.length→(ComplexScalar R)) (z : Basis js.length) :=
  let coord:=coordinate L Y
  dot L a y*two js (coord b) (coord c) f z-dot L b y*two js (coord a) (coord c) f z+
    dot L c y*two js (coord a) (coord b) f z
theorem contractedSynth (L : List I) (Y : J→ I→(ComplexScalar R)) (js : List J) (y a b c : I→(ComplexScalar R)) (f : Basis js.length→(ComplexScalar R)) :
    contracted L y a b c (synth L Y js f)=synth L Y js (pullContract L Y js y a b c f) := by
  let co:=coordinate L Y
  have pp (x w:I→(ComplexScalar R)) : two L x w (synth L Y js f)=synth L Y js (two js (co x) (co w) f) := by
    unfold two; rw [lowerSynth,lowerSynth]
  have e : pullContract L Y js y a b c f=fun z=> dot L c y*two js (co a) (co b) f z+
      (-1)*(dot L b y*two js (co a) (co c) f z+(-dot L a y)*two js (co b) (co c) f z) := by
    funext z; unfold pullContract; dsimp only; grind only
  rw [e,synthLinear,synthLinear]; funext z; unfold contracted; rw [pp,pp,pp]; grind only
end RankSeven.HighestSlaterCoordinates
end
section
namespace RankSeven.AnchorOccupation
open Lean.Grind Pauli ComplexScalar AnchorSteinerTest AnchorExteriorCreation AnchorExteriorFive AnchorMixedCAR
variable {R I : Type} [Lean.Grind.CommRing R] [DecidableEq I]
def mode (i j : I) : (ComplexScalar R) := if i=j then 1 else 0
def weighted (L : List I) (Q : List I→ R) (f : Basis L.length→(ComplexScalar R)) :=
    sumOver (qubitIndices L.length) fun z=> Q (occupied L z)*normSq (f z)
def mark (i : I) (Q : List I→ R) (S : List I) : R := if i∈S then Q (S.erase i) else 0
omit [DecidableEq I] in
theorem weightedOne (L : List I) (f : Basis L.length→(ComplexScalar R)) :
    weighted L (fun _=>(1:R)) f=mass (qubitIndices L.length) f := by
  unfold weighted mass; simp only [Lean.Grind.Semiring.one_mul]
private theorem bits {V : Type} [Lean.Grind.CommRing V] {d : Nat} (f : Basis (d+1)→ V) :
    sumOver (qubitIndices (d+1)) f = sumOver (qubitIndices d) (fun z=> f (false,z))+
      sumOver (qubitIndices d) (fun z=> f (true,z)) := by
  change Bool × Basis d → V at f
  change sumOver (productIndices [false,true] (qubitIndices d)) f=_
  have app (xs ys : List V) : (xs++ys).sum=xs.sum+ys.sum := by
    induction xs with
    | nil => change ys.sum=0+ys.sum; grind only
    | cons v xs ih => change v+(xs++ys).sum=v+xs.sum+ys.sum; rw [ih]; grind only
  simp [sumOver,productIndices,List.map_append,app,List.map_map,Function.comp_def]
omit [DecidableEq I] in
theorem weightedSplit (h : I) (L : List I) (Q : List I→ R) (f : Basis (h::L).length→(ComplexScalar R)) :
    weighted (h::L) Q f = weighted L Q (fun z=> f (false,z)) +
      weighted L (fun S=> Q (h::S)) (fun z=> f (true,z)) := bits _
omit [DecidableEq I] in
private theorem subOcc (L : List I) (z : Basis L.length) : occupied L z ⊆ L := by
  induction L with
  | nil => exact List.Subset.refl _
  | cons h L ih =>
    rcases z with ⟨b,z⟩; cases b
    · exact fun _ hz=> List.mem_cons_of_mem h (ih z hz)
    · intro x hx; rcases List.mem_cons.mp hx with h|h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (ih z h)
private theorem zeroStar : ComplexScalar.star (0:(ComplexScalar R))=0 := by apply ComplexScalar.ext <;> simp <;> grind only
private theorem oneStar : ComplexScalar.star (1:(ComplexScalar R))=1 := by apply ComplexScalar.ext <;> simp <;> grind only
theorem absent (L : List I) (i : I) (off : i∉L) (f : Basis L.length→(ComplexScalar R)) (z : Basis L.length) :
    lower (mode i) L f z=0 := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    have ne : i≠h := fun eq=> off (List.mem_cons.mpr (Or.inl eq))
    have absent : i∉L := fun hi=> off (List.mem_cons_of_mem _ hi)
    rcases z with ⟨b,z⟩; cases b <;> simp only [lower,mode,ne,ite_false,zeroStar,ih absent] <;> grind only
omit [DecidableEq I] in
private theorem qCongr (L : List I) {Q Z : List I→ R} (f : Basis L.length→(ComplexScalar R)) (e : ∀S,S⊆L→ Q S=Z S) :
    weighted L Q f=weighted L Z f := by
  apply sumOverCongr; intro z; rw [e _ (subOcc L z)]
omit [DecidableEq I] in
private theorem wNeg (L : List I) (Q : List I→ R) (f : Basis L.length→(ComplexScalar R)) :
    weighted L Q (fun z=> -f z)=weighted L Q f := by
  apply sumOverCongr; intro z
  have n : normSq (-f z)=normSq (f z) := by unfold normSq; simp; grind only
  rw [n]
private theorem zeros {A : Type} (xs : List A) : sumOver xs (fun _=>(0:R))=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change 0+sumOver xs _=0; rw [ih]; grind only
theorem single (L : List I) (nd : L.Nodup) (i : I) (Q : List I→ R) (f : Basis L.length→(ComplexScalar R)) :
    weighted L Q (lower (mode i) L f)=weighted L (mark i Q) f := by
  induction L generalizing Q with
  | nil => change Q []*normSq 0+0=0*normSq (f ())+0; rw [normSq_zero]; grind only
  | cons h L ih =>
    obtain ⟨off,tail⟩:=List.nodup_cons.mp nd
    rw [weightedSplit,weightedSplit]
    by_cases same : i=h
    · subst i
      have lo : (fun z=> lower (mode h) (h::L) f (false,z))=fun z=> f (true,z) := by
        funext z; simp only [lower,mode,ite_true,oneStar,absent L h off]; grind only
      have hi : (fun z=> lower (mode h) (h::L) f (true,z))=fun _=>0 := by
        funext z; simp only [lower,absent L h off]; grind only
      have orig : weighted L (mark h Q) (fun z=> f (false,z))=0 := by
        unfold weighted; rw [←zeros (qubitIndices L.length)]; apply sumOverCongr; intro z
        have no : h∉occupied L z := fun hx=> off ((subOcc L z) hx)
        simp only [mark,no,ite_false,Lean.Grind.Semiring.zero_mul]
      have wk : weighted L (fun S=> mark h Q (h::S)) (fun z=> f (true,z))=weighted L Q (fun z=> f (true,z)) := by
        apply qCongr; intro S _; simp [mark]
      have vzero : weighted L (fun S=> Q (h::S)) (fun _=>0)=0 := by
        unfold weighted; simp only [normSq_zero,Lean.Grind.Semiring.mul_zero,zeros]
      rw [lo,hi,orig,wk,vzero]; grind only
    · have lo : (fun z=> lower (mode i) (h::L) f (false,z))=lower (mode i) L (fun z=> f (false,z)) := by
        funext z; simp only [lower,mode,same,ite_false,zeroStar]; grind only
      have hi : (fun z=> lower (mode i) (h::L) f (true,z))=fun z=> -lower (mode i) L (fun z=> f (true,z)) z := rfl
      rw [lo,hi,wNeg,ih tail,ih tail]
      congr 1; apply qCongr; intro S _
      by_cases hs : i∈S <;> simp [mark,same,Ne.symm same,hs]
end RankSeven.AnchorOccupation
end

section
namespace RankSeven.AnchorScoreEnumeration
open Lean.Grind Pauli AnchorSteiner AnchorExteriorFive
variable {I R : Type} [Lean.Grind.CommRing R]
local instance : NatCast R := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
def pairList : List I → List (I×I)
  | [] => []
  | x::xs => xs.map (fun y=>(x,y)) ++ pairList xs
def tripleList : List I → List (I×I×I)
  | [] => []
  | x::xs => (pairList xs).map (fun t=>(x,t)) ++ tripleList xs
private theorem pairMembers (L : List I) (nd : L.Nodup) {a b : I} (h : (a,b)∈pairList L) :
    a∈L ∧ b∈L ∧ a≠b := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    obtain ⟨off,tail⟩:=List.nodup_cons.mp nd
    rcases List.mem_append.mp h with k|k
    · obtain ⟨i,hi,e⟩:=List.mem_map.mp k; cases e; exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hi,fun eq=> off (eq ▸ hi)⟩
    · obtain ⟨ha,hb,ne⟩:=ih tail k; exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,ne⟩
theorem tripleDistinct (L : List I) (nd : L.Nodup) {a b c : I} (h : (a,b,c)∈tripleList L) :
    a≠b ∧ a≠c ∧ b≠c := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    obtain ⟨off,tail⟩:=List.nodup_cons.mp nd
    rcases List.mem_append.mp h with k|k
    · obtain ⟨i,hi,e⟩:=List.mem_map.mp k; cases e
      obtain ⟨hb,hc,bc⟩:=pairMembers L tail hi
      exact ⟨fun eq=> off (eq ▸ hb),fun eq=> off (eq ▸ hc),bc⟩
    · exact ih tail k
private theorem sumAppend {A : Type} (L M : List A) (f : A→ R) :
    sumOver (L++M) f=sumOver L f+sumOver M f := by
  induction L with
  | nil => change sumOver M f=0+sumOver M f; grind only
  | cons i L ih => change f i+sumOver (L++M) f=f i+sumOver L f+sumOver M f; rw [ih]; grind only
private theorem sumMap {A B : Type} (L : List A) (p : A→ B) (f : B→ R) :
    sumOver (L.map p) f=sumOver L (fun a=> f (p a)) := by simp only [sumOver,List.map_map,Function.comp_def]
private theorem rowPrice (L : List I) (p : I→ Bool) (w : R) :
    sumOver L (fun i=> if p i then w else 0)=(row p L:R)*w := by
  induction L with
  | nil => change 0=(Nat.cast 0:R)*w; grind
  | cons i L ih =>
    change (if p i then w else 0)+sumOver L _ = (Nat.cast ((if p i then 1 else 0)+row p L):R)*w
    rw [ih]; cases p i <;> simp <;> grind
private theorem pairPrice (L : List I) (p : I→ I→ Bool) (w : R) :
    sumOver (pairList L) (fun t=> if p t.1 t.2 then w else 0)=(pairs p L:R)*w := by
  induction L with
  | nil => change 0=(Nat.cast 0:R)*w; grind
  | cons i L ih => rw [pairList,sumAppend,sumMap,ih,rowPrice]; change _=(Nat.cast (row (p i) L + pairs p L):R)*w; grind
theorem triplePrice (L : List I) (p : I→ I→ I→ Bool) (w : R) :
    sumOver (tripleList L) (fun t=> if p t.1 t.2.1 t.2.2 then w else 0)=(triples p L:R)*w := by
  induction L with
  | nil => change 0=(Nat.cast 0:R)*w; grind
  | cons i L ih => rw [tripleList,sumAppend,sumMap,ih,pairPrice L (p i) w]; change _=(Nat.cast (pairs (p i) L + triples p L):R)*w; grind
private theorem emptyRow (L : List I) : row (fun _=> false) L=0 := by
  induction L with
  | nil => rfl
  | cons i L ih => change 0+row _ L=0; omega
private theorem emptyPairs (L : List I) : pairs (fun _ _=> false) L=0 := by
  induction L with
  | nil => rfl
  | cons i L ih => change row _ L+pairs _ L=0; rw [emptyRow,ih]
private theorem filterRow (L : List I) (keep p : I→ Bool) :
    row p (L.filter keep)=row (fun i=> keep i && p i) L := by
  induction L with
  | nil => rfl
  | cons i L ih => cases h:keep i <;> simp [h,row,ih]
private theorem filterPairs (L : List I) (keep : I→ Bool) (p:I→ I→ Bool) :
    pairs p (L.filter keep)=pairs (fun a b=> keep a && (keep b && p a b)) L := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h:keep a <;> simp [h,pairs,ih,filterRow,emptyRow]
theorem filterTriples (L : List I) (keep : I→ Bool) (p:I→ I→ I→ Bool) :
    triples p (L.filter keep)=triples (fun a b c=> keep a && (keep b && (keep c && p a b c))) L := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h:keep a <;> simp [h,triples,ih,filterPairs,emptyPairs]
theorem orderedFilter [DecidableEq I] (L : List I) (nd : L.Nodup) (z : Basis L.length) :
    L.filter (fun i=> decide (i∈occupied L z))=occupied L z := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨off,tail⟩:=List.nodup_cons.mp nd
    rcases z with ⟨b,z⟩
    have sub (ys : List I) (u : Basis ys.length) : occupied ys u⊆ys := by
      induction ys with
      | nil => exact List.Subset.refl _
      | cons a ys hy => rcases u with ⟨bit,u⟩; cases bit
                        · exact fun _ h=> List.mem_cons_of_mem _ (hy u h)
                        · intro j h; rcases List.mem_cons.mp h with e|e
                          · exact List.mem_cons.mpr (Or.inl e)
                          · exact List.mem_cons_of_mem _ (hy u e)
    have no : i∉occupied L z := fun hi=> off (sub L z hi)
    cases b
    · simp [occupied,no]; exact ih tail z
    · change (i::L).filter (fun j=> decide (j∈i::occupied L z))=i::occupied L z
      simp only [List.filter_cons,List.mem_cons_self,decide_true,ite_true]
      congr 1
      calc
        _ = L.filter (fun j=> decide (j∈occupied L z)) := by
          apply List.filter_congr
          intro j hj; have ne : j≠i := fun e=> off (e ▸ hj)
          simp [ne]
        _ = _ := ih tail z
end RankSeven.AnchorScoreEnumeration
end
section
namespace RankSeven.AnchorVacantScore
open Lean.Grind Pauli ComplexScalar HeavyPauliGroup StabilizerCosetTransform CharacterFourOrbits
open AnchorSteiner AnchorSteinerTest AnchorExteriorCreation AnchorExteriorFive AnchorExteriorHomogeneous
open AnchorMixedCAR AnchorTripleEnergy AnchorOccupation AnchorScoreEnumeration
variable {R I : Type} [Lean.Grind.CommRing R]
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
abbrev energy {d : Nat} (v : Basis d→(ComplexScalar R)) := mass (qubitIndices d) v
noncomputable def sites {n} {G : MaximalFamily n} {T : Transversal G} (a : Line T) (L : List (Line T)) :=
    (tripleList L).filter (fun t=> hit a t.1 t.2.1 t.2.2)
private theorem distinctPrice [DecidableEq I] (i j k : I) (ij : i≠j) (ik : i≠k) (jk : j≠k) (S : List I) :
    mark i (mark j (mark k (fun _=>(1:R)))) S =
      if i∈S ∧ j∈S ∧ k∈S then 1 else 0 := by
  simp only [mark,List.mem_erase_of_ne (Ne.symm ij),List.mem_erase_of_ne (Ne.symm jk),List.mem_erase_of_ne (Ne.symm ik)]
  by_cases x : i∈S <;> by_cases y : j∈S <;> by_cases z : k∈S <;> simp [x,y,z]
private theorem component [DecidableEq I] (L : List I) (nd : L.Nodup) (t : I×I×I) (mem : t∈tripleList L)
    (v : Basis L.length→(ComplexScalar R)) :
    energy (three L (mode t.1) (mode t.2.1) (mode t.2.2) v)=
      sumOver (qubitIndices L.length) (fun z=> if t.1∈occupied L z ∧ t.2.1∈occupied L z ∧ t.2.2∈occupied L z then normSq (v z) else 0) := by
  obtain ⟨i,j,k⟩:=t
  obtain ⟨ij,ik,jk⟩:=tripleDistinct L nd mem
  unfold energy; rw [←weightedOne L _]; unfold three
  rw [single L nd,single L nd,single L nd]; apply sumOverCongr; intro z
  rw [distinctPrice i j k ij ik jk]; split <;> grind only
private theorem sumFilter {A : Type} (L : List A) (p : A→ Bool) (f : A→ R) :
    sumOver (L.filter p) f=sumOver L (fun i=> if p i then f i else 0) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change sumOver ((i::L).filter p) f=(if p i then f i else 0)+sumOver L (fun i=> if p i then f i else 0)
    cases e:p i
    · simp only [List.filter_cons,e,Bool.false_eq_true,ite_false,ih]; grind only
    · simp only [List.filter_cons,e,ite_true]; exact congrArg (fun a=> f i+a) ih
private theorem sumCongrAt {A : Type} (L : List A) {f g:A→ R} (h : ∀i∈L,f i=g i) : sumOver L f=sumOver L g := by
  unfold sumOver; rw [List.map_congr_left (fun i hi=> h i hi)]
theorem tripleScore {n} {G : MaximalFamily n} {T : Transversal G} [DecidableEq (Line T)]
    (a : Line T) (L : List (Line T)) (nd : L.Nodup) (v : Basis L.length→(ComplexScalar R)) :
    sumOver (sites a L) (fun t=> energy (three L (mode t.1) (mode t.2.1) (mode t.2.2) v))=
    total (qubitIndices L.length) (fun z=> score a (occupied L z)) v := by
  let B:=qubitIndices L.length
  let contains (t : Line T×Line T×Line T) (z : Basis L.length):=
    t.1∈occupied L z ∧ t.2.1∈occupied L z ∧ t.2.2∈occupied L z
  let get (t : Line T×Line T×Line T) (z : Basis L.length):=if contains t z then normSq (v z) else 0
  have hd : sumOver (sites a L) (fun t=> energy (three L (mode t.1) (mode t.2.1) (mode t.2.2) v))=
      sumOver (sites a L) (fun t=> sumOver B (get t)) := by
    apply sumCongrAt; intro t ht; exact component L nd t (List.mem_filter.mp ht).1 v
  rw [hd,sumOverSwap]; unfold total; apply sumOverCongr; intro z
  unfold sites; rw [sumFilter]
  let k := fun (i:Line T)=> decide (i∈occupied L z)
  let p := fun i j l=> k i && (k j && (k l && hit a i j l))
  have same (t : Line T×Line T×Line T) :
      (if hit a t.1 t.2.1 t.2.2 then get t z else 0)=(if p t.1 t.2.1 t.2.2 then normSq (v z) else 0) := by
    by_cases b : t.1∈occupied L z <;> by_cases c : t.2.1∈occupied L z <;> by_cases d : t.2.2∈occupied L z <;>
      cases h : hit a t.1 t.2.1 t.2.2 <;> simp [p,k,get,contains,b,c,d,h]
  rw [sumOverCongr _ same,triplePrice]
  have cnt : triples p L=score a (occupied L z) := by
    change triples (fun i j l=> k i && (k j && (k l && hit a i j l))) L=_
    rw [←filterTriples]
    have ef : L.filter k=occupied L z := orderedFilter L nd z
    rw [ef]; rfl
  rw [cnt]
theorem vacantAnchored {n} {G : MaximalFamily n} {T : Transversal G} [DecidableEq (Line T)]
    [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (a : Line T) (L : List (Line T)) (nd : L.Nodup) (y : Line T→(ComplexScalar R)) (v : Basis L.length→(ComplexScalar R))
    (cap : ∀S,v S≠0→(occupied L S).length≤5) (vac : lower y L v=fun _=>0) :
    sumOver (sites a L) (fun t=> energy (contracted L y (mode t.1) (mode t.2.1) (mode t.2.2) v))≤
      2*sumOver L (fun i=> normSq (y i))*energy v := by
  have each (t : Line T×Line T×Line T) := tripleEnergy L y (mode t.1) (mode t.2.1) (mode t.2.2) v vac
  have eq := sumOverCongr (sites a L) each
  rw [Compression.sumOverSub,←sumOverMulLeft] at eq
  rw [eq]
  change sumOver (sites a L) (fun t=> energy (three L (mode t.1) (mode t.2.1) (mode t.2.2) (raise y L v)))-
    sumOver L _*sumOver (sites a L) (fun t=> energy (three L (mode t.1) (mode t.2.1) (mode t.2.2) v))≤_
  rw [tripleScore a L nd,tripleScore a L nd]
  have h:=homogeneousCharacterFive a L nd y v cap
  dsimp only at h; unfold energy; grind only
end RankSeven.AnchorVacantScore
end
section
namespace RankSeven.AnchorAllFock
open Lean.Grind Pauli ComplexScalar HeavyPauliGroup StabilizerCosetTransform CharacterFourOrbits
open AnchorExteriorCreation AnchorExteriorFive AnchorMixedCAR AnchorOccupation AnchorVacantScore
variable {R I : Type} [Lean.Grind.CommRing R]
private theorem zeroOnLower (L : List I) (y : I→(ComplexScalar R)) (hy : ∀i∈L,y i=0) (v : Basis L.length→(ComplexScalar R)) :
    lower y L v=fun _=>0 := by
  funext z; induction L with
  | nil => rfl
  | cons i L ih =>
    have hd:=hy i List.mem_cons_self
    have tail (j : I) (hj:j∈L):y j=0 := hy j (List.mem_cons_of_mem _ hj)
    have st : ComplexScalar.star (0:(ComplexScalar R))=0 := by apply ComplexScalar.ext <;> simp <;> grind only
    rcases z with ⟨b,z⟩; cases b <;> simp only [lower,hd,st,ih tail] <;> grind only
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem individual (L : List I) (y : I→(ComplexScalar R)) (i : I) (hi : i∈L) :
    normSq (y i) ≤ sumOver L (fun j=> normSq (y j)) := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    have rest:=Compression.sumOverNonnegative L (fun j=> normSq (y j)) (fun j _=> normSq_nonnegative _)
    have hd:=normSq_nonnegative (y j)
    change _≤ normSq (y j)+sumOver L _
    rcases List.mem_cons.mp hi with h|h
    · subst j; grind only
    · have h:=ih h; grind only
theorem anchoredPairContractions {n} {G : MaximalFamily n} {T : Transversal G} [DecidableEq (Line T)]
    (a : Line T) (L : List (Line T)) (nd : L.Nodup) (y : Line T→(ComplexScalar R)) (v : Basis L.length→(ComplexScalar R))
    (cap : HighestTailReplacement.cap L 5 v) :
    sumOver (sites a L) (fun t=> energy (contracted L y (mode t.1) (mode t.2.1) (mode t.2.2) v)) ≤
      2*sumOver L (fun i=> normSq (y i))*energy v := by
  by_cases hp : 0< HighestTailReplacement.modeMass L y
  · exact HighestTailReplacement.vacantSuffices L y (sites a L) (fun t=> mode t.1) (fun t=> mode t.2.1)
      (fun t=> mode t.2.2) v cap hp (fun f hf hv=> vacantAnchored a L nd y f hf hv)
  · have hy (i : Line T) (hi : i∈L) : y i=0 := by
      have h:=individual L y i hi; have pos:=normSq_nonnegative (y i)
      apply (normSq_eq_zero_iff _).mp
      change ¬0< sumOver L (fun j=> normSq (y j)) at hp
      grind only
    exact vacantAnchored a L nd y v cap (zeroOnLower L y hy v)
end RankSeven.AnchorAllFock
end
section
namespace RankSeven.HighestFivePairMinors
open Lean.Grind Pauli ComplexScalar AnchorSteinerTest AnchorExteriorCreation AnchorExteriorFive
open AnchorMixedCAR AnchorTripleEnergy HighestTailReplacement HighestSlaterCoordinates
variable {R I : Type} [Lean.Grind.CommRing R]
def five : List (Fin 5) := [0,1,2,3,4]
def pairs : List (Fin 5×Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def minor (L : List I) (y a b c : I→(ComplexScalar R)) (Y : Fin 5→ I→(ComplexScalar R)) (p : Fin 5×Fin 5) :=
  let m (x w : I→(ComplexScalar R)):=dot L x (Y p.1)*dot L w (Y p.2)-dot L x (Y p.2)*dot L w (Y p.1)
  dot L a y*m b c-dot L b y*m a c+dot L c y*m a b
def holeTable (m : Fin 5×Fin 5→(ComplexScalar R)) : Basis 5→(ComplexScalar R)
  | (false,false,true,true,true,()) => m (0,1)
  | (false,true,false,true,true,()) => -m (0,2)
  | (false,true,true,false,true,()) => m (0,3)
  | (false,true,true,true,false,()) => -m (0,4)
  | (true,false,false,true,true,()) => m (1,2)
  | (true,false,true,false,true,()) => -m (1,3)
  | (true,false,true,true,false,()) => m (1,4)
  | (true,true,false,false,true,()) => m (2,3)
  | (true,true,false,true,false,()) => -m (2,4)
  | (true,true,true,false,false,()) => m (3,4)
  | _ => 0
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem pullCoordinates (L : List I) (y a b c : I→(ComplexScalar R)) (Y : Fin 5→ I→(ComplexScalar R)) :
    pullContract L Y five y a b c (filled five.length)=holeTable (minor L y a b c Y) := by
  funext ⟨i,j,k,l,m,()⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;>
    simp only [pullContract,five,two,lower,filled,List.length_cons,List.length_nil,coordinate,ComplexScalar.star_star,holeTable,minor] <;> grind only
open HeavyPauliGroup StabilizerCosetTransform CharacterFourOrbits AnchorOccupation
open AnchorVacantScore (sites)
def coefficient {A : Type} (y : A→(ComplexScalar R)) (Y : Fin 5→ A→(ComplexScalar R)) (t : A×A×A) (p : Fin 5×Fin 5) :=
  let m (x w : A):=Y p.1 x*Y p.2 w-Y p.2 x*Y p.1 w
  y t.1*m t.2.1 t.2.2-y t.2.1*m t.1 t.2.2+y t.2.2*m t.1 t.2.1
theorem dotMode [DecidableEq I] (L : List I) (nd : L.Nodup) (i : I) (mem : i∈L) (h : I→(ComplexScalar R)) :
    dot L (mode i) h=h i := by
  have e (j : I) : ComplexScalar.star (mode (R:=R) i j)*h j=(if i=j then h i else 0) := by
    by_cases eq:i=j
    · subst j; simp only [mode,ite_true]; have one : ComplexScalar.star (1:(ComplexScalar R))=1 := by apply ComplexScalar.ext <;> simp <;> grind only
      rw [one]; grind only
    · simp only [mode,eq,ite_false]; have zero : ComplexScalar.star (0:(ComplexScalar R))=0:=by apply ComplexScalar.ext <;> simp <;> grind only
      rw [zero]; grind only
  unfold dot; rw [sumOverCongr L e]
  have select (xs : List I) (nn : xs.Nodup) : sumOver xs (fun j=> if i=j then h i else 0)=if i∈xs then h i else 0 := by
    induction xs with
    | nil => simp [sumOver]
    | cons j xs ih =>
      obtain ⟨off,nt⟩:=List.nodup_cons.mp nn
      change (if i=j then h i else 0)+sumOver xs _=_
      rw [ih nt]; by_cases eq:i=j
      · subst j; simp [off]; grind only
      · by_cases m:i∈xs <;> simp [eq,m] <;> grind only
  simp only [select L nd,mem,ite_true]
theorem tripleMembers {A : Type} (L : List A) (t : A×A×A) (ht : t∈AnchorScoreEnumeration.tripleList L) :
    t.1∈L ∧ t.2.1∈L ∧ t.2.2∈L := by
  have pair {B : Type} (xs : List B) (p : B×B) (hm : p∈AnchorScoreEnumeration.pairList xs) : p.1∈xs ∧ p.2∈xs := by
    induction xs with
    | nil => contradiction
    | cons i xs ih =>
      rcases List.mem_append.mp hm with h|h
      · obtain ⟨j,hj,e⟩:=List.mem_map.mp h; cases e; exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hj⟩
      · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩
  induction L with
  | nil => contradiction
  | cons i L ih =>
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨p,hp,e⟩:=List.mem_map.mp h; cases e
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ (pair L p hp).1,List.mem_cons_of_mem _ (pair L p hp).2⟩
    · obtain ⟨a,b,c⟩:=ih h; exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,List.mem_cons_of_mem _ c⟩
end RankSeven.HighestFivePairMinors
end
section
namespace RankSeven.HighestScaledSlater
open Lean.Grind Pauli ComplexScalar AnchorExteriorCreation AnchorMixedCAR AnchorTripleEnergy
open HighestTailReplacement HighestSlaterCoordinates HighestFivePairMinors
variable {R I J : Type} [Lean.Grind.CommRing R]
def weighted (h : R) : (d : Nat)→(Basis d→(ComplexScalar R))→ R
  | 0,f => normSq (f ())
  | d+1,f => weighted h d (fun z=> f (false,z))+h*weighted h d (fun z=> f (true,z))
private theorem gramAdd {d : Nat} (f g h t : Basis d→(ComplexScalar R)) :
    gram (fun z=> f z+g z) (fun z=> h z+t z)=gram f h+gram f t+gram g h+gram g t := by
  unfold gram; rw [←sumOverAdd,←sumOverAdd,←sumOverAdd]; apply sumOverCongr; intro z; rw [ComplexScalar.star_add]; grind only
private theorem gramZero {d : Nat} (f : Basis d→(ComplexScalar R)) : gram f (fun _=>0)=0 ∧ gram (fun _=>0) f=0 := by
  have h : ComplexScalar.star (0:(ComplexScalar R))=0 := by apply ComplexScalar.ext <;> simp <;> grind only
  unfold gram; simp only [h,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,and_self]
  generalize qubitIndices d=B
  induction B with
  | nil => rfl
  | cons i B ih => change 0+sumOver B _=0; rw [ih]; grind only
private theorem gramScale {d : Nat} (h : (ComplexScalar R)) (f g : Basis d→(ComplexScalar R)) :
    gram f (fun z=> h*g z)=h*gram f g := by
  unfold gram; rw [sumOverMulLeft]; apply sumOverCongr; intro z; grind only
theorem commonNormEnergy (L : List I) (Y : J→ I→(ComplexScalar R)) (js : List J) (nd : js.Nodup) (h : R)
    (norm : ∀j∈js, dot L (Y j) (Y j)=ofReal h)
    (apart : ∀i∈js,∀j∈js,i≠j → dot L (Y i) (Y j)=0)
    (f : Basis js.length→(ComplexScalar R)) : energy (synth L Y js f)=weighted h js.length f := by
  induction js with
  | nil =>
    have g:=synthGram L Y [] List.nodup_nil (by simp) (by simp) f f
    have gg : gram f f=ComplexScalar.star (f ())*f () := by change _+0=_; grind only
    rw [gg] at g
    have e:=congrArg ComplexScalar.re g
    rw [reGram,re_star_mul_self] at e; exact e
  | cons i js ih =>
    obtain ⟨absent,nd'⟩:=List.nodup_cons.mp nd
    have tail:=ih nd' (fun j hj=> norm j (List.mem_cons_of_mem i hj))
        (fun j hj k hk=> apart j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk))
    have away : ∀j∈js,coordinate L Y (Y i) j=0 := by
      intro j hj; unfold coordinate
      rw [apart i (by simp) j (List.mem_cons_of_mem i hj) (fun eq=> absent (eq ▸ hj))]
      apply ComplexScalar.ext <;> simp <;> grind only
    have vacant (g : Basis js.length→(ComplexScalar R)) : lower (Y i) L (synth L Y js g)=fun _=>0 := by
      rw [lowerSynth,lowerOff _ _ away,synthZero]
    let f0:=synth L Y js (fun w=> f (false,w))
    let f1:=synth L Y js (fun w=> f (true,w))
    have e1:gram (raise (Y i) L f1) f0=0:=by rw [(adjoint ..).1,vacant,(gramZero _).1]
    have e2:gram f0 (raise (Y i) L f1)=0:=by rw [←(adjoint ..).2,vacant,(gramZero _).2]
    have p:=push (Y i) (Y i) L f1; rw [vacant,raiseZero,norm i (by simp)] at p
    have p' : lower (Y i) L (raise (Y i) L f1)=fun z=> ofReal h*f1 z := p.trans (by funext z; grind only)
    have e3 : gram (raise (Y i) L f1) (raise (Y i) L f1)=ofReal h*gram f1 f1:=by rw [(adjoint ..).1,p',gramScale]
    have g := gramAdd f0 (raise (Y i) L f1) f0 (raise (Y i) L f1)
    rw [e1,e2,e3] at g
    have eq:=congrArg ComplexScalar.re g
    simp only [reGram,re_add,re_zero,re_mul,re_ofReal,im_ofReal] at eq
    have x:=tail (fun w=> f (false,w)); have z:=tail (fun w=> f (true,w))
    change energy f0=_ at x; change energy f1=_ at z
    change energy (fun z=> f0 z+raise (Y i) L f1 z)=_
    change energy (fun z=> f0 z+raise (Y i) L f1 z)=energy f0+0+0+(h*energy f1-0*_) at eq
    rw [eq,x,z]; change _= _+h*_; grind only
private theorem zeroNorm : normSq (0:(ComplexScalar R))=0:=by simp only [normSq,re_zero,im_zero]; grind only
private theorem negNorm (z : (ComplexScalar R)) : normSq (-z)=normSq z:=by simp only [normSq,re_neg,im_neg]; grind only
private theorem weightedZero (h : R) (d : Nat) : weighted h d (fun _=>0)=0 := by
  induction d with
  | zero => exact zeroNorm
  | succ d ih => change weighted h d (fun _=>0)+h*weighted h d (fun _=>0)=0; rw [ih]; grind only
theorem weightedFilled (h : R) (d : Nat) : weighted h d (filled d)=h^d := by
  induction d with
  | zero =>
    change normSq (1:(ComplexScalar R))=h^0; simp only [normSq,re_one,im_one,Lean.Grind.Semiring.pow_zero]; grind only
  | succ d ih => change weighted h d (fun _=>0)+h*weighted h d (filled d)=h^(d+1); rw [weightedZero,ih,Lean.Grind.Semiring.pow_succ]; grind only
theorem weightedHoles (h : R) (m : Fin 5×Fin 5→(ComplexScalar R)) :
    weighted h 5 (holeTable m)=h^3*sumOver pairs (fun p=> normSq (m p)) := by
  simp only [weighted,holeTable,zeroNorm,negNorm,pairs,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  grind only
theorem scaledSlater (L : List I) (Y : Fin 5→ I→(ComplexScalar R)) (h : R)
    (norm : ∀j, dot L (Y j) (Y j)=ofReal h)
    (apart : ∀i j,i≠j → dot L (Y i) (Y j)=0) :
    energy (synth L Y five (filled five.length))=h^5 :=
  (commonNormEnergy L Y five (by decide) h (fun j _=> norm j) (fun i _ j _=> apart i j) _).trans (weightedFilled h 5)
theorem scaledPairMinors (L : List I) (y a b c : I→(ComplexScalar R)) (Y : Fin 5→ I→(ComplexScalar R)) (h : R)
    (norm : ∀j, dot L (Y j) (Y j)=ofReal h)
    (apart : ∀i j,i≠j → dot L (Y i) (Y j)=0) :
    energy (contracted L y a b c (synth L Y five (filled five.length)))=
      h^3*sumOver pairs (fun p=> normSq (minor L y a b c Y p)) := by
  rw [contractedSynth]
  exact (commonNormEnergy L Y five (by decide) h (fun j _=> norm j) (fun i _ j _=> apart i j) _).trans
    ((congrArg (weighted h 5) (pullCoordinates L y a b c Y)).trans (weightedHoles h _))
open HeavyPauliGroup StabilizerCosetTransform CharacterFourOrbits AnchorOccupation
open AnchorVacantScore (sites)
theorem siteMinor [DecidableEq I] (L : List I) (nd : L.Nodup) (y : I→(ComplexScalar R)) (Y : Fin 5→ I→(ComplexScalar R))
    (t : I×I×I) (ht : t∈AnchorScoreEnumeration.tripleList L) (p : Fin 5×Fin 5) :
    minor L y (mode t.1) (mode t.2.1) (mode t.2.2) Y p=coefficient y Y t p := by
  obtain ⟨hi,hj,hk⟩:=tripleMembers L t ht
  unfold minor coefficient
  simp only [dotMode L nd _ hi,dotMode L nd _ hj,dotMode L nd _ hk]
private theorem sumAt {K : Type} (xs : List K) {f g : K→ R} (eq : ∀j∈xs,f j=g j) :
    sumOver xs f=sumOver xs g:=congrArg List.sum (List.map_congr_left eq)
theorem siteEnergy [DecidableEq I] (L : List I) (nd : L.Nodup) (y : I→(ComplexScalar R)) (Y : Fin 5→ I→(ComplexScalar R)) (h : R)
    (norm : ∀j,dot L (Y j) (Y j)=ofReal h) (apart : ∀i j,i≠j → dot L (Y i) (Y j)=0)
    (t : I×I×I) (ht : t∈AnchorScoreEnumeration.tripleList L) :
    energy (contracted L y (mode t.1) (mode t.2.1) (mode t.2.2) (synth L Y five (filled five.length)))=
      h^3*sumOver pairs (fun p=> normSq (coefficient y Y t p)) :=
  (scaledPairMinors L y _ _ _ Y h norm apart).trans (congrArg (fun x=> h^3*x)
    (sumOverCongr pairs (fun p=> congrArg normSq (siteMinor L nd y Y t ht p))))
theorem anchoredTrace {n} {G : MaximalFamily n} {T : Transversal G} [DecidableEq (Line T)]
    (a : Line T) (L : List (Line T)) (nd : L.Nodup) (y : Line T→(ComplexScalar R)) (Y : Fin 5→ Line T→(ComplexScalar R)) (h : R)
    (norm : ∀j,dot L (Y j) (Y j)=ofReal h) (apart : ∀i j,i≠j → dot L (Y i) (Y j)=0) :
    sumOver (sites a L) (fun t=> energy (contracted L y (mode t.1) (mode t.2.1) (mode t.2.2) (synth L Y five (filled five.length))))=
    h^3*sumOver (sites a L) (fun t=> sumOver pairs (fun p=> normSq (coefficient y Y t p))) := by
  rw [sumOverMulLeft (sites a L) _ (h^3)]
  exact sumAt _ (fun t ht=> siteEnergy L nd y Y h norm apart t (List.mem_filter.mp ht).1)
theorem anchoredScaledFive {n} {G : MaximalFamily n} {T : Transversal G} [DecidableEq (Line T)]
    [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (a : Line T) (L : List (Line T)) (nd : L.Nodup) (y : Line T→(ComplexScalar R)) (Y : Fin 5→ Line T→(ComplexScalar R)) (h : R)
    (pos : 0< h) (norm : ∀j,dot L (Y j) (Y j)=ofReal h) (apart : ∀i j,i≠j → dot L (Y i) (Y j)=0) :
    sumOver (sites a L) (fun t=> sumOver pairs (fun p=> normSq (coefficient y Y t p))) ≤ 2*h^2*modeMass L y := by
  let f:=synth L Y five (filled five.length)
  have cp : cap L 5 f := synthCap L Y five _
  have score:=AnchorAllFock.anchoredPairContractions a L nd y f cp
  let val:=sumOver (sites a L) (fun t=> sumOver pairs (fun p=> normSq (coefficient y Y t p)))
  let cost:=sumOver (sites a L) (fun t=> energy (contracted L y (mode t.1) (mode t.2.1) (mode t.2.2) f))
  change cost≤2*modeMass L y*energy f at score
  have ee : energy f=h^5:=scaledSlater L Y h norm apart
  have tr : cost=h^3*val:=anchoredTrace a L nd y Y h norm apart
  have bound : h^3*val ≤ 2*modeMass L y*h^5:=tr ▸ (ee ▸ score)
  have p2:=Lean.Grind.OrderedRing.mul_pos pos pos; have p3:=Lean.Grind.OrderedRing.mul_pos p2 pos
  have p : 0< h^3:=by grind only
  change val≤2*h^2*modeMass L y
  apply Classical.byContradiction; intro neg
  have bad : 2*h^2*modeMass L y< val:=by grind only
  have falseIneq:=Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left bad p
  grind only
end RankSeven.HighestScaledSlater
end

section
namespace RankSeven.UpperFrameTrace
open Lean.Grind Pauli ExteriorCuts PackingDual PackingPolynomial
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
variable {R : Type} [Lean.Grind.CommRing R]
def highExcess (x : Wedge7→ R) := link x 0 1-2
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end RankSeven.UpperFrameTrace
end
section
namespace RankSeven.UpperOddCut
open Lean.Grind Pauli ComplexScalar
open PauliPairContraction (image normSum)
open AnticommutingDefect (sumCongrMem)
variable {R α β γ : Type} [Lean.Grind.CommRing R] [DecidableEq α]
private theorem reSum {ι : Type} (xs : List ι) (f : ι→ ComplexScalar R) : (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons u us ih => change (f u+sumOver us f).re=_; rw [re_add,ih]; rfl
def cutLine (N : R) (v : α→ ComplexScalar R) (i j : α) :=
  (if i=j then ofReal N else 0)-ComplexScalar.star (v i)*v j
private theorem cutImage (ys : List α) (nd : ys.Nodup) (i : α) (hi : i∈ys)
    (N : R) (v : α→ ComplexScalar R) (T : β→α→ ComplexScalar R) (a : β) :
    image ys T (cutLine N v i) a=ofReal N*T a i-ComplexScalar.star (v i)*image ys T v a := by
  unfold image
  have eq (j : α) : T a j*cutLine N v i j=(if i=j then ofReal N*T a j else 0)-ComplexScalar.star (v i)*(T a j*v j) := by
    unfold cutLine; split <;> grind only
  rw [sumOverCongr ys eq,Compression.sumOverSub,←sumOverMulLeft,ExteriorPauliBase.sumOnIndex ys i _ nd hi]
private theorem cutRowEnergy (ys : List α) (nd : ys.Nodup) (v : α→ ComplexScalar R) (T : β→α→ ComplexScalar R) (a : β) :
    let N := normSum ys v
    sumOver ys (fun i => normSq (image ys T (cutLine N v i) a)) =
      N^2*sumOver ys (fun i => normSq (T a i))-N*normSq (image ys T v a) := by
  let N := normSum ys v
  let W := image ys T v a
  have each (i : α) (hi : i∈ys) :
      normSq (image ys T (cutLine N v i) a) =
      N^2*normSq (T a i)+normSq W*normSq (v i)-2*N*((T a i*v i)*ComplexScalar.star W).re := by
    rw [cutImage ys nd i hi]
    change normSq (ofReal N*T a i-ComplexScalar.star (v i)*W)=_
    simp only [normSq,re_sub,im_sub,re_mul,im_mul,re_star,im_star,re_ofReal,im_ofReal]; grind only
  have cross : sumOver ys (fun i => ((T a i*v i)*ComplexScalar.star W).re)=normSq W := by
    rw [←reSum,←sumOverMulRight]
    change (W*ComplexScalar.star W).re=normSq W
    rw [Lean.Grind.CommSemiring.mul_comm,re_star_mul_self]
  dsimp only
  change sumOver ys (fun i => normSq (image ys T (cutLine N v i) a)) = _
  rw [sumCongrMem ys _ _ each,Compression.sumOverSub,sumOverAdd,←sumOverMulLeft,←sumOverMulLeft,←sumOverMulLeft,cross]
  change N^2*sumOver ys (fun i => normSq (T a i))+normSq W*N-2*N*normSq W=_
  change _=N^2*sumOver ys (fun i => normSq (T a i))-N*normSq W
  grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem sumLe {ι : Type} (xs : List ι) {f g : ι→ R} (h : ∀ i∈xs,f i≤ g i) : sumOver xs f≤ sumOver xs g := by
  have q := Compression.sumOverNonnegative xs (fun i => g i-f i) (fun i hi => by have := h i hi; grind only)
  rw [Compression.sumOverSub] at q; grind only
theorem oddLoss (ys : List α) (nd : ys.Nodup) (odd : ys.length%2=1) (xs : List β)
    (T : β→α→ ComplexScalar R) (B : α→α→ ComplexScalar R) (s : R)
    (skew : ∀ i j,B i j = -B j i)
    (project : ∀ z,normSum ys (image ys B z)≤ normSum xs (image ys T z))
    (minimum : ∀ z,s*normSum ys z≤ normSum xs (image ys T z)) :
    s+sumOver ys (fun j => sumOver ys (fun i => normSq (B j i)))≤
      sumOver xs (fun a => sumOver ys (fun i => normSq (T a i))) := by
  obtain ⟨v,⟨r,hr,vr⟩,kill⟩ := OddSkewContraction.oddKernel ys nd odd B skew
  let N := normSum ys v
  have pos : 0< N := by
    change 0< sumOver ys _
    rw [(columnSplit ys r _ nd hr).2]
    have rest := Compression.sumOverNonnegative (deleteColumn ys r) (fun i => normSq (v i)) (fun i _ => normSq_nonnegative (v i))
    have atR := normSq_positive (v r) vr; grind only
  have summed := sumLe ys (fun i _ => project (cutLine N v i))
  change sumOver ys (fun i => sumOver ys (fun j => normSq (image ys B (cutLine N v i) j)))≤
    sumOver ys (fun i => sumOver xs (fun a => normSq (image ys T (cutLine N v i) a))) at summed
  rw [sumOverSwap ys ys,sumOverSwap ys xs] at summed
  have left (j : α) (hj : j∈ys) : sumOver ys (fun i => normSq (image ys B (cutLine N v i) j))=
      N^2*sumOver ys (fun i => normSq (B j i)) := by
    rw [cutRowEnergy ys nd v B j]
    have z : image ys B v j=0 := kill j hj
    rw [z]; simp only [normSq,re_zero,im_zero]; grind only
  rw [sumCongrMem ys _ _ left,←sumOverMulLeft] at summed
  have right (a : β) : sumOver ys (fun i => normSq (image ys T (cutLine N v i) a))=
      N^2*sumOver ys (fun i => normSq (T a i))-N*normSq (image ys T v a) := cutRowEnergy ys nd v T a
  rw [sumOverCongr xs right,Compression.sumOverSub,←sumOverMulLeft,←sumOverMulLeft] at summed
  have minV := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (minimum v) (Std.le_of_lt pos)
  change N*(s*N)≤ N*sumOver xs (fun a => normSq (image ys T v a)) at minV
  by_cases ok : s+sumOver ys (fun j => sumOver ys (fun i => normSq (B j i)))≤ sumOver xs (fun a => sumOver ys (fun i => normSq (T a i)))
  · exact ok
  · have bad := Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos pos pos) (show 0< s+sumOver ys (fun j => sumOver ys (fun i => normSq (B j i)))-sumOver xs (fun a => sumOver ys (fun i => normSq (T a i))) by grind only)
    grind only
end Order
end RankSeven.UpperOddCut
end
section
namespace RankSeven.UpperPairLoss
open Lean.Grind Pauli ComplexScalar UpperPairPfaffian PhysicalCutCapacities JointProbePayment
open PauliPairContraction (image normSum)
variable {R : Type} [Lean.Grind.CommRing R]
def rest (i : Fin 5) : Fin 7 := ⟨2+i.val, by omega⟩
private theorem restInj (i j : Fin 5) : rest i=rest j ↔ i=j := by
  constructor
  · intro h; have e := congrArg Fin.val h; apply Fin.ext; dsimp only [rest] at e; omega
  · intro h; rw [h]
theorem pauliLegNorm {n} (A : Basis n → Fin 7 → ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (p : Word n) (z : Fin 7 → ComplexScalar R) :
    normSum (qubitIndices n) (image (List.finRange 7) (pauliLeg A p) z)=normSum (List.finRange 7) z := by
  let L := qubitIndices n
  let Q := List.finRange 7
  let Z := fun i => ComplexScalar.star (z i)
  let V := image Q A Z
  let P := wordEntry (imaginaryUnit (R:=R)) p
  have conj (t : Basis n) : image Q (pauliLeg A p) z t = ComplexScalar.star (image L P V t) := by
    dsimp only [image,V,pauliLeg,Z]
    simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulLeft,sumOverMulRight]
    rw [sumOverSwap Q _]
    apply sumOverCongr; intro r; apply sumOverCongr; intro i
    unfold P; rw [ComplexPauliMoment.wordHermitian]; grind only
  have normalized := (PauliPairContraction.wordIsometry p V).trans
    (PauliPairContraction.imageNorm L Q (List.nodup_finRange 7) (fun i => List.mem_finRange i) A orth Z)
  change normSum L (image Q (pauliLeg A p) z)=normSum Q z
  simpa only [normSum,conj,normSq_star,Z] using (show normSum L (fun t => ComplexScalar.star (image L P V t))=normSum Q z by
    simpa only [normSum,Z,normSq_star] using normalized)
private def combine {C : Type} (a b : C) (v : Fin 5→ C) (i : Fin 7) : C := match i.val with
  | 0 => a | 1 => b | 2 => v 0 | 3 => v 1 | 4 => v 2 | 5 => v 3 | _ => v 4
private theorem folded {C : Type} [Lean.Grind.CommRing C] (D : Fin 7→ C) (h a : C) (b c z : Fin 5→ C) :
    sumOver (List.finRange 5) (fun j => h*(a*D (rest j)-b j*D 1+c j*D 0)*z j) =
    sumOver (List.finRange 7) (fun i => D i*combine (h*sumOver (List.finRange 5) (fun j => c j*z j))
      (-(h*sumOver (List.finRange 5) (fun j => b j*z j))) (fun j => h*a*z j) i) := by
  change h*(a*D 2-b 0*D 1+c 0*D 0)*z 0+(h*(a*D 3-b 1*D 1+c 1*D 0)*z 1+(h*(a*D 4-b 2*D 1+c 2*D 0)*z 2+(h*(a*D 5-b 3*D 1+c 3*D 0)*z 3+(h*(a*D 6-b 4*D 1+c 4*D 0)*z 4+(0))))) =
    D 0*(h*(c 0*z 0+(c 1*z 1+(c 2*z 2+(c 3*z 3+(c 4*z 4+(0)))))))+
    (D 1*(-(h*(b 0*z 0+(b 1*z 1+(b 2*z 2+(b 3*z 3+(b 4*z 4+(0))))))))+
    (D 2*(h*a*z 0)+(D 3*(h*a*z 1)+(D 4*(h*a*z 2)+(D 5*(h*a*z 3)+(D 6*(h*a*z 4)+(0)))))))
  grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem freePart (a b h : ComplexScalar R) (z : Fin 5→ ComplexScalar R) :
    normSq h*normSum (List.finRange 5) z≤ normSum (List.finRange 7) (combine a b (fun i => h*z i)) := by
  change normSq h*(normSq (z 0)+(normSq (z 1)+(normSq (z 2)+(normSq (z 3)+(normSq (z 4)+(0)))))) ≤
    normSq a+(normSq b+(normSq (h*z 0)+(normSq (h*z 1)+(normSq (h*z 2)+(normSq (h*z 3)+(normSq (h*z 4)+(0)))))))
  simp only [normSq_mul]; have := normSq_nonnegative a; have := normSq_nonnegative b; grind only
theorem legMinimum {n} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (p : Word n) (hp : p∈MixedDefect.oddWords n) (z : Fin 5→ ComplexScalar R) :
    (2*half^n)^2*pairWeight A p 0 1*normSum (List.finRange 5) z ≤
      normSum (qubitIndices n) (image (List.finRange 5) (fun t i => leg half A ((0,1),rest i) t p) z) := by
  let h := ofReal (2*half^n)
  let a := pair A p 0 1
  let b (i : Fin 5) := pair A p 0 (rest i)
  let c (i : Fin 5) := pair A p 1 (rest i)
  let s := h*sumOver (List.finRange 5) (fun i => c i*z i)
  let v := -(h*sumOver (List.finRange 5) (fun i => b i*z i))
  let Z := combine s v (fun i => (h*a)*z i)
  have coord (t : Basis n) : image (List.finRange 5) (fun t i => leg half A ((0,1),rest i) t p) z t =
      image (List.finRange 7) (pauliLeg A p) Z t := by
    unfold image; simp only [anchoredLeg half unit A p hp]
    exact folded (pauliLeg A p t) h a b c z
  have factor : normSq (h*a)=(2*half^n)^2*pairWeight A p 0 1 := by
    simp only [h,a,pair,pairWeight,normSq_mul,normSq_star,normSq_ofReal]
  rw [←factor]
  exact Std.le_trans (freePart s v (h*a) z) (Std.le_of_eq ((pauliLegNorm A orth p Z).symm.trans (congrArg (normSum (qubitIndices n)) (funext coord).symm)))
theorem perWordOddCut {n} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (p : Word n) (hp : p∈MixedDefect.oddWords n) :
    (2*half^n)^2*pairWeight A p 0 1+
      sumOver (List.finRange 5) (fun j => sumOver (List.finRange 5) (fun i => normSq (columnCoef half A ((0,1),rest i,rest j) p))) ≤
      sumOver (qubitIndices n) (fun t => sumOver (List.finRange 5) (fun i => normSq (leg half A ((0,1),rest i) t p))) := by
  let T t i := leg half A ((0,1),rest i) t p
  let B j i := columnCoef half A ((0,1),rest i,rest j) p
  let F t i := A t (rest i)
  have ort (i j : Fin 5) : sumOver (qubitIndices n) (fun t => ComplexScalar.star (F t i)*F t j)=if i=j then 1 else 0 := by
    change sumOver _ (fun t => ComplexScalar.star (A t (rest i))*A t (rest j)) = _
    rw [orth]; by_cases k : i=j <;> simp [k,restInj]
  apply UpperOddCut.oddLoss (List.finRange 5) (List.nodup_finRange 5) (by decide) (qubitIndices n) T B _
  · intro i j; exact anchoredSkew half unit A p hp (rest j) (rest i)
  · intro z
    have proj (j : Fin 5) : image (List.finRange 5) B z j=sumOver (qubitIndices n) (fun t => ComplexScalar.star (F t j)*image (List.finRange 5) T z t) := by
      unfold image B
      have c (i : Fin 5) : columnCoef half A ((0,1),rest i,rest j) p=sumOver (qubitIndices n) (fun t => ComplexScalar.star (F t j)*T t i) := coefficientFromLeg half A ((0,1),rest i) (rest j) p
      simp only [c,sumOverMulRight,sumOverMulLeft]
      rw [sumOverSwap]; apply sumOverCongr; intro t; apply sumOverCongr; intro i; grind only
    unfold normSum; simp only [proj]
    exact frameBessel (List.finRange 5) (qubitIndices n) (List.nodup_finRange 5) (fun i => List.mem_finRange i) F ort _
  · exact legMinimum half unit A orth p hp
end Order
end RankSeven.UpperPairLoss
end
section
namespace RankSeven.UpperPairCap
open Lean.Grind Pauli ComplexScalar PhysicalCutCapacities AnticommutingDefect UpperPairPfaffian UpperPairLoss
open ExteriorCuts (Wedge7 wedges)
open PackingPolynomial (link physicalWeights)
variable {R : Type} [Lean.Grind.CommRing R]
def walls : List Wedge7 := [⟨0,1,2,3,by decide,by decide,by decide⟩,⟨0,1,2,4,by decide,by decide,by decide⟩,⟨0,1,2,5,by decide,by decide,by decide⟩,⟨0,1,2,6,by decide,by decide,by decide⟩,⟨0,1,3,4,by decide,by decide,by decide⟩,⟨0,1,3,5,by decide,by decide,by decide⟩,⟨0,1,3,6,by decide,by decide,by decide⟩,⟨0,1,4,5,by decide,by decide,by decide⟩,⟨0,1,4,6,by decide,by decide,by decide⟩,⟨0,1,5,6,by decide,by decide,by decide⟩]
private theorem wallList : wedges.filter (fun w => PackingDual.occupied w 0 && PackingDual.occupied w 1)=walls := by decide
private theorem filterSum {C α : Type} [Lean.Grind.CommRing C] (xs : List α) (h : α→ Bool) (f : α→ C) :
    sumOver xs (fun i => if h i then f i else 0)=sumOver (xs.filter h) f := by
  induction xs with
  | nil => rfl
  | cons a tail ih => cases b : h a <;> simp [sumOver,b] at ih ⊢ <;> grind only
private theorem zeros {C α : Type} [Lean.Grind.CommRing C] (xs : List α) : sumOver xs (fun _ => (0:C))=0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => change 0+sumOver as _=0; rw [ih]; grind only
private theorem wallSum (x : Wedge7→ R) : link x 0 1=sumOver walls x :=
  (filterSum wedges _ _).trans (congrArg (fun ws => sumOver ws x) wallList)
private theorem offDiagonal (g : Fin 5→ Fin 5→ R) (diag : ∀ i,g i i=0) (flip : ∀ i j,g j i=g i j) :
    sumOver (List.finRange 5) (fun j => sumOver (List.finRange 5) (fun i => g i j)) =
      2*(g 0 1+(g 0 2+(g 0 3+(g 0 4+(g 1 2+(g 1 3+(g 1 4+(g 2 3+(g 2 4+(g 3 4+(0))))))))))) := by
  change (g 0 0+(g 1 0+(g 2 0+(g 3 0+(g 4 0+(0))))))+((g 0 1+(g 1 1+(g 2 1+(g 3 1+(g 4 1+(0))))))+((g 0 2+(g 1 2+(g 2 2+(g 3 2+(g 4 2+(0))))))+((g 0 3+(g 1 3+(g 2 3+(g 3 3+(g 4 3+(0))))))+((g 0 4+(g 1 4+(g 2 4+(g 3 4+(g 4 4+(0))))))+(0))))) = _
  rw [diag 0,diag 1,diag 2,diag 3,diag 4,flip 0 1,flip 0 2,flip 0 3,flip 0 4,flip 1 2,flip 1 3,flip 1 4,flip 2 3,flip 2 4,flip 3 4]; grind only
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem orderedColumns {n} (half : R) (unit : 2*half=1) (A : Basis n→ Fin 7→ ComplexScalar R) :
    sumOver (List.finRange 5) (fun j => sumOver (List.finRange 5) (fun i => rowMass half A ((0,1),rest i,rest j)))=
      2*sumOver walls (fun w => rowMass half A (FrameExteriorSector.sourceTuple w)) := by
  let g i j := rowMass half A ((0,1),rest i,rest j)
  have flip (i j : Fin 5) : g j i=g i j := by
    apply sumCongrMem
    intro p hp
    change normSq (columnCoef half A ((0,1),rest j,rest i) p)=_
    rw [anchoredSkew half unit A p hp]
    simp only [normSq,re_neg,im_neg]; grind only
  have diag (i : Fin 5) : g i i=0 := by
    have zero (p : Word n) (hp : p∈MixedDefect.oddWords n) : columnCoef half A ((0,1),rest i,rest i) p=0 := by
      have skew := anchoredSkew half unit A p hp (rest i) (rest i)
      have re := congrArg ComplexScalar.re skew; have im := congrArg ComplexScalar.im skew
      apply ComplexScalar.ext <;> simp only [re_neg,im_neg,re_zero,im_zero] at * <;> grind only
    change sumOver (MixedDefect.oddWords n) _=0
    rw [sumCongrMem _ _ (fun _ => (0:R)) (fun p hp => by rw [zero p hp]; simp [normSq]; grind only),zeros]
  exact offDiagonal g diag flip
theorem physicalPairCap (half : R) (unit : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    3*link (physicalWeights half unit k A) 0 1≤7 := by
  let n := k+3
  let h := half^n
  let os := MixedDefect.oddWords n
  let Q := List.finRange 5
  let L := qubitIndices n
  let S := fun w => rowMass half A (FrameExteriorSector.sourceTuple w)
  let x := physicalWeights half unit k A
  have avg := JointProbeGram.pairWeightAverage half unit A orth 0 1 (by decide)
  change (2*h)*sumOver os (fun p => JointProbePayment.pairWeight A p 0 1)=1 at avg
  let gain (p : Word n) := (2*h)^2*JointProbePayment.pairWeight A p 0 1
  have paid : sumOver os gain=2*h := by
    unfold gain; rw [←sumOverMulLeft]; have m := congrArg (fun a : R => 2*h*a) avg; change 2*h*((2*h)*sumOver os (fun p => JointProbePayment.pairWeight A p 0 1))=2*h*1 at m; grind only
  let m j i (p : Word n) := normSq (columnCoef half A ((0,1),rest i,rest j) p)
  let l t i (p : Word n) := normSq (leg half A ((0,1),rest i) t p)
  have bound := UpperOddCut.sumLe os (fun p hp => perWordOddCut half unit A orth p hp)
  change sumOver os (fun p => gain p+sumOver Q (fun j => sumOver Q (fun i => m j i p)))≤
    sumOver os (fun p => sumOver L (fun t => sumOver Q (fun i => l t i p))) at bound
  rw [sumOverAdd,paid,sumOverSwap os Q] at bound
  have cols (j : Fin 5) : sumOver os (fun p => sumOver Q (fun i => m j i p))=sumOver Q (fun i => rowMass half A ((0,1),rest i,rest j)) := sumOverSwap _ _ _
  rw [sumOverCongr Q cols,orderedColumns half unit A] at bound
  have rows (p : Word n) : sumOver L (fun t => sumOver Q (fun i => l t i p))=sumOver Q (fun i => sumOver L (fun t => l t i p)) := sumOverSwap _ _ _
  rw [sumOverCongr os rows,sumOverSwap os Q] at bound
  have distinctFree : ∀ i : Fin 5, distinct ((0,1),rest i) := by unfold distinct; decide
  have each (i : Fin 5) : 2*sumOver os (fun p => sumOver L (fun t => l t i p))=3*(4*h) :=
    oneHoleFrameMass half unit A orth ((0,1),rest i) (distinctFree i)
  have total := (sumOverMulLeft Q (fun i => sumOver os (fun p => sumOver L (fun t => l t i p))) 2).trans (sumOverCongr Q each)
  change 2*sumOver Q (fun i => sumOver os (fun p => sumOver L (fun t => l t i p)))=
    (3*(4*h))+((3*(4*h))+((3*(4*h))+((3*(4*h))+((3*(4*h))+(0))))) at total
  have normalized (w : Wedge7) : 2*S w=(3*(4*h))*x w := coordinateMass half unit k A w
  have mass := (sumOverMulLeft walls S 2).trans ((sumOverCongr walls normalized).trans (sumOverMulLeft walls x (3*(4*h))).symm)
  rw [←wallSum x] at mass
  change 2*h+2*sumOver walls S≤ sumOver Q (fun i => sumOver os (fun p => sumOver L (fun t => l t i p))) at bound
  have onePos : (0:R)<1 := Lean.Grind.OrderedRing.zero_lt_one
  have hp : 0< half := by grind only
  have pos (m : Nat) : 0< half^m := by
    induction m with
    | zero => simpa only [Lean.Grind.Semiring.pow_zero] using onePos
    | succ m ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_pos ih hp
  have hn : 0< h := pos n
  by_cases ok : 3*link x 0 1≤7
  · exact ok
  · have bad := Lean.Grind.OrderedRing.mul_pos hn (show 0<3*link x 0 1-7 by grind only)
    grind only
end RankSeven.UpperPairCap
end
section
namespace RankSeven.HighestAnchorSelection
open Lean.Grind Pauli ComplexScalar JointProbePayment JointProbeGram WeightedProbeShift
open MixedDefect (oddWords)
open PhysicalCompressionEffect (OrthonormalFrame)
open PackingPolynomial (physicalWeights link)
open UpperFrameTrace (highExcess)
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
theorem largeGram (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar F)
    (mu : Fin 7 → F) (orth : OrthonormalFrame A) (large : 10≤63*(physicalPayment half h2 k A mu).kappaOne) :
    10*highExcess (physicalWeights half h2 k A)≤21*(physicalPayment half h2 k A mu).kappaOne := by
  have cap := UpperPairCap.physicalPairCap half h2 k A orth
  unfold highExcess; grind only
private theorem denom (a : F) {d : F} (pos : 0< d) : d*(a/d)=a := by
  have ok := Lean.Grind.Field.mul_inv_cancel (show d≠0 by grind only)
  rw [Lean.Grind.Field.div_eq_mul_inv]; grind only
theorem threshold (P kappa : F) (P1 : P≤1) (top : 1-kappa≤ P) (small : 63*kappa≤10) :
    let t := (101-50*P)/100
    1<2*t ∧ t< P ∧ 2< P+2*t ∧ 2*P+t<3*(1-kappa) := by
  let t := (101-50*P)/100
  have one : (0:F)<1 := Lean.Grind.OrderedRing.zero_lt_one
  have eq : 100*t=101-50*P := denom _ (by grind only)
  change 1<2*t ∧ t< P ∧ 2< P+2*t ∧ 2*P+t<3*(1-kappa)
  grind only
private theorem maximum {α : Type} (f : α→ F) (xs : List α) (a : α) :
    ∃p,p∈a::xs ∧ ∀q∈a::xs,f q≤ f p := by
  induction xs generalizing a with
  | nil => exact ⟨a,by simp,fun q h => (List.mem_singleton.mp h) ▸ Std.le_refl _⟩
  | cons b bs ih =>
    obtain ⟨p,mem,top⟩ := ih b
    by_cases good : f a≤ f p
    · refine ⟨p,List.mem_cons_of_mem _ mem,?_⟩
      intro q h; rcases List.mem_cons.mp h with rfl|h; exact good; exact top q h
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro q h; rcases List.mem_cons.mp h with rfl|h; exact Std.le_refl _
      have e := top q h; grind only
private theorem averageLe (half : F) (h2 : 2*half=1) {n : Nat} (f g : Word n→ F)
    (le : ∀p∈oddWords n,f p≤ g p) : oddAverage half f≤ oddAverage half g := by
  have h := Compression.sumOverNonnegative (oddWords n) (fun p => g p-f p) (fun p hp => by have := le p hp; grind only)
  rw [Compression.sumOverSub] at h
  have pp (n : Nat) : 0≤ half^n := by
    induction n with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_le_one
    | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by grind only)
  apply Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (by grind only) (show 0≤2*half^n by have := pp n; grind only)
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] in
private theorem avgAdd {n : Nat} (half : F) (f g : Word n→ F) :
    oddAverage half (fun p => f p+g p)=oddAverage half f+oddAverage half g := by unfold oddAverage; rw [sumOverAdd]; grind only
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] in
private theorem avgSub {n : Nat} (half : F) (f g : Word n→ F) :
    oddAverage half (fun p => f p-g p)=oddAverage half f-oddAverage half g := by unfold oddAverage; rw [Compression.sumOverSub]; grind only
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] in
private theorem avgMul {n : Nat} (half c : F) (f : Word n→ F) :
    oddAverage half (fun p => c*f p)=c*oddAverage half f := by unfold oddAverage; rw [←sumOverMulLeft]; grind only
noncomputable local instance : DecidableRel ((·<·) : F→ F→ Prop) := fun _ _ => Classical.propDecidable _
theorem physicalHeavyAnchor (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar F)
    (mu : Fin 7 → F) (orth : OrthonormalFrame A) (small : 63*(physicalPayment half h2 k A mu).kappaOne≤10) :
    let f (p : Word (k+3)) := pairWeight A p 0 1
    ∃p∈oddWords (k+3), ∃t:F,
      (∀q∈oddWords (k+3), f q≤ f p) ∧ 100*t=101-50*f p ∧ 1<2*t ∧ t< f p ∧
      2< f p+2*t ∧ 2<3*oddAverage half (fun q => if t< f q then f q else 0) := by
  classical
  let n := k+3
  let os := oddWords n
  let f (p : Word n) := pairWeight A p 0 1
  let κ := (physicalPayment half h2 k A mu).kappaOne
  have av : oddAverage half f=1 := pairWeightAverage half h2 A orth 0 1 (by decide)
  have one : (0:F)<1 := Lean.Grind.OrderedRing.zero_lt_one
  have ex : ∃p∈os,∀q∈os,f q≤ f p := by
    cases ho : os with
    | nil =>
      have z : oddAverage half f=0 := by change 2*half^n*sumOver os f=0; rw [ho]; change _*0=0; grind only
      grind only
    | cons a as => exact maximum f as a
  obtain ⟨p,hp,top⟩ := ex
  let P := f p
  let t := (101-50*P)/100
  let keep (v : Word n) := if t< f v then f v else 0
  let H := oddAverage half keep
  let sq := oddAverage half (fun i => (f i)^2)
  have f0 (v : Word n) : 0≤ f v := normSq_nonnegative _
  have P1 : P≤1 := by
    have lim := leadingTriangle A orth p hp
    have b := normSq_nonnegative (pairAmplitude A p 0 2)
    have c := normSq_nonnegative (pairAmplitude A p 1 2)
    change 0≤ pairWeight A p 0 2 at b; change 0≤ pairWeight A p 1 2 at c
    change P+pairWeight A p 0 2+pairWeight A p 1 2≤1 at lim; grind only
  have ident : κ=1-sq := by
    change oddAverage half (fun i => f i*(1-f i))=_
    have eq (i : Word n) : f i*(1-f i)=f i-(f i)^2 := by grind only
    simp only [eq,avgSub,av]; rfl
  have avgTop := averageLe half h2 (fun v => (f v)^2) (fun v => P*f v) (fun v hv => by
    have h := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (top v hv) (f0 v); change f v*f v≤ P*f v at h; grind only)
  rw [avgMul,av] at avgTop
  change sq≤ P*1 at avgTop
  have cap : 1-κ≤ P := by grind only
  have cut := threshold P κ P1 cap small
  change 1<2*t ∧ t< P ∧ 2< P+2*t ∧ 2*P+t<3*(1-κ) at cut
  have cmp (v : Word n) (hv : v∈os) : (f v)^2≤ t*f v+(P-t)*keep v := by
    by_cases h : t< f v
    · have ho := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (top v hv) (f0 v)
      change f v*f v≤ P*f v at ho; unfold keep; simp only [h,ite_true]; grind only
    · have ho := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (show f v≤ t by grind only) (f0 v)
      unfold keep; simp only [h,ite_false]; grind only
  have e := averageLe half h2 _ _ cmp
  rw [avgAdd,avgMul,avgMul,av] at e
  change sq≤ t*1+(P-t)*H at e
  have mass : 2<3*H := by
    by_cases good : 2<3*H
    · exact good
    · have v := Lean.Grind.OrderedRing.mul_nonneg (show 0≤ P-t by grind only) (show 0≤2-3*H by grind only); grind only
  exact ⟨p,hp,t,top,denom _ (by grind only),cut.1,cut.2.1,cut.2.2.1,mass⟩
end RankSeven.HighestAnchorSelection
end

section
namespace RankSeven.HighestAnchorCommutation
open Lean.Grind Pauli ComplexScalar HeadPauliFourier PauliEdgeBlocks
open PhysicalCompressionEffect (OrthonormalFrame)
open PhysicalPairedReduction (dagger)
open JointProbePayment (pairWeight pairAmplitude)
open SymmetricDefect (anti)
open HighestAnchorSelection WeightedProbeShift
open StabilizerCharacterBasis (act)
open PhysicalAntiQuartic (cocycle axisCocycle)
open MixedDefect (oddWords)
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private def ip {α : Type} (xs : List α) (x y : α→ ComplexScalar R) := sumOver xs (fun a => ComplexScalar.star (x a)*y a)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem ipStar {α} (xs : List α) (x y : α→ ComplexScalar R) : ComplexScalar.star (ip xs x y)=ip xs y x := by
  unfold ip; rw [ComplexExterior.starSumOver]; apply sumOverCongr; intro a; simp only [ComplexScalar.star_mul,ComplexScalar.star_star]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem cocycleNorm {n : Nat} (p q : Word n) : normSq (cocycle (imaginaryUnit (R:=R)) p q)=1 := by
  induction p with
  | empty => cases q; change normSq (1:ComplexScalar R)=1; unfold normSq; rw [re_one,im_one]; grind only
  | cons a p ih =>
    cases q with
    | cons b q =>
      rw [cocycle,normSq_mul,ih]; cases a <;> cases b <;>
        simp only [axisCocycle,normSq,imaginaryUnit,re_one,im_one,re_neg,im_neg] <;> grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem actAdjoint {n : Nat} (p : Word n) (x y : Basis n → ComplexScalar R) :
    ip (qubitIndices n) (act p x) y=ip (qubitIndices n) x (act p y) := by
  let xs := qubitIndices n
  let P := wordEntry (imaginaryUnit (R:=R)) p
  change sumOver xs (fun i => ComplexScalar.star (sumOver xs (fun j => P i j*x j))*y i)=sumOver xs (fun j => ComplexScalar.star (x j)*sumOver xs (fun i => P j i*y i))
  simp only [ComplexExterior.starSumOver,sumOverMulRight,sumOverMulLeft,ComplexScalar.star_mul]
  rw [sumOverSwap]; apply sumOverCongr; intro j; apply sumOverCongr; intro i
  change ComplexScalar.star (wordEntry imaginaryUnit p i j)*ComplexScalar.star (x j)*y i=ComplexScalar.star (x j)*(wordEntry imaginaryUnit p j i*y i)
  rw [ComplexPauliMoment.wordHermitian]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem legStar {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (p : Word n) (t : Basis n) :
    UpperPairPfaffian.pauliLeg A p t 0=ComplexScalar.star (act p (fun i => A i 0) t) := by
  unfold UpperPairPfaffian.pauliLeg act; rw [ComplexExterior.starSumOver]
  apply sumOverCongr; intro i; rw [ComplexScalar.star_mul,ComplexPauliMoment.wordHermitian]; grind only
private theorem gramTriple {α : Type} (xs : List α) (x y z w : α → ComplexScalar R)
    (xx : ip xs x x = 1) (yy : ip xs y y = 1) (zz : ip xs z z = 1) (ww : ip xs w w = 1)
    (xy : ip xs x y = ip xs y x) (xz : ip xs x z = ip xs z x)
    (yz : ip xs y z = - ip xs z y) :
    normSq (ip xs x w) + normSq (ip xs y w) + normSq (ip xs z w) ≤ 2 := by
  let a := ip xs x w
  let b := ip xs y w
  let c := ip xs z w
  let U := fun i => (w i + w i) + ((-a)*x i + ((-b)*y i + (-c)*z i))
  let V := fun i => (-ComplexScalar.star a)*x i + (ComplexScalar.star b*y i + ComplexScalar.star c*z i)
  have neg (v : ComplexScalar R) : ComplexScalar.star (-v) = -ComplexScalar.star v := by
    apply ComplexScalar.ext <;> simp only [re_star,im_star,re_neg,im_neg] <;> grind only
  have px (x y z : α → ComplexScalar R) :
      ip xs (fun i => x i + y i) z = ip xs x z + ip xs y z := by
    unfold ip; rw [←sumOverAdd]; apply sumOverCongr; intro i; rw [ComplexScalar.star_add]; grind only
  have py (x y z : α → ComplexScalar R) :
      ip xs x (fun i => y i + z i) = ip xs x y + ip xs x z := by
    unfold ip; rw [←sumOverAdd]; apply sumOverCongr; intro i; grind only
  have lx (d : ComplexScalar R) (x y : α → ComplexScalar R) :
      ip xs (fun i => d*x i) y = ComplexScalar.star d * ip xs x y := by
    unfold ip; rw [sumOverMulLeft]; apply sumOverCongr; intro i; rw [ComplexScalar.star_mul]; grind only
  have ly (d : ComplexScalar R) (x y : α → ComplexScalar R) :
      ip xs x (fun i => d*y i) = d * ip xs x y := by
    unfold ip; rw [sumOverMulLeft]; apply sumOverCongr; intro i; grind only
  have nonneg (t : α → ComplexScalar R) : 0 ≤ (ip xs t t).re := by
    have e (ys : List α) : ip ys t t = ofReal (sumOver ys (fun i => normSq (t i))) := by
      unfold ip; simp only [ComplexScalar.star_mul_self]; induction ys with
      | nil => change (0:ComplexScalar R)=ofReal (0:R); rfl
      | cons h l ih =>
        change ofReal (normSq (t h)) + sumOver l _ = ofReal (normSq (t h) + sumOver l _)
        rw [ih]; apply ComplexScalar.ext <;> simp only [re_add,im_add,re_ofReal,im_ofReal] <;> grind only
    rw [e,re_ofReal]
    exact Compression.sumOverNonnegative _ _ (fun i _ => normSq_nonnegative _)
  have eq : ip xs U U + ip xs V V = 1+1+1+1 -
      ((ComplexScalar.star a*a+ComplexScalar.star b*b+ComplexScalar.star c*c)+(ComplexScalar.star a*a+ComplexScalar.star b*b+ComplexScalar.star c*c)) := by
    have wx : ip xs w x = ComplexScalar.star a := (ipStar xs x w).symm
    have wy : ip xs w y = ComplexScalar.star b := (ipStar xs y w).symm
    have wz : ip xs w z = ComplexScalar.star c := (ipStar xs z w).symm
    simp only [U,V,px,py,lx,ly,neg,ComplexScalar.star_star,xx,yy,zz,ww,xy,xz,yz,wx,wy,wz]
    unfold a b c; grind only
  have realEq := congrArg ComplexScalar.re eq
  simp only [ComplexScalar.star_mul_self,re_add,re_sub,re_one,re_ofReal] at realEq
  change normSq a + normSq b + normSq c ≤ 2
  have h := nonneg U
  have g := nonneg V
  grind only
theorem threeWord {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (orth : OrthonormalFrame A)
    (p q r : Word n) (bad : anti (wordAdd p q) (wordAdd p r) = true) :
    pairWeight A p 0 1 + pairWeight A q 0 1 + pairWeight A r 0 1 ≤ 2 := by
  let xs := qubitIndices n
  let u i := A i 0
  let w i := ComplexScalar.star (A i 1)
  let d := wordAdd p q
  let f := wordAdd p r
  let x := act p u
  have unit (j : Fin 7) : ip xs (fun t => A t j) (fun t => A t j) = 1 :=
    (orth j j).trans (if_pos rfl)
  have ww : ip xs w w = 1 := by
    rw [←unit 1]; unfold ip; apply sumOverCongr; intro i; unfold w; rw [ComplexScalar.star_star]; grind only
  have norm (j : Word n) (t : Basis n → ComplexScalar R) (ok : ip xs t t=1) :
      ip xs (act j t) (act j t)=1 := by
    have sq : act j (act j t)=t := funext (StabilizerCharacterBasis.actSquare j t)
    rw [actAdjoint,sq,ok]
  have xx : ip xs x x=1 := norm p u (unit 0)
  have rev : ip xs (act d x) (act f x) = - ip xs (act f x) (act d x) := by
    have swap : act d (act f x) = fun i => -act f (act d x) i := by
      funext i
      rw [StabilizerCharacterBasis.actProduct d f x,StabilizerCharacterBasis.actProduct f d x,
        PhysicalAntiQuartic.cocycleSwap (imaginaryUnit (R:=R)) d f,wordAddComm d f]
      change anti d f=true at bad
      simp only [SymmetricDefect.chi,bad,SymmetricDefect.phase,ite_true]; grind only
    have flip (ys : List (Basis n)) (v : Basis n → ComplexScalar R) :
        ip ys x (fun i => -v i) = -ip ys x v := by
      induction ys with
      | nil => change 0= -(0:ComplexScalar R); grind only
      | cons i ys ih =>
        change ComplexScalar.star (x i)*(-v i)+ip ys x (fun j => -v j)= -(ComplexScalar.star (x i)*v i+ip ys x v)
        rw [ih]; grind only
    rw [actAdjoint,actAdjoint f,swap,flip]
  have raw (j : Word n) : normSq (ip xs (act j u) w) = pairWeight A j 0 1 := by
    have e : ip xs (act j u) w = UpperPairPfaffian.pair A j 0 1 := by
      rw [←UpperPairPfaffian.pairFromLeg]; unfold ip
      apply sumOverCongr; intro t; rw [legStar]
      change ComplexScalar.star (act j u t)*ComplexScalar.star (A t 1)=ComplexScalar.star (A t 1)*ComplexScalar.star (act j u t); grind only
    rw [e]; exact normSq_star _
  have shifted (j : Word n) : normSq (ip xs (act (wordAdd p j) x) w) = pairWeight A j 0 1 := by
    let m := cocycle (imaginaryUnit (R:=R)) (wordAdd p j) p
    have e : ip xs (act (wordAdd p j) x) w = ComplexScalar.star m * ip xs (act j u) w := by
      unfold ip; rw [sumOverMulLeft]; apply sumOverCongr; intro i
      have h : wordAdd (wordAdd p j) p = j := by rw [wordAddComm p j,wordAddCancel]
      unfold x; rw [StabilizerCharacterBasis.actProduct,h,ComplexScalar.star_mul]; unfold m; grind only
    rw [e,normSq_mul,normSq_star,cocycleNorm,raw,Lean.Grind.Semiring.one_mul]
  have h := gramTriple xs x (act d x) (act f x) w xx (norm d x xx) (norm f x xx) ww
    (actAdjoint d x x).symm (actAdjoint f x x).symm rev
  change normSq (ip xs (act p u) w)+normSq (ip xs (act (wordAdd p q) x) w)+normSq (ip xs (act (wordAdd p r) x) w)≤2 at h
  rwa [raw,shifted,shifted] at h
section Lean.Grind.Field
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
noncomputable local instance : DecidableRel ((·<·) : F→ F→ Prop) := fun _ _ => Classical.propDecidable _
theorem physicalHeavyCoset (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar F)
    (mu : Fin 7 → F) (orth : OrthonormalFrame A) (small : 63*(physicalPayment half h2 k A mu).kappaOne≤10) :
    let f (v : Word (k+3)) := pairWeight A v 0 1
    ∃p∈oddWords (k+3),∃t:F, ∃G : HeavyPauliGroup.MaximalFamily (k+3),
      (∀q∈oddWords (k+3), t< f q → wordAdd p q∈G.labels) ∧
      2<3*JointProbeGram.oddAverage half (fun q => if t< f q then f q else 0) := by
  classical
  obtain ⟨p,hp,t,_top,_,pos,strict,slack,mass⟩ := physicalHeavyAnchor half h2 k A mu orth small
  let f (v : Word (k+3)) := pairWeight A v 0 1
  change t< f p at strict
  change 2< f p+2*t at slack
  let seed := (words (k+3)).filter (fun v => decide (∃q∈oddWords (k+3), t< f q ∧ wordAdd p q=v))
  have comm : ∀a∈seed,∀b∈seed,SymmetricDefect.anti a b=false := by
    intro a ha b hb
    obtain ⟨q,hq,eq,rfl⟩ := _root_.of_decide_eq_true (List.mem_filter.mp ha).2
    obtain ⟨r,hr,er,rfl⟩ := _root_.of_decide_eq_true (List.mem_filter.mp hb).2
    cases e : SymmetricDefect.anti (wordAdd p q) (wordAdd p r) with
    | false => rfl
    | true =>
      have h : f p+f q+f r≤2 := threeWord A orth p q r e
      grind only
  have nd : seed.Nodup := List.filter_sublist.nodup (MixedDefect.allWordsNodup _)
  obtain ⟨G,sub⟩ := HeavyPauliGroup.maximalExtension seed nd comm
  refine ⟨p,hp,t,G,?_,mass⟩
  intro q hq heavy
  exact sub (List.mem_filter.mpr ⟨AntiPairIncidence.wordsComplete _,_root_.decide_eq_true ⟨q,hq,heavy,rfl⟩⟩)
end Lean.Grind.Field
end RankSeven.HighestAnchorCommutation
end
section
namespace RankSeven.HighestAnchorOddCoset
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup
open StabilizerCosetTransform StabilizerOddSector StabilizerPairedCharacters
open JointProbeGram (oddAverage)
open MixedDefect (oddWord oddWords)
open PhysicalCompressionEffect (OrthonormalFrame)
open JointProbePayment (pairWeight)
open WeightedProbeShift (physicalPayment)
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
theorem evenCoset {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (z : TransposeOffset G) (c : Word n)
    (same : equiv G z.offset c) : oddWord c=false := by
  classical
  obtain ⟨T⟩ := transversalExists G
  let d := (2:R)^n
  let s (p : Word n) := (wordSign p:R)
  have sumS : sumOver (words n) s=d := by
    have g := MixedDefect.transposeGauss (C:=R) (unitWord n) (unitWord n)
    have a (p : Word n) : (chi p (unitWord n):R)=1 := by rw [chi,antiZero]; rfl
    have id : s (unitWord n)=1 := by unfold s; rw [MixedDefect.oddWordTransposeSign,oddId]; rfl
    change sumOver (words n) (fun p => s p*chi p (unitWord n)*chi p (unitWord n))=d*s (unitWord n)*s (unitWord n)*chi (unitWord n) (unitWord n) at g
    simp only [a,id,Lean.Grind.Semiring.mul_one] at g; exact g
  have eq (p g : Word n) (hg : g∈G.labels) : s (wordAdd g p)=s p*chi (wordAdd z.offset p) g := by
    unfold s; rw [signAdd,charAddLeft,chiSymm g p,MixedDefect.oddWordTransposeSign g,z.agrees g hg]; unfold chi; grind only
  have all := enumerate T s
  have eval (p : Word n) : sumOver G.labels (fun g => s (wordAdd g p))=if equiv G z.offset p then s p*d else 0 := by
    rw [AnticommutingDefect.sumCongrMem G.labels _ _ (eq p),←sumOverMulLeft,characterSum,cardinalCast (R:=R)]
    unfold equiv; split <;> grind only
  simp only [eval] at all
  obtain ⟨r,hr,hrz⟩ := T.cover z.offset
  have rep (p : Word n) (hp : p∈T.reps) : equiv G z.offset p ↔ p=r :=
    ⟨fun e => T.separated p hp r hr (trans (symm e) hrz),fun e => e ▸ hrz⟩
  rw [AnticommutingDefect.sumCongrMem T.reps _ (fun p => if r=p then s r*d else 0) (fun p hp => by
    rw [rep p hp]; by_cases h : p=r <;> simp [h,Ne.symm]),ExteriorPauliBase.sumOnIndex T.reps r _ T.nodup hr] at all
  have ce : equiv G c r := trans (symm same) hrz
  let g := wordAdd c r
  have src : wordAdd g r=c := wordAddCancel c r
  have C := eq r g ce
  have commute := (G.criterion (wordAdd z.offset r)).mp hrz g ce
  change s (wordAdd g r)=s r*chi (wordAdd z.offset r) g at C
  rw [src,chi,commute] at C
  change s c=s r*1 at C
  have inv : d*half^n=1 := SectorDefectAccounting.dimensionInverse half h2 n
  rw [sumS] at all
  have b := congrArg (fun y => y*half^n) all
  have nrm := congrArg (fun z => s r*z) inv
  have h : s c=1 := by grind only
  unfold s at h; rw [MixedDefect.oddWordTransposeSign] at h
  cases o : oddWord c
  · rfl
  · rw [o] at h; change -(1:R)=1 at h; have := Lean.Grind.OrderedRing.zero_lt_one (R:=R); grind only
theorem oddKernel {n : Nat} {G : MaximalFamily n} (z : TransposeOffset G) (p g : Word n)
    (op : oddWord p=true) (hg : g∈G.labels) :
    oddWord (wordAdd g p)=true ↔ anti (wordAdd z.offset p) g=false := by
  rw [oddAdd,z.agrees g hg,op,antiAddLeft,antiSymm g p]
  cases anti z.offset g <;> cases anti p g <;> decide
section Lean.Grind.Field
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
noncomputable local instance : DecidableRel ((·<·) : F→ F→ Prop) := fun _ _ => Classical.propDecidable _
theorem physicalOddCoset (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar F)
    (mu : Fin 7 → F) (orth : OrthonormalFrame A) (small : 63*(physicalPayment half h2 k A mu).kappaOne≤10) :
    let n := k+3
    ∃p∈oddWords n,∃G : MaximalFamily n,∃z : TransposeOffset G,
      let t := wordAdd z.offset p
      t∉G.labels ∧ 2*half^n*sumOver G.labels (fun g => if anti t g then 0 else (1:F))=1 ∧
      (∀g∈G.labels,oddWord (wordAdd g p)=true ↔ anti t g=false) ∧
      2<3*oddAverage half (fun q => if wordAdd p q∈G.labels then pairWeight A q 0 1 else 0) := by
  classical
  obtain ⟨p,hp,u,G,contained,mass⟩ := HighestAnchorCommutation.physicalHeavyCoset half h2 k A mu orth small
  obtain ⟨T⟩ := transversalExists G
  obtain ⟨z⟩ := offsetExists half h2 T
  have op := (List.mem_filter.mp hp).2
  change oddWord p=true at op
  have diff : wordAdd z.offset p∉G.labels := by
    intro h; have bad := evenCoset half h2 z p h; rw [bad] at op; contradiction
  refine ⟨p,hp,G,z,diff,halfGroup half h2 (G:=G) _ diff,fun g hg => oddKernel z p g op hg,?_⟩
  let f (q : Word (k+3)) := pairWeight A q 0 1
  let a (q : Word (k+3)) := if u< f q then f q else 0
  let b (q : Word (k+3)) := if wordAdd p q∈G.labels then f q else 0
  have each (q : Word (k+3)) (hq : q∈oddWords (k+3)) : a q≤ b q := by
    have nn : 0≤ f q := normSq_nonnegative _
    by_cases h : u< f q
    · have t := contained q hq h; simp [a,b,h,t]
    · unfold a b; simp only [h,ite_false]; split <;> grind only
  have raw := Compression.sumOverNonnegative (oddWords (k+3)) (fun q => b q-a q) (fun q hq => by have := each q hq; grind only)
  rw [Compression.sumOverSub] at raw
  have nn (r : Nat) : 0≤ half^r := by
    induction r with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_le_one
    | succ r ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by grind only)
  have le := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (show sumOver (oddWords (k+3)) a≤ sumOver (oddWords (k+3)) b by grind only)
    (show 0≤2*half^(k+3) by have := nn (k+3); grind only)
  change oddAverage half a≤ oddAverage half b at le
  change 2<3*oddAverage half a at mass
  change 2<3*oddAverage half b; grind only
end Lean.Grind.Field
end RankSeven.HighestAnchorOddCoset
end
section
namespace RankSeven.HighestCodeParseval
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup
open StabilizerCosetTransform StabilizerOddSector StabilizerPairedCharacters StabilizerCharacterBasis
open UpperPairPfaffian (pair pauliLeg)
open JointProbePayment (pairWeight)
open JointProbeGram (oddAverage)
open MixedDefect (oddWords oddWord)
open PhysicalCompressionEffect (OrthonormalFrame)
open WeightedProbeShift (physicalPayment)
variable {R α : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
def amplitudeBlock {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (p : Word n)
    (A : Basis n→ Fin 7→ ComplexScalar R) (a : Word n) : ComplexScalar R :=
  let xs := qubitIndices n
  let x j := A j 0
  sumOver xs (fun i => A i 1*sumOver xs (fun j => block half L a i j*act p x j))
def source {n : Nat} {G : MaximalFamily n} (L : Lift G) (p : Word n) (A : Basis n→ Fin 7→ ComplexScalar R) (g : Word n) :=
  (phase (L.sign g):ComplexScalar R)*sumOver (qubitIndices n) (fun i => A i 1*act g (act p (fun j => A j 0)) i)
theorem blockTransform {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (p : Word n)
    (A : Basis n→ Fin 7→ ComplexScalar R) (a : Word n) :
    amplitudeBlock half L p A a=transform ((ofReal half):ComplexScalar R) G (source L p A) a := by
  let xs := qubitIndices n
  let v := act p (fun j => A j 0)
  let sf (g : Word n) : ComplexScalar R := phase (L.sign g)
  let χ (g : Word n) : ComplexScalar R := chi a g
  let h := (ofReal half)^n
  let e (g : Word n) := sumOver xs (fun i => A i 1*act g v i)
  have eq (i : Basis n) : sumOver xs (fun j => block half L a i j*v j)=h*sumOver G.labels (fun g => (χ g*sf g)*act g v i) := by
    unfold block raw lifted; simp only [h,Lean.Grind.Semiring.mul_assoc,sumOverMulRight,sumOverMulLeft]
    rw [sumOverSwap]; apply sumOverCongr; intro g; unfold χ sf act; simp only [sumOverMulLeft]; apply sumOverCongr; intro j; grind only
  change sumOver xs (fun i => A i 1*sumOver xs (fun j => block half L a i j*v j))=h*sumOver G.labels (fun g => χ g*(sf g*e g))
  simp only [eq,e,sumOverMulLeft,Lean.Grind.Semiring.mul_assoc]; rw [sumOverSwap]
  apply sumOverCongr; intro g; apply sumOverCongr; intro i; grind only
private theorem unitNorm {n : Nat} (p q : Word n) : normSq (PhysicalAntiQuartic.cocycle (imaginaryUnit (R:=R)) p q)=1 := by
  induction p with
  | empty => cases q; change normSq (1:ComplexScalar R)=1; unfold normSq; rw [re_one,im_one]; grind only
  | cons a p ih =>
    cases q with
    | cons b q =>
      rw [PhysicalAntiQuartic.cocycle,normSq_mul,ih]; cases a <;> cases b <;>
        simp only [PhysicalAntiQuartic.axisCocycle,normSq,imaginaryUnit,re_one,im_one,re_neg,im_neg] <;> grind only
theorem sourceNorm {n : Nat} {G : MaximalFamily n} (L : Lift G) (p : Word n)
    (A : Basis n→ Fin 7→ ComplexScalar R) (g : Word n) : normSq (source L p A g)=pairWeight A (wordAdd g p) 0 1 := by
  let xs := qubitIndices n
  let x i := A i 0
  let q := wordAdd g p
  let c := PhysicalAntiQuartic.cocycle (imaginaryUnit (R:=R)) g p
  have same : sumOver xs (fun j => A j 1*act q x j)=ComplexScalar.star (pair A q 0 1) := by
    rw [←UpperPairPfaffian.pairFromLeg,ComplexExterior.starSumOver]
    apply sumOverCongr; intro j; rw [ComplexScalar.star_mul,ComplexScalar.star_star]
    apply congrArg (fun y => A j 1*y)
    unfold pauliLeg act; rw [ComplexExterior.starSumOver]; apply sumOverCongr; intro i
    rw [ComplexScalar.star_mul,ComplexScalar.star_star,ComplexPauliMoment.wordHermitian]; unfold x; grind only
  have eq : source L p A g=(phase (L.sign g):ComplexScalar R)*c*ComplexScalar.star (pair A q 0 1) := by
    unfold source; rw [←same,Lean.Grind.Semiring.mul_assoc]
    rw [sumOverMulLeft xs _ c]
    apply congrArg (fun y => (phase (L.sign g):ComplexScalar R)*y); apply sumOverCongr; intro j
    rw [actProduct]; unfold q c x; grind only
  rw [eq,normSq_mul,normSq_mul,unitNorm,normSq_star]
  unfold pair; rw [normSq_star]; cases h : L.sign g <;> simp [phase,normSq,re_one,im_one,pairWeight] <;> grind only
private theorem realSum (xs : List α) (f : α→ ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) ∧ (sumOver xs f).im=sumOver xs (fun i => (f i).im) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    change (f x+sumOver xs f).re=(f x).re+sumOver xs _ ∧ (f x+sumOver xs f).im=(f x).im+sumOver xs _
    rw [re_add,im_add,ih.1,ih.2]; exact ⟨rfl,rfl⟩
private theorem transformParts {n : Nat} (half : R) (G : MaximalFamily n) (f : Word n→ ComplexScalar R) (a : Word n) :
    (transform (ofReal half) G f a).re=transform half G (fun g => (f g).re) a ∧
    (transform (ofReal half) G f a).im=transform half G (fun g => (f g).im) a := by
  have sign (g : Word n) : (chi a g:ComplexScalar R)=ofReal (chi a g:R) := by unfold chi phase; cases anti a g <;> apply ComplexScalar.ext <;> simp <;> grind only
  unfold transform; simp only [←PhysicalPairedReduction.realEmbeddingPow,re_mul,im_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul,
    (realSum _ _).1,(realSum _ _).2,sign]
  constructor <;> congr 1 <;> grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem pairedIdentity {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G)
    (f : Word n → R) (t : Word n) :
    let m a := representative T (wordAdd a t)
    let F := transform half G f
    sumOver T.reps (fun a => (F a+F (m a))^2)=4*half^n*sumOver G.labels (fun g => if anti t g then 0 else (f g)^2) := by
  let m a := representative T (wordAdd a t)
  let F := transform half G f
  let keep (g : Word n) := if anti t g then 0 else f g
  have eq (a : Word n) : F a+F (m a)=2*transform half G keep a := by
    change transform half G f a+transform half G f (representative T (wordAdd a t))=_
    rw [shifted]; unfold transform; rw [sumOverMulLeft,sumOverMulLeft,sumOverMulLeft,←sumOverAdd,sumOverMulLeft]
    apply sumOverCongr; intro g; unfold keep chi phase; cases e : anti t g <;> simp [e] <;> grind only
  have pt (a : Word n) : (F a+F (m a))^2=4*(transform half G keep a)^2 := by rw [eq]; grind only
  have val :=  sumOverCongr T.reps pt
  rw [←sumOverMulLeft] at val
  have norm := parseval half h2 T keep
  change sumOver T.reps (fun a => (transform half G keep a)^2)=half^n*sumOver G.labels (fun g => (keep g)^2) at norm
  have ks (g : Word n) : (keep g)^2=(if anti t g then 0 else (f g)^2) := by unfold keep; split <;> grind only
  rw [norm,sumOverCongr _ ks] at val
  change sumOver T.reps (fun a => (F a+F (m a))^2)=_; grind only
noncomputable def codeAmplitude {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (z : TransposeOffset G) (p : Word n) (A : Basis n→ Fin 7→ ComplexScalar R) (a : Word n) :=
  amplitudeBlock half L p A a+amplitudeBlock half L p A (representative T (wordAdd a (wordAdd z.offset p)))
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem cosetAvg {n : Nat} (half : R) {G : MaximalFamily n} (z : TransposeOffset G)
    (p : Word n) (hp : oddWord p=true) (f : Word n→ R) :
    oddAverage half (fun q => if wordAdd p q∈G.labels then f q else 0)=
    2*half^n*sumOver G.labels (fun g => if anti (wordAdd z.offset p) g then 0 else f (wordAdd g p)) := by
  classical
  let h q := if oddWord q then f q else 0
  let F q := if wordAdd q p∈G.labels then h q else 0
  let W := words n
  have swap (q : Word n) : (if oddWord q then if wordAdd p q∈G.labels then f q else 0 else 0)=F q := by
    unfold F h; rw [wordAddComm q p]; cases oddWord q <;> by_cases g : wordAdd p q∈G.labels <;> simp [g]
  have filter (xs : List (Word n)) (v : Word n→ R) : sumOver (xs.filter oddWord) v=
      sumOver xs (fun i => if oddWord i then v i else 0) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.filter_cons]; cases e : oddWord a <;> simp [e,sumOver] at ih ⊢ <;> grind only
  unfold oddAverage oddWords; rw [filter,sumOverCongr _ swap]
  apply congrArg (fun y => (2*half^n)*y)
  rw [←AntiPairIncidence.sumShift p F]
  simp only [F,wordAddCancel,sumMembership]
  apply AnticommutingDefect.sumCongrMem; intro g hg
  have parity := HighestAnchorOddCoset.oddKernel z p g hp hg
  unfold h; cases a : oddWord (wordAdd g p) <;> cases b : anti (wordAdd z.offset p) g <;> simp [a,b] at parity ⊢
theorem physicalCodeParseval {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (T : Transversal G) (z : TransposeOffset G) (p : Word n) (op : oddWord p=true)
    (A : Basis n→ Fin 7→ ComplexScalar R) :
    sumOver T.reps (fun a => normSq (codeAmplitude half L T z p A a))=
      2*oddAverage half (fun q => if wordAdd p q∈G.labels then pairWeight A q 0 1 else 0) := by
  let V := source L p A
  let t := wordAdd z.offset p
  let m a := representative T (wordAdd a t)
  let U := amplitudeBlock half L p A
  let f (g : Word n) := (V g).re
  let j (g : Word n) := (V g).im
  let J := transform half G j
  let F := transform half G f
  have parts (a : Word n) : (U a).re=F a ∧ (U a).im=J a := by
    unfold U; rw [blockTransform]; exact transformParts half G V a
  have point (a : Word n) : normSq (codeAmplitude half L T z p A a)=(F a+F (m a))^2+(J a+J (m a))^2 := by
    change normSq (U a+U (m a))=_; unfold normSq
    rw [re_add,im_add,(parts a).1,(parts (m a)).1,(parts a).2,(parts (m a)).2]
  have rr := pairedIdentity half h2 T f t
  have ii := pairedIdentity half h2 T j t
  change sumOver T.reps (fun a => (F a+F (m a))^2)=_ at rr
  change sumOver T.reps (fun a => (J a+J (m a))^2)=_ at ii
  rw [sumOverCongr _ point,sumOverAdd,rr,ii,cosetAvg half z p op]
  let v (g : Word n) := if anti t g then 0 else (f g)^2
  let w (g : Word n) := if anti t g then 0 else (j g)^2
  have pt (g : Word n) : (if anti t g then (0:R) else pairWeight A (wordAdd g p) 0 1)=v g+w g := by
    unfold v w; cases anti t g <;> simp only [Bool.false_eq_true,ite_true,ite_false,Lean.Grind.Semiring.add_zero]
    rw [←sourceNorm L p A g]; rfl
  change 4*half^n*sumOver G.labels v+4*half^n*sumOver G.labels w=2*(2*half^n*sumOver G.labels _)
  rw [sumOverCongr _ pt,sumOverAdd]; grind only
end Order
section Lean.Grind.Field
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
theorem physicalHeavyCodes (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar F)
    (mu : Fin 7 → F) (orth : OrthonormalFrame A) (small : 63*(physicalPayment half h2 k A mu).kappaOne≤10) :
    ∃p∈oddWords (k+3),∃G : MaximalFamily (k+3),∃T : Transversal G,∃L : Lift G,∃z : TransposeOffset G,
      wordAdd z.offset p∉G.labels ∧ 4<3*sumOver T.reps (fun a => normSq (codeAmplitude half L T z p A a)) := by
  classical
  obtain ⟨p,hp,G,z,diff,_,_,mass⟩ := HighestAnchorOddCoset.physicalOddCoset half h2 k A mu orth small
  obtain ⟨T⟩ := transversalExists G
  obtain ⟨L⟩ := liftExists G
  refine ⟨p,hp,G,T,L,z,diff,?_⟩
  rw [physicalCodeParseval half h2 L T z p (List.mem_filter.mp hp).2 A]
  grind only
end Lean.Grind.Field
end RankSeven.HighestCodeParseval
end
section
namespace RankSeven.HighestCodeLocalization
open Lean.Grind Pauli ComplexScalar PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPairedCharacters StabilizerPopulationRounding SymmetricDefect HighestCodeParseval
open StabilizerOddSector (TransposeOffset)
open FiniteProjectionAngles SlaterUnionBound
open PauliPairContraction (normSum image)
open PhysicalPairedReduction (dagger)
open PhysicalCompressionEffect (OrthonormalFrame)
variable {R α : Type} [Lean.Grind.CommRing R]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def innerProduct (xs : List α) (x y : α→ ComplexScalar R) :=
  sumOver xs (fun j => ComplexScalar.star (x j)*y j)
private theorem mixedSquare (xs : List α) (x y : α→ ComplexScalar R) (u v : ComplexScalar R) :
    0≤ normSq u*normSum xs y+normSq v*normSum xs x-2*(ComplexScalar.star (ComplexScalar.star u*v)*innerProduct xs x y).re := by
  induction xs with
  | nil =>
    change 0≤ normSq u*0+normSq v*0-2*(ComplexScalar.star (ComplexScalar.star u*v)*0).re
    simp only [Lean.Grind.Semiring.mul_zero,re_zero]; grind only
  | cons i is ih =>
    change 0≤ normSq u*(normSq (y i)+normSum is y)+normSq v*(normSq (x i)+normSum is x)-
      2*(ComplexScalar.star (ComplexScalar.star u*v)*(ComplexScalar.star (x i)*y i+innerProduct is x y)).re
    have pos := normSq_nonnegative (u*y i-v*x i)
    simp only [normSq,re_mul,im_mul,re_sub,im_sub,re_star,im_star,re_add,im_add] at ih pos ⊢
    grind only
theorem innerBound (xs : List α) (x y : α→ ComplexScalar R) :
    normSq (innerProduct xs x y)≤ normSum xs x*normSum xs y := by
  induction xs with
  | nil => change normSq (0:ComplexScalar R)≤0*0; simp [normSq,re_zero,im_zero]; grind only
  | cons i is ih =>
    have e := mixedSquare is x y (x i) (y i)
    change normSq (ComplexScalar.star (x i)*y i+innerProduct is x y)≤(normSq (x i)+normSum is x)*(normSq (y i)+normSum is y)
    simp only [normSq,re_add,im_add,re_star,im_star,re_mul,im_mul] at ih e ⊢
    grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem projectedInner (xs : List α) (Q : Mx α R) (q : Projection xs Q) (x y : α→ ComplexScalar R) :
    innerProduct xs (image xs Q x) (image xs Q y)=innerProduct xs x (image xs Q y) := by
  let X (i : α) (_ : Unit) := x i
  let Y (i : α) (_ : Unit) := y i
  change matMul xs (dagger (matMul xs Q X)) (matMul xs Q Y) () ()=matMul xs (dagger X) (matMul xs Q Y) () ()
  rw [PhysicalPairedReduction.daggerProduct,q.herm,matMulAssoc,←matMulAssoc xs xs Q Q Y,q.square]
theorem projectedBound (xs : List α) (Q : Mx α R) (q : Projection xs Q) (x y : α→ ComplexScalar R) :
    normSq (innerProduct xs x (image xs Q y))≤ energy xs Q x*energy xs Q y := by
  rw [←projectedInner xs Q q,energyNorm xs Q q,energyNorm xs Q q]
  exact innerBound _ _ _
private theorem chooseMaximum (xs : List α) (f : α→ R) (ne : xs≠[]) : ∃a∈xs,∀i∈xs,f i≤ f a := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases empty : xs=[]
    · subst xs; exact ⟨a,by simp,fun i hi => (List.mem_singleton.mp hi) ▸ Std.le_refl _⟩
    · obtain ⟨b,hb,ub⟩ := ih empty
      by_cases ok : f a≤ f b
      · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
        intro i hi; rcases List.mem_cons.mp hi with rfl|hi; exact ok; exact ub i hi
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro i hi; rcases List.mem_cons.mp hi with rfl|hi; exact Std.le_refl _
        have e := ub i hi; grind only
private theorem sumLE (xs : List α) (f g : α→ R) (h : ∀i∈xs,f i≤ g i) :
    sumOver xs f≤ sumOver xs g := by
  have s := Compression.sumOverNonnegative xs (fun i => g i-f i) (fun i hi => by have := h i hi; grind only)
  rw [Compression.sumOverSub] at s; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem twoAtoms [DecidableEq α] (xs : List α) (nd : xs.Nodup) (a b : α)
    (ha : a∈xs) (hb : b∈xs) (ne : a≠b) (f : α→ R) :
    sumOver xs (fun i => if i=a ∨ i=b then f i else 0)=f a+f b := by
  have pt (i : α) : (if i=a ∨ i=b then f i else 0)=(if a=i then f i else 0)+(if b=i then f i else 0) := by
    grind only
  rw [sumOverCongr _ pt,sumOverAdd,ExteriorPauliBase.sumOnIndex xs a f nd ha,ExteriorPauliBase.sumOnIndex xs b f nd hb]
theorem pairedPeak (xs : List α) (nd : xs.Nodup) (m : α→α)
    (member : ∀i∈xs,m i∈xs) (inv : ∀i∈xs,m (m i)=i) (apart : ∀i∈xs,i≠m i)
    (b C : α→ R) (stable : ∀i∈xs,b (m i)=b i ∧ C (m i)=C i)
    (nn : ∀i∈xs,0≤ b i) (bound : ∀i∈xs,C i≤(b i)^2)
    (total : sumOver xs b=2) (heavy : 4<3*sumOver xs C) :
    ∃a∈xs,39<50*b a ∧ 9<16*C a ∧ b a≤1 ∧
    sumOver xs C-2*C a≤2*(1-b a)^2 := by
  classical
  obtain ⟨a,ha,top⟩ := chooseMaximum xs b (by intro e; rw [e] at total; change (0:R)=2 at total; grind only)
  let cut (i : α) := i=a ∨ i=m a
  let rest (f : α→ R) (i : α) := if cut i then 0 else f i
  have restTotal (f : α→ R) : sumOver xs (rest f)=sumOver xs f-f a-f (m a) := by
    let part i := if cut i then f i else 0
    have eq (i : α) : f i=part i+rest f i := by unfold part rest; split <;> grind only
    have s : sumOver xs f=sumOver xs part+sumOver xs (rest f) := by rw [←sumOverAdd]; exact sumOverCongr _ eq
    have atom := twoAtoms xs nd a (m a) ha (member a ha) (apart a ha) f
    change sumOver xs part=_ at atom; grind only
  have bs := restTotal b
  have cs := restTotal C
  rw [total,(stable a ha).1] at bs
  rw [(stable a ha).2] at cs
  have r0 (i : α) (hi : i∈xs) : 0≤ rest b i := by unfold rest; split; exact Std.le_refl _; exact nn i hi
  have all0 := Compression.sumOverNonnegative xs _ r0
  have restStable (i : α) (hi : i∈xs) : rest b (m i)=rest b i := by
    have cutEq : cut (m i) ↔ cut i := by
      change m i=a ∨ m i=m a ↔ i=a ∨ i=m a
      constructor
      · rintro (e|e)
        · exact Or.inr ((inv i hi) ▸ congrArg m e)
        · exact Or.inl (by simpa only [inv i hi,inv a ha] using congrArg m e)
      · rintro (e|e)
        · exact Or.inr (congrArg m e)
        · exact Or.inl (by rw [e,inv a ha])
    by_cases e : cut i
    · simp only [rest,e,cutEq.mpr e,ite_true]
    · have ncut : ¬cut (m i) := fun h => e (cutEq.mp h)
      simp only [rest,e,ncut,ite_false,(stable i hi).1]
  have r1 (i : α) (hi : i∈xs) : rest b i≤1-b a := by
    have k := twoAtoms xs nd i (m i) hi (member i hi) (apart i hi) (rest b)
    have l := sumLE xs (fun j => if j=i ∨ j=m i then rest b j else 0) (rest b) (fun j hj => by split; exact Std.le_refl _; exact r0 j hj)
    rw [k,restStable i hi] at l; grind only
  have cap := sumLE xs (rest C) (fun i => (1-b a)*rest b i) (by
    intro i hi
    have mul := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (r1 i hi) (r0 i hi)
    have bb := bound i hi
    unfold rest at mul ⊢; split <;> grind only)
  rw [←sumOverMulLeft,cs,bs] at cap
  have mx := sumLE xs C (fun i => b a*b i) (by
    intro i hi; have e := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (top i hi) (nn i hi); have := bound i hi; grind only)
  rw [←sumOverMulLeft,total] at mx
  have base := bound a ha
  have pos : 39<50*b a := by
    by_cases h : 39<50*b a
    · exact h
    · have p := Lean.Grind.OrderedRing.mul_nonneg (show 0≤39-50*b a by grind only) (show 0≤50*b a-11 by grind only)
      grind only
  have p := Lean.Grind.OrderedRing.mul_nonneg (show 0≤4*b a-3 by grind only) (show 0≤5-4*b a by grind only)
  exact ⟨a,ha,pos,by grind only,by grind only,by grind only⟩
noncomputable def mate {n : Nat} {G : MaximalFamily n} (T : Transversal G) (z : TransposeOffset G) (p a : Word n) :=
  representative T (wordAdd a (wordAdd z.offset p))
noncomputable def codePopulation {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (z : TransposeOffset G) (p : Word n) (A : Basis n→ Fin 7→ ComplexScalar R) (a : Word n) :=
  let v := act p (fun i => A i 0)
  let y i := ComplexScalar.star (A i 1)
  let f i := half*(pop half L i v+pop half L i y)
  f a+f (mate T z p a)
theorem codeBound {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (T : Transversal G) (z : TransposeOffset G) (p : Word n) (diff : wordAdd z.offset p∉G.labels)
    (A : Basis n→ Fin 7→ ComplexScalar R) (a : Word n) (ha : a∈T.reps) :
    normSq (codeAmplitude half L T z p A a)≤(codePopulation half L T z p A a)^2 := by
  let b := mate T z p a
  let xs := qubitIndices n
  let v := act p (fun i => A i 0)
  let y i := ComplexScalar.star (A i 1)
  let Q := PhysicalProjectionAngles.code half L a b
  have apart : ¬equiv G a b := fun e => mateDifferent T _ diff a (T.separated a ha b (represents T _).1 e)
  have q := PhysicalProjectionAngles.codeProjection (R:=R) half h2 L a b apart
  have cv : codeAmplitude half L T z p A a=innerProduct xs y (image xs Q v) := by
    change amplitudeBlock half L p A a+amplitudeBlock half L p A b=_
    unfold amplitudeBlock innerProduct image Q PhysicalProjectionAngles.code addM y
    simp only [ComplexScalar.star_star,Lean.Grind.Semiring.right_distrib,sumOverAdd,Lean.Grind.Semiring.left_distrib]
    rfl
  have bound := projectedBound xs Q q y v
  rw [←cv] at bound
  let Y := pop half L a y+pop half L b y
  let V := pop half L a v+pop half L b v
  have eqY : energy xs Q y=Y := energyAdd _ _ _ _
  have eqV : energy xs Q v=V := energyAdd _ _ _ _
  have point : 2*codePopulation half L T z p A a=V+Y := by
    unfold codePopulation V Y; change 2*(half*(_+_)+half*(_+_))=_; grind only
  rw [eqY,eqV] at bound
  have scalar (u v c : R) (hc : 2*c=u+v) : v*u≤ c^2 := by
    have sq := squareNonnegative (u-v)
    have eq := congrArg (fun x : R => x^2) hc
    change (2*c)^2=(u+v)^2 at eq
    simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul] at sq eq ⊢
    grind only
  exact Std.le_trans bound (scalar V Y _ point)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem columnUnit {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (i : Fin 7) :
    normSum (qubitIndices n) (fun j => A j i)=1 := by
  have eq := congrArg ComplexScalar.re (orth i i)
  have reSum {β : Type} (ys : List β) (f : β→ ComplexScalar R) : (sumOver ys f).re=sumOver ys (fun j => (f j).re) := by
    induction ys with | nil => rfl | cons j ys ih => change (f j+sumOver ys f).re=_; rw [re_add,ih]; rfl
  unfold normSum; simpa only [reSum,ite_true,re_one,re_star_mul_self] using eq
theorem populationTotal {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (T : Transversal G) (z : TransposeOffset G) (p : Word n) (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) :
    sumOver T.reps (codePopulation half L T z p A)=2 := by
  let v := act p (fun i => A i 0)
  let y i := ComplexScalar.star (A i 1)
  let f i := half*(pop half L i v+pop half L i y)
  have move : sumOver T.reps (fun a => f (mate T z p a))=sumOver T.reps f := by
    rw [←CharacterFourOrbits.lineSum T,←CharacterFourOrbits.lineSum T f]
    exact CharacterFourOrbits.translationSum T _ (fun i => f i.val)
  have vnorm : normSum (qubitIndices n) v=1 := (PauliPairContraction.wordIsometry p _).trans (columnUnit A orth 0)
  have ynorm : normSum (qubitIndices n) y=1 := by
    unfold normSum y; simp only [normSq_star]; exact columnUnit A orth 1
  have total : sumOver T.reps f=1 := by
    unfold f; rw [←sumOverMulLeft,sumOverAdd,popTotal half h2 L T,popTotal half h2 L T,vnorm,ynorm]; grind only
  change sumOver T.reps (fun a => f a+f (mate T z p a))=2
  rw [sumOverAdd,move,total]; grind only
section Lean.Grind.Field
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
theorem physicalPeak (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar F)
    (mu : Fin 7→ F) (orth : OrthonormalFrame A) (small : 63*(WeightedProbeShift.physicalPayment half h2 k A mu).kappaOne≤10) :
    ∃p∈MixedDefect.oddWords (k+3),∃G : MaximalFamily (k+3),∃T : Transversal G,∃L : Lift G,∃z : TransposeOffset G,
      wordAdd z.offset p∉G.labels ∧ ∃a∈T.reps,
      let b := codePopulation half L T z p A a
      let C i := normSq (codeAmplitude half L T z p A i)
      39<50*b ∧ 9<16*C a ∧ b≤1 ∧ sumOver T.reps C-2*C a≤2*(1-b)^2 := by
  obtain ⟨p,hp,G,T,L,z,diff,mass⟩ := physicalHeavyCodes half h2 k A mu orth small
  refine ⟨p,hp,G,T,L,z,diff,?_⟩
  let t := wordAdd z.offset p
  let m := mate T z p
  have inv (i : Word (k+3)) (hi : i∈T.reps) : m (m i)=i := StabilizerSmallCodes.mateInvol T t i hi
  apply pairedPeak T.reps T.nodup m (fun i _ => (represents T _).1) inv (fun i _ => mateDifferent T t diff i)
  · intro i hi
    have e := inv i hi
    constructor
    · unfold codePopulation; change _+(_*(_+_))=_+(_*(_+_))
      change half*(_+_)+half*(pop half L (m (m i)) _+pop half L (m (m i)) _)=_; rw [e]; grind only
    · unfold codeAmplitude
      change normSq (amplitudeBlock half L p A (m i)+amplitudeBlock half L p A (m (m i)))=_
      rw [e];apply congrArg normSq
      change amplitudeBlock half L p A (m i)+amplitudeBlock half L p A i=amplitudeBlock half L p A i+amplitudeBlock half L p A (m i)
      grind only
  · intro i _
    have h0 : 0≤ half := by have one : (0:F)<1 := Lean.Grind.OrderedRing.zero_lt_one; grind only
    let term (j : Word (k+3)) := half*(pop half L j (act p fun x => A x 0)+pop half L j (fun x => ComplexScalar.star (A x 1)))
    have nn (j : Word (k+3)) : 0≤ term j := by
      have u := popNonnegative half h2 L j (act p fun x => A x 0)
      have v := popNonnegative half h2 L j (fun x => ComplexScalar.star (A x 1))
      exact Lean.Grind.OrderedRing.mul_nonneg h0 (by grind only)
    change 0≤ term i+term (m i)
    have := nn i; have := nn (m i); grind only
  · exact codeBound half h2 L T z p diff A
  · exact populationTotal half h2 L T z p A orth
  · exact mass
end Lean.Grind.Field
end RankSeven.HighestCodeLocalization
end
section
namespace RankSeven.HighestAnchorMoments
open Lean.Grind Pauli ComplexScalar SymmetricDefect
variable {R α : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem squareRootOrder (x y : R) (hy : 0≤ y) (s : x^2≤ y^2) : x≤ y := by
  by_cases h : x≤ y
  · exact h
  · have mul := Lean.Grind.OrderedRing.mul_pos (show 0< x-y by grind only) (show 0< x+y by grind only)
    grind only
theorem fourthDeviation (a z : ComplexScalar R) (b e : R) (bn : 0≤ b) (en : 0≤ e)
    (ac : normSq a≤ b^2) (zc : normSq z≤ e^2) :
    (normSq (a+z))^2≤(normSq a)^2+4*normSq a*(ComplexScalar.star a*z).re+(6*normSq a+4*b*e+e^2)*normSq z := by
  let C := normSq a
  let t := normSq z
  let s := (ComplexScalar.star a*z).re
  have sn : s^2≤ C*t := by
    have n := normSq_mul (ComplexScalar.star a) z
    rw [normSq_star] at n
    change (ComplexScalar.star a*z).re^2+(ComplexScalar.star a*z).im^2=C*t at n
    have pos := squareNonnegative (ComplexScalar.star a*z).im
    change (ComplexScalar.star a*z).re^2≤ C*t; grind only
  have d : C*t≤ b^2*e^2 := Std.le_trans (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right ac (normSq_nonnegative z))
    (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left zc (squareNonnegative b))
  have sb := squareRootOrder s (b*e) (Lean.Grind.OrderedRing.mul_nonneg bn en)
    (show s^2≤(b*e)^2 by
      have eq : b^2*e^2=(b*e)^2 := by grind only
      rw [←eq]; exact Std.le_trans sn d)
  have ee := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right zc (normSq_nonnegative z)
  have se := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right sb (normSq_nonnegative z)
  have add : normSq (a+z)=C+t+2*s := by simp only [C,t,s,normSq,re_add,im_add,re_mul,re_star,im_star]; grind only
  change normSq (a+z)^2≤ C^2+4*C*s+(6*C+4*b*e+e^2)*t
  change t*t≤ e^2*t at ee
  change s*t≤ b*e*t at se
  rw [add]; grind only
theorem averagedFourth (xs : List α) (h : R) (hn : 0≤ h) (unit : h*sumOver xs (fun _ => (1:R))=1)
    (a : ComplexScalar R) (r : α→ ComplexScalar R) (b e : R) (bn : 0≤ b) (en : 0≤ e)
    (ac : normSq a≤ b^2) (rc : ∀i∈xs,normSq (r i)≤ e^2)
    (center : sumOver xs (fun i => (ComplexScalar.star a*r i).re)=0) :
    h*sumOver xs (fun i => (normSq (a+r i))^2)≤
      (normSq a)^2+(6*normSq a+4*b*e+e^2)*(h*sumOver xs (fun i => normSq (r i))) := by
  let C := normSq a
  let M := 6*C+4*b*e+e^2
  let u (i : α) := normSq (a+r i)^2
  let v (i : α) := C^2*(1:R)+4*C*(ComplexScalar.star a*r i).re+M*normSq (r i)
  have pt (i : α) (hi : i∈xs) : u i≤ v i := by
    unfold u v; rw [Lean.Grind.Semiring.mul_one]; exact fourthDeviation a (r i) b e bn en ac (rc i hi)
  have sum := Compression.sumOverNonnegative xs (fun i => v i-u i) (fun i hi => by have := pt i hi; grind only)
  rw [Compression.sumOverSub] at sum
  have price := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (show sumOver xs u≤ sumOver xs v by grind only) hn
  unfold v at price
  rw [sumOverAdd,sumOverAdd,←sumOverMulLeft,←sumOverMulLeft,←sumOverMulLeft,center] at price
  have cnt := congrArg (fun x : R => C^2*x) unit
  change h*sumOver xs u≤ C^2+M*(h*sumOver xs (fun i => normSq (r i)))
  grind only
theorem fourthMomentDeficit (b C rho kappa : R) (bLarge : 3≤4*b) (bUnit : b≤1)
    (cLarge : 9≤16*C) (cBound : C≤ b^2) (resid : rho-C≤(1-b)^2)
    (rv : 0≤ rho-C)
    (mom : 1-kappa≤ C^2+(6*C+4*b*(1-b)+(1-b)^2)*(rho-C)+4*b*(1-b)*(1-rho)) :
    4*b^2*(1-b)*(3*b-2)≤ kappa := by
  let e := 1-b
  have ee : 0≤ e := by unfold e; grind only
  have bb : 0≤ b := by grind only
  have sq := squareNonnegative b
  have q := squareNonnegative e
  have bend := Lean.Grind.OrderedRing.mul_nonneg (show 0≤4*b-3 by grind only) (show 0≤4*b-1 by grind only)
  have ce : 0≤ b^2+C-4*b*e := by unfold e; grind only
  have co := Lean.Grind.OrderedRing.mul_nonneg (show 0≤ b^2-C by grind only) ce
  have grow := Lean.Grind.OrderedRing.mul_nonneg (show 0≤ b^2-C by grind only) rv
  have re := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left resid (show 0≤6*b^2+(1-b)^2 by have := squareNonnegative (1-b); grind only)
  unfold e at co
  grind only
theorem smallDeficit (b kappa : R) (bLarge : 39≤50*b) (bUnit : b≤1) (small : 63*kappa≤10)
    (fourth : 4*b^2*(1-b)*(3*b-2)≤ kappa) :
    947<1000*b ∧ 65*(1-b)-35*(1-b)^2≤21*kappa := by
  have b0 : 0≤ b := by grind only
  have sq := squareNonnegative b
  have near : 947<1000*b := by
    by_cases done : 947<1000*b
    · exact done
    · have pe := Lean.Grind.OrderedRing.mul_nonneg (show 0≤50*b-39 by grind only) (show 0≤947-1000*b by grind only)
      have s := Lean.Grind.OrderedRing.mul_nonneg pe (show 0≤3000000*b^2+181000*b+96607 by grind only)
      have id : (50*b-39)*(947-1000*b)*(3000000*b^2+181000*b+96607) =
          12500000000*(4*b^2*(1-b)*(3*b-2))-3567986331+1657141450*b := by grind only
      rw [id] at s; grind only
  let t := 1000*b-947
  have tn : 0≤ t := by unfold t; grind only
  have t2 := squareNonnegative t
  have t3 := Lean.Grind.OrderedRing.mul_nonneg tn t2
  have low : 65-35*(1-b)≤84*b^2*(3*b-2) := by
    have eq : 250000000*(84*b^2*(3*b-2)-(65-35*(1-b))) =
        63*(t*t^2)+136983*t^2+81198901*t+52293749 := by unfold t; grind only
    grind only
  have scale := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right low (show 0≤1-b by grind only)
  exact ⟨near,by grind only⟩
open HighestCodeLocalization FiniteProjectionAngles SlaterUnionBound
open PauliPairContraction (image normSum)
open PhysicalPairedReduction (dagger)
theorem projectionMismatch [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs)
    (Q : Mx α R) (q : Projection xs Q) (x y : α→ ComplexScalar R)
    (ux : normSum xs x=1) (uy : normSum xs y=1) :
    normSq (innerProduct xs x y)≤1-(energy xs Q x-energy xs Q y)^2 := by
  let S := FiniteProjectionAngles.compl Q
  let a := innerProduct xs x (image xs Q y)
  let b := innerProduct xs x (image xs S y)
  let U := energy xs Q x
  let V := energy xs Q y
  have qS := complement xs nd full Q q
  have cs : normSq a≤ U*V := projectedBound xs Q q x y
  have ds : normSq b≤(1-U)*(1-V) := by
    have bound := projectedBound xs S qS x y
    have energyS (w : α→ ComplexScalar R) : energy xs S w=normSum xs w-energy xs Q w := by
      unfold S FiniteProjectionAngles.compl; rw [energySub,energyIdentity xs nd full]
    rw [energyS,energyS,ux,uy] at bound; exact bound
  have eq : innerProduct xs x y=a+b := by
    let X (i : α) (_ : Unit) := x i
    let Y (i : α) (_ : Unit) := y i
    change matMul xs (dagger X) Y () ()=_+matMul xs (dagger X) (matMul xs (FiniteProjectionAngles.compl Q) Y) () ()
    unfold FiniteProjectionAngles.compl; rw [subLeft,idLeft xs nd full,subRight]
    change matMul xs (dagger X) Y () ()=a+(matMul xs (dagger X) Y () ()-a); grind only
  have c0 (w : α→ ComplexScalar R) : 0≤ energy xs Q w := by
    rw [energyNorm xs Q q]; exact Compression.sumOverNonnegative _ _ (fun i _ => normSq_nonnegative _)
  have ub (w : α→ ComplexScalar R) : energy xs Q w≤ normSum xs w := by
    rw [energyNorm xs Q q]; exact contract xs nd full Q q w
  have un : 0≤ U := c0 x
  have vn : 0≤ V := c0 y
  have uu : U≤1 := (ux ▸ ub x)
  have vv : V≤1 := (uy ▸ ub y)
  let m := (ComplexScalar.star a*b).re
  have ms : m^2≤ normSq a*normSq b := by
    have s := normSq_mul (ComplexScalar.star a) b; rw [normSq_star] at s
    change m^2+(ComplexScalar.star a*b).im^2=_ at s; have pos := squareNonnegative (ComplexScalar.star a*b).im; grind only
  have big := Std.le_trans (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right cs (normSq_nonnegative b))
    (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left ds (Lean.Grind.OrderedRing.mul_nonneg un vn))
  let l := U*(1-U)
  let r := V*(1-V)
  have ln : 0≤ l := Lean.Grind.OrderedRing.mul_nonneg un (by grind only)
  have rn : 0≤ r := Lean.Grind.OrderedRing.mul_nonneg vn (by grind only)
  have sq := squareNonnegative (l-r)
  have prod : U*V*((1-U)*(1-V))=l*r := by unfold l r; grind only
  rw [prod] at big
  have proj := squareRootOrder (2*m) (l+r) (by grind only) (by grind only)
  have e : normSq (a+b)=normSq a+normSq b+2*m := by unfold m normSq; simp only [re_add,im_add,re_mul,re_star,im_star]; grind only
  rw [eq,e]; change normSq a+normSq b+2*m≤1-(U-V)^2
  unfold l r at proj; grind only
end RankSeven.HighestAnchorMoments
end
section
namespace RankSeven.HighestCodeTransport
open Lean.Grind Pauli ComplexScalar PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPairedCharacters StabilizerPopulationRounding SymmetricDefect HighestCodeParseval
open StabilizerOddSector HighestCodeLocalization FiniteProjectionAngles SlaterUnionBound
open CharacterFourOrbits
open PauliPairContraction (normSum image)
open PhysicalCompressionEffect (OrthonormalFrame)
open PhysicalProjectionAngles (lineProjection)
variable {R α : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
theorem actPopulation {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (p a : Word n) (x : Basis n→ ComplexScalar R) :
    pop half L a (act p x)=pop half L (wordAdd a p) x := by
  let amb := qubitIndices n
  let B := block half L
  let W := wordEntry (imaginaryUnit (R:=R)) p
  have exchanged := wordBlock half L p (wordAdd a p)
  rw [wordAddCancel] at exchanged
  change matMul amb W (B (wordAdd a p))=matMul amb (B a) W at exchanged
  have move : image amb (B a) (act p x)=image amb W (image amb (B (wordAdd a p)) x) := by
    change image amb (B a) (image amb W x)=_; rw [imageComp,←exchanged,←imageComp]
  unfold pop; rw [energyNorm _ _ (lineProjection half h2 L a),energyNorm _ _ (lineProjection half h2 L _)]
  change normSum amb (image amb (B a) (act p x))=_
  rw [move]; exact PauliPairContraction.wordIsometry p _
theorem starPopulation {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (z : TransposeOffset G) (a : Word n) (x : Basis n→ ComplexScalar R) :
    pop half L a (fun i => ComplexScalar.star (x i))=pop half L (wordAdd a z.offset) x := by
  have e := PhysicalProjectionAngles.lineTransport half h2 L z (unitWord n) a x
  have id : PhysicalProjectionAngles.test (unitWord n) x=fun i => ComplexScalar.star (x i) := by funext i; unfold PhysicalProjectionAngles.test; rw [actIdentity]
  simpa only [id,wordAddZero] using e
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem classPopulation {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (x : Basis n→ ComplexScalar R)
    {a b : Word n} (eq : equiv G a b) : pop half L a x=pop half L b x := by
  have m : block half L a=block half L b := by funext i j; unfold block; rw [sameCoset (R:=R) L a b eq]
  unfold pop; rw [m]
private theorem cancel {n : Nat} (a b c : Word n) : wordAdd (wordAdd a c) (wordAdd b c)=wordAdd a b := by
  rw [wordAddComm b c,←wordAddAssoc,wordAddCancel]
private theorem translate {n : Nat} {G : MaximalFamily n} {a b : Word n} (eq : equiv G a b) (p : Word n) :
    equiv G (wordAdd a p) (wordAdd b p) := by unfold equiv; rw [cancel]; exact eq
theorem physicalCodePopulation {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (T : Transversal G) (z : TransposeOffset G) (p : Word n) (A : Basis n→ Fin 7→ ComplexScalar R) (a : Word n) :
    let c := wordAdd a p
    let d := wordAdd a z.offset
    let Q := PhysicalProjectionAngles.code half L c d
    2*codePopulation half L T z p A a=
      energy (qubitIndices n) Q (fun i => A i 0)+energy (qubitIndices n) Q (fun i => A i 1) := by
  let m := mate T z p a
  let x i := A i 0
  let y i := A i 1
  have cm : equiv G m (wordAdd a (wordAdd z.offset p)) := StabilizerCosetTransform.symm (represents T _).2
  have shuffle (a b c : Word n) : wordAdd (wordAdd a (wordAdd b c)) c=wordAdd a b := by rw [←wordAddAssoc,wordAddCancel]
  have qx := translate cm p
  have qy := translate cm z.offset
  rw [shuffle] at qx
  rw [wordAddComm z.offset p,shuffle] at qy
  have ux := classPopulation half L x qx
  have uy := classPopulation half L y qy
  change 2*(half*(pop half L a (act p x)+pop half L a (fun i => ComplexScalar.star (y i)))+
    half*(pop half L m (act p x)+pop half L m (fun i => ComplexScalar.star (y i))))=
    energy _ (PhysicalProjectionAngles.code half L _ _) x+energy _ (PhysicalProjectionAngles.code half L _ _) y
  unfold PhysicalProjectionAngles.code; rw [energyAdd,energyAdd]
  simp only [actPopulation half h2,starPopulation half h2 L z,ux,uy]
  change 2*(half*(pop half L (wordAdd a p) x+pop half L (wordAdd a z.offset) y)+half*(pop half L (wordAdd a z.offset) x+pop half L (wordAdd a p) y))=
    (pop half L _ x+pop half L _ x)+(pop half L _ y+pop half L _ y)
  grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem transitionWeight {n : Nat} {G : MaximalFamily n} (L : Lift G)
    (q : Word n) (A : Basis n→ Fin 7→ ComplexScalar R) :
    normSq (innerProduct (qubitIndices n) (fun i => ComplexScalar.star (A i 1)) (act q (fun i => A i 0)))=JointProbePayment.pairWeight A q 0 1 := by
  have e := sourceNorm L q A (unitWord n)
  rw [wordAddComm,wordAddZero] at e
  simpa only [innerProduct,source,L.identity,phase,Bool.false_eq_true,ite_false,Lean.Grind.Semiring.one_mul,actIdentity,ComplexScalar.star_star] using e
private theorem subsetMass {α : Type} (xs ys : List α) (xn : xs.Nodup) (yn : ys.Nodup) (full : ∀i,i∈xs) (f : α→ R) (nn : ∀i,0≤ f i) :
    sumOver ys f≤ sumOver xs f := by
  classical
  have price (i : α) : sumOver ys (fun j => if i=j then f j else 0)≤ f i := by
    by_cases mem : i∈ys
    · rw [ExteriorPauliBase.sumOnIndex ys i f yn mem]; exact Std.le_refl _
    · have e (j : α) (hj : j∈ys) : (if i=j then f j else 0)=0 := by
        have d : i≠j := fun eq => mem (eq ▸ hj); simp [d]
      rw [AnticommutingDefect.sumCongrMem ys _ _ e]
      have zero (cs : List α) : sumOver cs (fun _ => (0:R))=0 := by
        induction cs with | nil => rfl | cons j cs ih => change 0+sumOver cs _=0; rw [ih]; grind only
      rw [zero]; exact nn i
  have s := Compression.sumOverNonnegative xs (fun i => f i-sumOver ys (fun j => if i=j then f j else 0)) (fun i _ => by have := price i; grind only)
  rw [Compression.sumOverSub,sumOverSwap] at s
  have sum (j : α) : sumOver xs (fun i => if i=j then f j else 0)=f j := by
    have e (i : α) : (if i=j then f j else 0)=(if j=i then f i else 0) := by
      by_cases h : i=j
      · subst i; simp
      · simp [h,Ne.symm h]
    rw [sumOverCongr _ e,ExteriorPauliBase.sumOnIndex xs j f xn (full j)]
  rw [sumOverCongr ys sum] at s; grind only
theorem outsideCodeEnergy {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (T : Transversal G) (z : TransposeOffset G) (p q : Word n) (oq : MixedDefect.oddWord q=true)
    (dif : wordAdd z.offset p∉G.labels) (off : wordAdd p q∉G.labels)
    (a : Word n) (ha : a∈T.reps) (x : Basis n→ ComplexScalar R) (ux : normSum (qubitIndices n) x=1) :
    let Q := PhysicalProjectionAngles.code half L a (mate T z p a)
    energy (qubitIndices n) Q (act q x)+energy (qubitIndices n) Q (act p x)≤1 := by
  let delta := wordAdd p q
  let t := wordAdd z.offset p
  have dt : wordAdd delta t∉G.labels := by
    have id : wordAdd delta t=wordAdd z.offset q := by
      unfold delta t; rw [wordAddComm p q,cancel,wordAddComm]
    rw [id]; intro h; have v := HighestAnchorOddCoset.evenCoset half h2 z q h
    rw [oq] at v; contradiction
  let H := characterAction T delta t off dif dt
  let i : Line T := ⟨a,ha⟩
  let f (j : Line T) := pop half L j.val (act p x)
  have mass := subsetMass T.reps.attach (orbit H i) (linesNodup T) (orbitNodup H i) (List.mem_attach _)
    f (fun j => popNonnegative half h2 L j.val (act p x))
  have total : sumOver T.reps.attach f=1 :=
    (lineSum T _).trans ((popTotal half h2 L T _).trans ((PauliPairContraction.wordIsometry p x).trans ux))
  rw [total] at mass
  have move (j : Line T) : f (shift T delta j)=pop half L j.val (act q x) := by
    change pop half L (representative T (wordAdd j.val delta)) (act p x)=_
    rw [←classPopulation half L (act p x) (represents T _).2,actPopulation half h2,actPopulation half h2]
    have id : wordAdd (wordAdd j.val delta) p=wordAdd j.val q := by
      unfold delta; rw [wordAddComm p q,←wordAddAssoc,wordAddCancel]
    rw [id]
  change f i+(f (shift T delta i)+(f (shift T t i)+(f (shift T delta (shift T t i))+0)))≤1 at mass
  rw [move,move] at mass
  change pop half L a (act p x)+(pop half L a (act q x)+(pop half L (mate T z p a) (act p x)+(pop half L (mate T z p a) (act q x)+0)))≤1 at mass
  dsimp only; unfold PhysicalProjectionAngles.code; rw [energyAdd,energyAdd]
  change (pop half L a _+pop half L (mate T z p a) _)+(pop half L a _+pop half L (mate T z p a) _)≤1
  grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem unitColumn {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (i : Fin 7) :
    normSum (qubitIndices n) (fun j => A j i)=1 := by
  have eq := congrArg ComplexScalar.re (orth i i)
  have reSum {β : Type} (ys : List β) (f : β→ ComplexScalar R) : (sumOver ys f).re=sumOver ys (fun j => (f j).re) := by
    induction ys with | nil => rfl | cons j ys ih => change (f j+sumOver ys f).re=_; rw [re_add,ih]; rfl
  unfold normSum; simpa only [reSum,ite_true,re_one,re_star_mul_self] using eq
theorem outsidePoint {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (T : Transversal G) (z : TransposeOffset G) (p q : Word n) (oq : MixedDefect.oddWord q=true)
    (dif : wordAdd z.offset p∉G.labels) (off : wordAdd p q∉G.labels) (a : Word n) (ha : a∈T.reps)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (large : 1≤2*codePopulation half L T z p A a) :
    let b := codePopulation half L T z p A a
    JointProbePayment.pairWeight A q 0 1≤4*b*(1-b) := by
  let x i := A i 0
  let y i := ComplexScalar.star (A i 1)
  let m := mate T z p a
  let Q := PhysicalProjectionAngles.code half L a m
  let E (v : Basis n→ ComplexScalar R) := energy (qubitIndices n) Q v
  let b := codePopulation half L T z p A a
  have qproj := PhysicalProjectionAngles.codeProjection (R:=R) half h2 L a m
    (fun e => mateDifferent T _ dif a (T.separated a ha m (represents T _).1 e))
  have yu : normSum (qubitIndices n) y=1 := by unfold normSum y; simp only [normSq_star]; exact unitColumn A orth 1
  have xu := unitColumn A orth 0
  have u := HighestAnchorMoments.projectionMismatch (qubitIndices n) (HyperplaneIncidence.normalsNodup n)
    qubitIndicesComplete Q qproj y (act q x) yu ((PauliPairContraction.wordIsometry q x).trans xu)
  rw [transitionWeight L q A] at u
  have e := outsideCodeEnergy half h2 L T z p q oq dif off a ha x xu
  change E (act q x)+E (act p x)≤1 at e
  change JointProbePayment.pairWeight A q 0 1≤1-(E y-E (act q x))^2 at u
  have add : 2*b=E y+E (act p x) := by
    unfold E Q PhysicalProjectionAngles.code; rw [energyAdd,energyAdd]
    change 2*(half*(pop half L a (act p x)+pop half L a y)+half*(pop half L m (act p x)+pop half L m y))=
      (pop half L a y+pop half L m y)+(pop half L a (act p x)+pop half L m (act p x))
    grind only
  change 1≤2*b at large
  have v := Lean.Grind.OrderedRing.mul_nonneg (show 0≤(E y-E (act q x))-(2*b-1) by grind only)
    (show 0≤(E y-E (act q x))+(2*b-1) by grind only)
  change JointProbePayment.pairWeight A q 0 1≤4*b*(1-b)
  grind only
end RankSeven.HighestCodeTransport
end

section
namespace RankSeven.HighestCosetFourier
open Lean.Grind Pauli ComplexScalar PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPairedCharacters StabilizerPopulationRounding SymmetricDefect HighestCodeParseval
open StabilizerOddSector HighestCodeLocalization FiniteProjectionAngles SlaterUnionBound HighestCodeTransport
open PauliPairContraction (normSum image)
open PhysicalCompressionEffect (OrthonormalFrame)
open JointProbeGram (oddAverage)
open MixedDefect (oddWords oddWord)
variable {R α : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
theorem realSum (xs : List α) (f : α→ ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) ∧ (sumOver xs f).im=sumOver xs (fun i => (f i).im) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    change (f x+sumOver xs f).re=(f x).re+sumOver xs _ ∧ (f x+sumOver xs f).im=(f x).im+sumOver xs _
    rw [re_add,im_add,ih.1,ih.2]; exact ⟨rfl,rfl⟩
private theorem chiReal {n : Nat} (a g : Word n) : (chi a g:ComplexScalar R)=ofReal (chi a g:R) := by
  unfold chi phase; cases anti a g <;> apply ComplexScalar.ext <;> simp <;> grind only
private theorem transformParts {n : Nat} (half : R) (G : MaximalFamily n) (f : Word n→ ComplexScalar R) (a : Word n) :
    (transform (ofReal half) G f a).re=transform half G (fun g => (f g).re) a ∧
    (transform (ofReal half) G f a).im=transform half G (fun g => (f g).im) a := by
  unfold transform; simp only [←PhysicalPairedReduction.realEmbeddingPow,re_mul,im_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul,
    (realSum _ _).1,(realSum _ _).2,chiReal]
  constructor <;> congr 1 <;> grind only
omit [Lean.Grind.CommRing R] in
def halfGroupList {n : Nat} (G : MaximalFamily n) (t : Word n) := G.labels.filter (fun g => !anti t g)
theorem halfGroupSum {n : Nat} (G : MaximalFamily n) (t : Word n) (v : Word n→ R) :
    sumOver (halfGroupList G t) v=sumOver G.labels (fun g => if anti t g then 0 else v g) := by
  let xs := G.labels
  change sumOver (xs.filter _) v=sumOver xs _
  induction xs with
  | nil => rfl
  | cons g gs ih => rw [List.filter_cons]; cases e : anti t g <;> simp [e,sumOver] at ih ⊢ <;> grind only
def dephased {n : Nat} {G : MaximalFamily n} (L : Lift G) (p : Word n) (A : Basis n→ Fin 7→ ComplexScalar R)
    (a g : Word n) := (chi a g:ComplexScalar R)*source L p A g
theorem centeredMean {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (T : Transversal G) (z : TransposeOffset G)
    (p : Word n) (A : Basis n→ Fin 7→ ComplexScalar R) (a : Word n) :
    (2*(ofReal half)^n)*sumOver (halfGroupList G (wordAdd z.offset p)) (dephased L p A a)=codeAmplitude half L T z p A a := by
  let t := wordAdd z.offset p
  let U := source L p A
  change _=amplitudeBlock half L p A a+amplitudeBlock half L p A (representative T (wordAdd a t))
  rw [blockTransform,blockTransform,shifted]
  unfold transform
  rw [halfGroupSum,sumOverMulLeft,sumOverMulLeft,sumOverMulLeft,←sumOverAdd]
  apply sumOverCongr; intro g
  unfold dephased; cases e : anti t g <;> simp only [t] at e <;>
    simp only [t,chi,phase,e,Bool.false_eq_true,ite_true,ite_false] <;> grind only
theorem dephasedNorm {n : Nat} {G : MaximalFamily n} (L : Lift G) (p : Word n)
    (A : Basis n→ Fin 7→ ComplexScalar R) (a g : Word n) :
    normSq (dephased L p A a g)=JointProbePayment.pairWeight A (wordAdd g p) 0 1 := by
  unfold dephased; rw [normSq_mul,sourceNorm]
  cases e : anti a g <;> simp only [chi,phase,e,Bool.false_eq_true,ite_true,ite_false,normSq,re_neg,im_neg,re_one,im_one] <;> grind only
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem inversionC {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G)
    (f : Word n→ ComplexScalar R) (g : Word n) (hg : g∈G.labels) :
    sumOver T.reps (fun a => chi a g*transform (ofReal half) G f a)=f g := by
  have re := inversion half h2 T (fun g => (f g).re) g hg
  have im := inversion half h2 T (fun g => (f g).im) g hg
  have z0 (x : R) : x-0=x := by grind only
  apply ComplexScalar.ext
  · rw [(realSum _ _).1]; simpa only [chiReal,re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul,z0,
      (transformParts _ _ _ _).1] using re
  · rw [(realSum _ _).2]; simpa only [chiReal,im_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero,
      (transformParts _ _ _ _).2] using im
private theorem absAdd (x y : ComplexScalar R) (u v : R) (un : 0≤ u) (vn : 0≤ v)
    (a : normSq x≤ u^2) (b : normSq y≤ v^2) : normSq (x+y)≤(u+v)^2 := by
  let s := (ComplexScalar.star x*y).re
  have n := normSq_mul (ComplexScalar.star x) y
  rw [normSq_star] at n
  change s^2+(ComplexScalar.star x*y).im^2=normSq x*normSq y at n
  have e := squareNonnegative (ComplexScalar.star x*y).im
  have h := Std.le_trans (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right a (normSq_nonnegative y))
    (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left b (squareNonnegative u))
  have cap : s≤ u*v := by
    by_cases ok : s≤ u*v
    · exact ok
    · have uv := Lean.Grind.OrderedRing.mul_nonneg un vn
      have neg := Lean.Grind.OrderedRing.mul_pos (show 0< s-u*v by grind only) (show 0< s+u*v by grind only)
      grind only
  have id : normSq (x+y)=normSq x+normSq y+2*s := by unfold normSq s; simp only [re_add,im_add,re_mul,re_star,im_star]; grind only
  rw [id]; grind only
theorem sumBound (xs : List α) (f : α→ ComplexScalar R) (b : α→ R) (bn : ∀i∈xs,0≤ b i) (bound : ∀i∈xs,normSq (f i)≤(b i)^2) :
    normSq (sumOver xs f)≤(sumOver xs b)^2 := by
  induction xs with
  | nil => change normSq (0:ComplexScalar R)≤(0:R)^2; unfold normSq; rw [re_zero,im_zero]; grind only
  | cons i is ih =>
    have pos (j : α) (hj : j∈is) := bn j (List.mem_cons_of_mem _ hj)
    exact absAdd (f i) (sumOver is f) (b i) (sumOver is b) (bn i List.mem_cons_self)
      (Compression.sumOverNonnegative is b pos) (bound i List.mem_cons_self) (ih pos (fun j hj => bound j (List.mem_cons_of_mem _ hj)))
def linePopulation {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G)
    (p : Word n) (A : Basis n→ Fin 7→ ComplexScalar R) (a : Word n) :=
  half*(pop half L a (act p fun i => A i 0)+pop half L a (fun i => ComplexScalar.star (A i 1)))
theorem lineBound {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (p : Word n) (A : Basis n→ Fin 7→ ComplexScalar R) (a : Word n) :
    normSq (amplitudeBlock half L p A a)≤(linePopulation half L p A a)^2 := by
  let xs := qubitIndices n
  let B := block half L a
  let x := act p (fun i => A i 0)
  let y i := ComplexScalar.star (A i 1)
  have cv : innerProduct xs y (image xs B x)=amplitudeBlock half L p A a := by
    unfold innerProduct image amplitudeBlock y; simp only [ComplexScalar.star_star]; rfl
  have h := projectedBound xs B (PhysicalProjectionAngles.lineProjection half h2 L a) y x
  rw [cv] at h
  let u := pop half L a y
  let v := pop half L a x
  change normSq (amplitudeBlock half L p A a)≤ u*v at h
  change normSq (amplitudeBlock half L p A a)≤(half*(v+u))^2
  have scalar (s t : R) : s*t≤(half*(t+s))^2 := by
    have eq := congrArg (fun z : R => z*z) h2
    change (2*half)*(2*half)=1*1 at eq
    have sq := squareNonnegative (s-t)
    have id : 4*(half*(t+s))^2=(t+s)^2 := by grind only
    simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul] at sq id ⊢
    grind only
  exact Std.le_trans h (scalar _ _)
private theorem cutSum {S : Type} [Lean.Grind.CommRing S] [DecidableEq α] (xs : List α) (nd : xs.Nodup) (a b : α)
    (ha : a∈xs) (hb : b∈xs) (ne : a≠b) (f : α→ S) :
    sumOver xs (fun i => if i=a ∨ i=b then 0 else f i)=sumOver xs f-f a-f b := by
  let aa i := if a=i then f i else 0
  let bb i := if b=i then f i else 0
  let rr i := if i=a ∨ i=b then 0 else f i
  have eq (i : α) : aa i+bb i+rr i=f i := by unfold aa bb rr; grind only
  have e := sumOverCongr xs eq
  rw [sumOverAdd,sumOverAdd] at e
  have aeq : sumOver xs aa=f a := ExteriorPauliBase.sumOnIndex xs a f nd ha
  have beq : sumOver xs bb=f b := ExteriorPauliBase.sumOnIndex xs b f nd hb
  change sumOver xs rr=_; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem signUnit {n : Nat} (a g : Word n) : (chi a g:ComplexScalar R)*(chi a g)=1 ∧ normSq (chi a g:ComplexScalar R)=1 := by
  cases e : anti a g <;> simp only [chi,phase,e,Bool.false_eq_true,ite_true,ite_false,normSq,re_neg,im_neg,re_one,im_one] <;> constructor <;> grind only
theorem insideDeviation {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (T : Transversal G) (z : TransposeOffset G) (p a g : Word n) (ha : a∈T.reps) (diff : wordAdd z.offset p∉G.labels)
    (hg : g∈halfGroupList G (wordAdd z.offset p)) (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) :
    normSq (dephased L p A a g-codeAmplitude half L T z p A a)≤(1-codePopulation half L T z p A a)^2 := by
  let t := wordAdd z.offset p
  let m := mate T z p a
  let f := linePopulation half L p A
  let U := amplitudeBlock half L p A
  let χ i := (chi i g:ComplexScalar R)
  let v i := χ a*(χ i*U i)
  have gg : g∈G.labels := (List.mem_filter.mp hg).1
  have az : anti t g=false := by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp hg).2
  have cz : (chi t g:ComplexScalar R)=1 := by simp [chi,phase,az]
  have eq : χ m=χ a := by
    change (chi (representative T (wordAdd a t)) g:ComplexScalar R)=chi a g
    rw [←charConstant (represents T (wordAdd a t)).2 g gg,charAddLeft,cz,Lean.Grind.Semiring.mul_one]
  have main : v a+v m=codeAmplitude half L T z p A a := by
    change χ a*(χ a*U a)+χ a*(χ m*U m)=U a+U m
    rw [eq,←Lean.Grind.Semiring.mul_assoc,←Lean.Grind.Semiring.mul_assoc,(show χ a*χ a=1 from (signUnit a g).1)]; grind only
  have full : sumOver T.reps v=dephased L p A a g := by
    unfold v; rw [←sumOverMulLeft]
    apply congrArg (fun z => χ a*z)
    unfold U; simp only [blockTransform]; exact inversionC half h2 T _ g gg
  have count : sumOver T.reps f=1 := by
    have move : sumOver T.reps (fun i => f (mate T z p i))=sumOver T.reps f := by
      rw [←CharacterFourOrbits.lineSum T,←CharacterFourOrbits.lineSum T f]
      exact CharacterFourOrbits.translationSum T _ (fun i => f i.val)
    have tot := populationTotal half h2 L T z p A orth
    change sumOver T.reps (fun i => f i+f (mate T z p i))=2 at tot
    rw [sumOverAdd,move] at tot; grind only
  let cut (i : Word n) := i=a ∨ i=m
  let restV i := if cut i then 0 else v i
  let restB i := if cut i then 0 else f i
  have vn (i : Word n) : normSq (v i)≤(f i)^2 := by
    unfold v χ; rw [normSq_mul,normSq_mul,(signUnit a g).2,(signUnit i g).2,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.one_mul]
    exact lineBound half h2 L p A i
  have nn (i : Word n) : 0≤ f i := by
    have hn : 0≤ half := by have := Lean.Grind.OrderedRing.zero_lt_one (R:=R); grind only
    have w := popNonnegative half h2 L i (act p fun j => A j 0)
    have y := popNonnegative half h2 L i (fun j => ComplexScalar.star (A j 1))
    exact Lean.Grind.OrderedRing.mul_nonneg hn (by grind only)
  have snd := sumBound T.reps restV restB (fun i _ => by unfold restB; split; exact Std.le_refl _; exact nn i)
    (fun i _ => by unfold restV restB; split; unfold normSq; rw [re_zero,im_zero]; grind only; exact vn i)
  have val := cutSum T.reps T.nodup a m ha (represents T _).1 (mateDifferent T t diff a) v
  have un := cutSum T.reps T.nodup a m ha (represents T _).1 (mateDifferent T t diff a) f
  change sumOver T.reps restV=_ at val; change sumOver T.reps restB=_ at un
  rw [full] at val; rw [count] at un
  have rv : sumOver T.reps restV=dephased L p A a g-codeAmplitude half L T z p A a := by grind only
  have rf : sumOver T.reps restB=1-codePopulation half L T z p A a := by change _=1-(f a+f m); grind only
  rwa [rv,rf] at snd
end RankSeven.HighestCosetFourier
end
section
namespace RankSeven.HighestPhysicalConcentration
open Lean.Grind Pauli ComplexScalar PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPairedCharacters StabilizerPopulationRounding SymmetricDefect HighestCodeParseval
open StabilizerOddSector HighestCodeLocalization HighestAnchorMoments HighestCodeTransport HighestCosetFourier
open JointProbeGram (oddAverage pairWeightAverage)
open JointProbePayment (pairWeight)
open PhysicalCompressionEffect (OrthonormalFrame)
open WeightedProbeShift (physicalPayment)
open MixedDefect (oddWords oddWord)
variable {R α : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
private theorem constSum (xs : List α) (v : R) : sumOver xs (fun _ => v)=v*sumOver xs (fun _ => (1:R)) := by
  rw [sumOverMulLeft]; apply sumOverCongr; intro i; rw [Lean.Grind.Semiring.mul_one]
theorem centeredVariance (xs : List α) (h : R) (unit : h*sumOver xs (fun _ => (1:R))=1)
    (f : α→ ComplexScalar R) (a : ComplexScalar R) (mean : ofReal h*sumOver xs f=a) :
    sumOver xs (fun i => (ComplexScalar.star a*(f i-a)).re)=0 ∧
    h*sumOver xs (fun i => normSq (f i-a))=h*sumOver xs (fun i => normSq (f i))-normSq a := by
  let N := sumOver xs (fun _ => (1:R))
  let U := sumOver xs (fun i => (f i).re)
  let V := sumOver xs (fun i => (f i).im)
  have re := congrArg ComplexScalar.re mean
  have im := congrArg ComplexScalar.im mean
  simp only [re_mul,im_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul,(HighestCosetFourier.realSum _ _).1,(HighestCosetFourier.realSum _ _).2] at re im
  change h*U-0=a.re at re; change h*V+0=a.im at im
  change h*N=1 at unit
  have rmu : U=N*a.re := by grind only
  have imu : V=N*a.im := by grind only
  let w i := (ComplexScalar.star a*(f i-a)).re
  have lin (i : α) : w i=a.re*(f i).re+a.im*(f i).im-normSq a := by
    unfold w; simp only [re_mul,re_star,im_star,re_sub,im_sub,normSq]; grind only
  have center : sumOver xs w=0 := by
    rw [sumOverCongr _ lin,Compression.sumOverSub,sumOverAdd,←sumOverMulLeft,←sumOverMulLeft,constSum]
    change a.re*U+a.im*V-normSq a*N=0
    rw [rmu,imu]; unfold normSq; grind only
  have pt (i : α) : normSq (f i-a)=normSq (f i)-normSq a-2*w i := by
    rw [lin]; simp only [normSq,re_sub,im_sub]; grind only
  refine ⟨center,?_⟩
  rw [sumOverCongr _ pt,Compression.sumOverSub,Compression.sumOverSub,constSum,←sumOverMulLeft,center]
  change h*(sumOver xs (fun i => normSq (f i))-normSq a*N-2*0)=_
  grind only
theorem cosetAverage {n : Nat} (half : R) {G : MaximalFamily n} (z : TransposeOffset G)
    (p : Word n) (hp : oddWord p=true) (f : Word n→ R) :
    oddAverage half (fun q => if wordAdd p q∈G.labels then f q else 0)=
    2*half^n*sumOver G.labels (fun g => if anti (wordAdd z.offset p) g then 0 else f (wordAdd g p)) := by
  classical
  let h q := if oddWord q then f q else 0
  let F q := if wordAdd q p∈G.labels then h q else 0
  let W := words n
  have swap (q : Word n) : (if oddWord q then if wordAdd p q∈G.labels then f q else 0 else 0)=F q := by
    unfold F h; rw [wordAddComm q p]; cases oddWord q <;> by_cases g : wordAdd p q∈G.labels <;> simp [g]
  have filter (xs : List (Word n)) (v : Word n→ R) : sumOver (xs.filter oddWord) v=
      sumOver xs (fun i => if oddWord i then v i else 0) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.filter_cons]; cases e : oddWord a <;> simp [e,sumOver] at ih ⊢ <;> grind only
  unfold oddAverage oddWords; rw [filter,sumOverCongr _ swap]
  apply congrArg (fun y => (2*half^n)*y)
  rw [←AntiPairIncidence.sumShift p F]
  simp only [F,wordAddCancel,sumMembership]
  apply AnticommutingDefect.sumCongrMem; intro g hg
  have parity := HighestAnchorOddCoset.oddKernel z p g hp hg
  unfold h; cases a : oddWord (wordAdd g p) <;> cases b : anti (wordAdd z.offset p) g <;> simp [a,b] at parity ⊢
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem scaleNonnegative (half : R) (h2 : 2*half=1) (n : Nat) : 0≤2*half^n := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=R)
  have p (r : Nat) : 0≤ half^r := by
    induction r with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; grind only
    | succ r ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by grind only)
  have := p n; grind only
theorem insideFourth {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (z : TransposeOffset G) (p a : Word n) (op : oddWord p=true) (ha : a∈T.reps) (dif : wordAdd z.offset p∉G.labels)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (bn : 0≤ codePopulation half L T z p A a)
    (bu : codePopulation half L T z p A a≤1) :
    let b := codePopulation half L T z p A a
    let C := normSq (codeAmplitude half L T z p A a)
    let rho := oddAverage half (fun q => if wordAdd p q∈G.labels then pairWeight A q 0 1 else 0)
    0≤ rho-C ∧ oddAverage half (fun q => if wordAdd p q∈G.labels then (pairWeight A q 0 1)^2 else 0)≤
      C^2+(6*C+4*b*(1-b)+(1-b)^2)*(rho-C) := by
  let b := codePopulation half L T z p A a
  let c := codeAmplitude half L T z p A a
  let xs := halfGroupList G (wordAdd z.offset p)
  let h := 2*half^n
  let f := dephased L p A a
  let rho := oddAverage half (fun q => if wordAdd p q∈G.labels then pairWeight A q 0 1 else 0)
  let r (i : Word n) := f i-c
  have av (v : Word n→ R) : oddAverage half (fun q => if wordAdd p q∈G.labels then v q else 0)=h*sumOver xs (fun i => v (wordAdd i p)) := by
    rw [cosetAverage half z p op,halfGroupSum]
  have unit : h*sumOver xs (fun _ => (1:R))=1 := by
    rw [halfGroupSum]; exact halfGroup half h2 _ dif
  have mean := centeredMean half L T z p A a
  have hc : ofReal h=2*(ofReal half)^n := by
    have two : (2:ComplexScalar R)=1+1 := by grind only
    rw [two,←PhysicalPairedReduction.realEmbeddingPow]; apply ComplexScalar.ext <;>
      simp only [re_mul,im_mul,re_ofReal,im_ofReal,re_add,im_add,re_one,im_one] <;> grind only
  have mom := centeredVariance xs h unit f c (by rw [hc]; exact mean)
  have center : sumOver xs (fun i => (ComplexScalar.star c*r i).re)=0 := mom.1
  have norm : h*sumOver xs (fun i => normSq (f i))=rho := by
    unfold rho; rw [av]; apply congrArg (fun x => h*x); apply sumOverCongr; intro i; exact dephasedNorm L p A a i
  have resid : h*sumOver xs (fun i => normSq (r i))=rho-normSq c := by rw [←norm]; exact mom.2
  have hn := scaleNonnegative half h2 n
  have nn := Lean.Grind.OrderedRing.mul_nonneg hn (Compression.sumOverNonnegative xs (fun i => normSq (r i)) (fun i _ => normSq_nonnegative _))
  rw [resid] at nn
  refine ⟨nn,?_⟩
  have bd := averagedFourth xs h hn unit c r b (1-b) bn (by change b≤1 at bu; grind only) (codeBound half h2 L T z p dif A a ha)
    (fun i hi => insideDeviation half h2 L T z p a i ha dif hi A orth) center
  rw [resid] at bd
  have pt (i : Word n) : normSq (c+r i)^2=(pairWeight A (wordAdd i p) 0 1)^2 := by
    have e : c+r i=f i := by unfold r; grind only
    rw [e,dephasedNorm]
  rw [sumOverCongr xs pt] at bd
  rw [av]; exact bd
private theorem avgLE {n : Nat} (half : R) (h2 : 2*half=1) (f g : Word n→ R) (le : ∀q∈oddWords n,f q≤ g q) :
    oddAverage half f≤ oddAverage half g := by
  have s := Compression.sumOverNonnegative (oddWords n) (fun i => g i-f i) (fun i hi => by have := le i hi; grind only)
  rw [Compression.sumOverSub] at s
  exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (by grind only) (scaleNonnegative half h2 n)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem avgAdd {n : Nat} (half : R) (f g : Word n→ R) :
    oddAverage half (fun p => f p+g p)=oddAverage half f+oddAverage half g := by unfold oddAverage; rw [sumOverAdd]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem avgSub {n : Nat} (half : R) (f g : Word n→ R) :
    oddAverage half (fun p => f p-g p)=oddAverage half f-oddAverage half g := by unfold oddAverage; rw [Compression.sumOverSub]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem avgMul {n : Nat} (half c : R) (f : Word n→ R) :
    oddAverage half (fun p => c*f p)=c*oddAverage half f := by unfold oddAverage; rw [←sumOverMulLeft]; grind only
theorem physicalFourthDeficit (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar R)
    (mu : Fin 7→ R) (orth : OrthonormalFrame A) {G : MaximalFamily (k+3)} (L : Lift G) (T : Transversal G)
    (z : TransposeOffset G) (p a : Word (k+3)) (op : oddWord p=true) (ha : a∈T.reps) (dif : wordAdd z.offset p∉G.labels)
    (bLarge : 3≤4*codePopulation half L T z p A a) (bUnit : codePopulation half L T z p A a≤1)
    (cLarge : 9≤16*normSq (codeAmplitude half L T z p A a))
    (tail : sumOver T.reps (fun i => normSq (codeAmplitude half L T z p A i))-2*normSq (codeAmplitude half L T z p A a)≤
      2*(1-codePopulation half L T z p A a)^2) :
    let b := codePopulation half L T z p A a
    4*b^2*(1-b)*(3*b-2)≤(physicalPayment half h2 k A mu).kappaOne := by
  classical
  let n := k+3
  let f (q : Word n) := pairWeight A q 0 1
  let cut (q : Word n) := wordAdd p q∈G.labels
  let on (v : Word n→ R) (q : Word n) := if cut q then v q else 0
  let off (v : Word n→ R) (q : Word n) := if cut q then 0 else v q
  let b := codePopulation half L T z p A a
  let C := normSq (codeAmplitude half L T z p A a)
  let rho := oddAverage half (on f)
  let K := (physicalPayment half h2 k A mu).kappaOne
  let sq (q : Word n) := (f q)^2
  have bb : 3≤4*b := bLarge
  have cc : 9≤16*C := cLarge
  have cb : C≤ b^2 := codeBound half h2 L T z p dif A a ha
  have e := physicalCodeParseval half h2 L T z p op A
  change sumOver T.reps (fun i => normSq (codeAmplitude half L T z p A i))=2*rho at e
  rw [e] at tail
  change 2*rho-2*C≤2*(1-b)^2 at tail
  have inside := insideFourth half h2 L T z p a op ha dif A orth (by change 0≤ b; grind only) bUnit
  change 0≤ rho-C ∧ oddAverage half (on sq)≤ C^2+(6*C+4*b*(1-b)+(1-b)^2)*(rho-C) at inside
  have outside := avgLE half h2 (off sq) (fun q => 4*b*(1-b)*off f q) (by
    intro q hq
    by_cases inf : cut q
    · unfold off; simp only [inf,ite_true,Lean.Grind.Semiring.mul_zero]; exact Std.le_refl _
    · have cap := outsidePoint half h2 L T z p q (List.mem_filter.mp hq).2 dif inf a ha A orth (by change 1≤2*b; grind only)
      have nn : 0≤ f q := normSq_nonnegative _
      change f q≤4*b*(1-b) at cap
      have ss := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right cap nn
      unfold off sq; simp only [inf,ite_false]; grind only)
  rw [avgMul] at outside
  have decomp (v : Word n→ R) : oddAverage half v=oddAverage half (on v)+oddAverage half (off v) := by
    rw [←avgAdd]; apply congrArg (oddAverage half); funext q; unfold on off; split <;> grind only
  have av : oddAverage half f=1 := pairWeightAverage half h2 A orth 0 1 (by decide)
  have mass := decomp f
  change oddAverage half f=rho+oddAverage half (off f) at mass
  have sqSplit := decomp sq
  have ksq : K=1-oddAverage half sq := by
    change oddAverage half (fun q => f q*(1-f q))=_
    have equal : (fun q => f q*(1-f q))=fun q => f q-sq q := by funext q; unfold sq; grind only
    rw [equal,avgSub,av]
  have away : oddAverage half (off f)=1-rho := by grind only
  rw [away] at outside
  exact fourthMomentDeficit b C rho K bb bUnit cc cb (by grind only) inside.1 (by have := inside.2; grind only)
section Lean.Grind.Field
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
theorem physicalStrongPeak (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar F)
    (mu : Fin 7→ F) (orth : OrthonormalFrame A) (small : 63*(physicalPayment half h2 k A mu).kappaOne≤10) :
    ∃p∈oddWords (k+3),∃G : MaximalFamily (k+3),∃T : Transversal G,∃L : Lift G,∃z : TransposeOffset G,
      wordAdd z.offset p∉G.labels ∧ ∃a∈T.reps,
      let b := codePopulation half L T z p A a
      let K := (physicalPayment half h2 k A mu).kappaOne
      b≤1 ∧ 947<1000*b ∧ 65*(1-b)-35*(1-b)^2≤21*K ∧ 4*b^2*(1-b)*(3*b-2)≤ K := by
  obtain ⟨p,op,G,T,L,z,dif,a,ha,bl,cl,bu,tail⟩ := physicalPeak half h2 k A mu orth small
  let b := codePopulation half L T z p A a
  let K := (physicalPayment half h2 k A mu).kappaOne
  have bb : 3≤4*b := by grind only
  have f := physicalFourthDeficit half h2 k A mu orth L T z p a (List.mem_filter.mp op).2 ha dif bb bu (Std.le_of_lt cl) tail
  have result := smallDeficit b K (Std.le_of_lt bl) bu small f
  exact ⟨p,op,G,T,L,z,dif,a,ha,bu,result.1,result.2,f⟩
theorem physicalStabilizerPlane (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar F)
    (mu : Fin 7→ F) (orth : OrthonormalFrame A) (small : 63*(physicalPayment half h2 k A mu).kappaOne≤10) :
    ∃G : MaximalFamily (k+3),∃L : Lift G,∃c d : Word (k+3), ¬equiv G c d ∧
      let Q := PhysicalProjectionAngles.code half L c d
      let E := SlaterUnionBound.energy (qubitIndices (k+3)) Q (fun i => A i 0)+
        SlaterUnionBound.energy (qubitIndices (k+3)) Q (fun i => A i 1)
      E≤2 ∧ 947<500*E ∧ 130*(2-E)-35*(2-E)^2≤84*(physicalPayment half h2 k A mu).kappaOne := by
  obtain ⟨p,_,G,T,L,z,dif,a,_,bu,near,est,_⟩ := physicalStrongPeak half h2 k A mu orth small
  let c := wordAdd a p
  let d := wordAdd a z.offset
  have apart : ¬equiv G c d := by
    have can : wordAdd c d=wordAdd z.offset p := by
      unfold c d; rw [wordAddComm a p,wordAddAssoc,←wordAddAssoc a a z.offset,wordAddSelf,wordAddComm (unitWord _) z.offset,wordAddZero,wordAddComm]
    intro e; apply dif; change wordAdd c d∈G.labels at e; rwa [can] at e
  refine ⟨G,L,c,d,apart,?_⟩
  let b := codePopulation half L T z p A a
  let E := SlaterUnionBound.energy (qubitIndices (k+3)) (PhysicalProjectionAngles.code half L c d) (fun i => A i 0)+
        SlaterUnionBound.energy (qubitIndices (k+3)) (PhysicalProjectionAngles.code half L c d) (fun i => A i 1)
  have id : 2*b=E := physicalCodePopulation half h2 L T z p A a
  change b≤1 at bu; change 947<1000*b at near; change 65*(1-b)-35*(1-b)^2≤_ at est
  change E≤2 ∧ 947<500*E ∧ 130*(2-E)-35*(2-E)^2≤_
  rw [←id]
  grind only
end Lean.Grind.Field
end RankSeven.HighestPhysicalConcentration
end
section
namespace RankSeven.HighestExteriorStability
open Lean.Grind Pauli ComplexScalar SymmetricDefect
open PauliPairContraction (normSum)
open HighestCodeLocalization (innerProduct)
variable {R α : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
structure Form (R : Type) where
  q0 : R
  q1 : R
  q2 : R
  q3 : R
  q01 : R
  q02 : R
  q03 : R
  q12 : R
  q13 : R
  q23 : R
def value (q : Form R) (a b c d : R) := q.q0*a^2+q.q1*b^2+q.q2*c^2+q.q3*d^2+
  2*(q.q01*a*b+q.q02*a*c+q.q03*a*d+q.q12*b*c+q.q13*b*d+q.q23*c*d)
def diagonal (n0 n1 n2 n3 a b c d : R) := n0*a^2+n1*b^2+n2*c^2+n3*d^2
theorem compressionStability (q : Form R) (n0 n1 n2 n3 e : R)
    (nonneg : ∀a b c d,0≤ value q a b c d)
    (upper : ∀a b c d,2*value q a b c d≤5*diagonal n0 n1 n2 n3 a b c d)
    (first : value q 1 2 0 0≤2*diagonal n0 n1 n2 n3 1 2 0 0)
    (second : value q 1 0 2 0≤2*diagonal n0 n1 n2 n3 1 0 2 0)
    (mass : n0+n1+n2+n3=1) (lastNonnegative : 0≤ n3)
    (single : n1+n2+2*n3≤2*e) (last : n3≤ e^2) (en : 0≤ e) (sm : 14*e≤5) :
    2*(value q 1 1 1 1-2)≤13*e-7*e^2 := by
  let S := q.q03+q.q13+q.q23
  have pos := nonneg 0 1 (-1) 0
  have tail := upper 0 0 0 1
  have plus := upper (4*S) (4*S) (4*S) 5
  have minus := nonneg (4*S) (4*S) (4*S) (-5)
  have firstBound : value q 1 1 1 0≤2*(n0+n1+n2)+2*(n1+n2) := by
    simp only [value,diagonal] at first second pos ⊢; grind only
  have nsum := Lean.Grind.OrderedRing.mul_nonneg lastNonnegative (squareNonnegative S)
  have combined : 16*S^2≤25*n3 := by
    have eq : value q (4*S) (4*S) (4*S) 5-value q (4*S) (4*S) (4*S) (-5)=80*S^2 := by
      unfold value S; grind only
    have d : diagonal n0 n1 n2 n3 (4*S) (4*S) (4*S) 5=16*S^2*(1-n3)+25*n3 := by
      unfold diagonal; grind only
    rw [d] at plus
    grind only
  have cross : 4*S≤5*e := by
    by_cases ok : 4*S≤5*e
    · exact ok
    · have bad := Lean.Grind.OrderedRing.mul_pos (show 0<4*S-5*e by grind only) (show 0<4*S+5*e by grind only)
      grind only
  have id : value q 1 1 1 1=value q 1 1 1 0+q.q3+2*S := by unfold value S; grind only
  have q3 : 2*q.q3≤5*n3 := by unfold value diagonal at tail; grind only
  have gap := squareNonnegative (4*S-5*e)
  have mix := Lean.Grind.OrderedRing.mul_nonneg (show 0≤5-14*e by grind only) (show 0≤5*e-4*S by grind only)
  have step : 4*S-7*n3≤5*e-7*e^2 := by grind only
  rw [id]; grind only
def output (z : α→ Fin 4→ ComplexScalar R) (a b c d : R) (i : α) :=
  ofReal a*z i 0+ofReal b*z i 1+ofReal c*z i 2+ofReal d*z i 3
def columnForm (xs : List α) (scale : R) (z : α→ Fin 4→ ComplexScalar R) : Form R :=
  let n i := scale*sumOver xs (fun t => normSq (z t i))
  let e i j := scale*sumOver xs (fun t => (ComplexScalar.star (z t i)*z t j).re)
  ⟨n 0,n 1,n 2,n 3,e 0 1,e 0 2,e 0 3,e 1 2,e 1 3,e 2 3⟩
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem columnValue (xs : List α) (scale : R) (z : α→ Fin 4→ ComplexScalar R) (a b c d : R) :
    value (columnForm xs scale z) a b c d=scale*normSum xs (output z a b c d) := by
  induction xs with
  | nil =>
    change value ⟨scale*0,scale*0,scale*0,scale*0,scale*0,scale*0,scale*0,scale*0,scale*0,scale*0⟩ a b c d=scale*0
    unfold value; grind only
  | cons i is ih =>
    let u (j : Fin 4) := z i j
    let G := columnForm is scale z
    let f (j : Fin 4) := normSq (u j)
    let g (j k : Fin 4) := (ComplexScalar.star (u j)*u k).re
    let v : Form R := ⟨f 0,f 1,f 2,f 3,g 0 1,g 0 2,g 0 3,g 1 2,g 1 3,g 2 3⟩
    have add : value (columnForm (i::is) scale z) a b c d=scale*value v a b c d+value G a b c d := by
      simp only [G,v,value,columnForm,sumOver,List.map_cons,List.sum_cons,f,g,u]; grind only
    have point : value v a b c d=normSq (output z a b c d i) := by
      simp only [v,value,f,g,u,output,normSq,re_add,im_add,re_mul,im_mul,re_star,im_star,re_ofReal,im_ofReal]
      grind only
    change value (columnForm (i::is) scale z) a b c d=scale*(normSq (output z a b c d i)+normSum is (output z a b c d))
    rw [add,point]; change scale*normSq (output z a b c d i)+value (columnForm is scale z) a b c d=_
    rw [ih]; grind only
theorem componentStability (xs : List α) (scale : R) (sn : 0≤ scale) (z : α→ Fin 4→ ComplexScalar R) (n0 n1 n2 n3 e : R)
    (bound : ∀a b c d,2*(scale*normSum xs (output z a b c d))≤5*diagonal n0 n1 n2 n3 a b c d)
    (first : scale*normSum xs (output z 1 2 0 0)≤2*diagonal n0 n1 n2 n3 1 2 0 0)
    (second : scale*normSum xs (output z 1 0 2 0)≤2*diagonal n0 n1 n2 n3 1 0 2 0)
    (mass : n0+n1+n2+n3=1) (lastNonnegative : 0≤ n3)
    (single : n1+n2+2*n3≤2*e) (last : n3≤ e^2) (en : 0≤ e) (sm : 14*e≤5) :
    2*(scale*normSum xs (output z 1 1 1 1)-2)≤13*e-7*e^2 := by
  let q := columnForm xs scale z
  have v (a b c d : R) : value q a b c d=scale*normSum xs (output z a b c d) := columnValue _ _ _ _ _ _ _
  have pos (a b c d : R) : 0≤ value q a b c d := by
    rw [v]; exact Lean.Grind.OrderedRing.mul_nonneg sn (Compression.sumOverNonnegative _ _ (fun i _ => normSq_nonnegative _))
  rw [←v]; exact compressionStability q n0 n1 n2 n3 e pos (fun a b c d => by rw [v]; exact bound _ _ _ _)
    (by rw [v]; exact first) (by rw [v]; exact second) mass lastNonnegative single last en sm
end RankSeven.HighestExteriorStability
end
section
namespace RankSeven.HighestExteriorOccupation
open Lean.Grind Pauli ComplexScalar SymmetricDefect HighestCodeLocalization HighestCosetFourier
open FiniteProjectionAngles SlaterUnionBound
open PauliPairContraction (normSum image)
open PhysicalPairedReduction (dagger)
variable {R α : Type} [Lean.Grind.CommRing R]
def exterior (x y : α→ ComplexScalar R) (p : α×α) := x p.1*y p.2-y p.1*x p.2
def measure (half : R) (xs : List α) (w : α×α→ ComplexScalar R) := half*normSum (productIndices xs xs) w
private theorem prodSum {β C : Type} [Lean.Grind.CommRing C] (xs : List α) (ys : List β) (F : α×β→ C) :
    sumOver (productIndices xs ys) F=sumOver xs (fun i => sumOver ys (fun j => F (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
private theorem productMetric (xs : List α) (x y u v : α→ ComplexScalar R) :
    sumOver (productIndices xs xs) (fun p => ComplexScalar.star (x p.1*y p.2)*(u p.1*v p.2))=
      innerProduct xs x u*innerProduct xs y v := by
  rw [prodSum]
  unfold innerProduct; rw [sumOverMulRight]
  apply sumOverCongr; intro i; rw [sumOverMulLeft]; apply sumOverCongr; intro j; rw [ComplexScalar.star_mul]; grind only
theorem exteriorGram (half : R) (h2 : 2*half=1) (xs : List α) (x y u v : α→ ComplexScalar R) :
    ofReal half*innerProduct (productIndices xs xs) (exterior x y) (exterior u v)=
    innerProduct xs x u*innerProduct xs y v-innerProduct xs x v*innerProduct xs y u := by
  let es := productIndices xs xs
  let f (x y u v : α→ ComplexScalar R) (p : α×α) := ComplexScalar.star (x p.1*y p.2)*(u p.1*v p.2)
  have row (p : α×α) : ComplexScalar.star (exterior x y p)*exterior u v p=
    f x y u v p-f x y v u p-f y x u v p+f y x v u p := by
    unfold f exterior
    have ss (a b : ComplexScalar R) : ComplexScalar.star (a-b)=ComplexScalar.star a-ComplexScalar.star b := by apply ComplexScalar.ext <;> simp <;> grind only
    rw [ss]; grind only
  have sum := sumOverCongr es row
  simp only [sumOverAdd,Compression.sumOverSub,f,productMetric,es] at sum
  have ch : (2:ComplexScalar R)*ofReal half=1 := by
    have two : (2:ComplexScalar R)=1+1 := by grind only
    rw [two]; apply ComplexScalar.ext <;> simp only [re_mul,re_add,im_mul,im_add,re_ofReal,im_ofReal,re_one,im_one] <;> grind only
  change ofReal half*(sumOver es (fun p => ComplexScalar.star (exterior x y p)*exterior u v p))=_
  rw [sum]; grind only
theorem selfProduct (xs : List α) (x : α→ ComplexScalar R) :
    innerProduct xs x x=ofReal (normSum xs x) := by
  apply ComplexScalar.ext
  · unfold innerProduct normSum; rw [(realSum _ _).1]; simp only [re_star_mul_self,re_ofReal]
  · unfold innerProduct; rw [(realSum _ _).2]; simp only [im_star_mul_self,im_ofReal]
    induction xs with | nil => rfl | cons i is ih => change 0+sumOver is (fun _ => (0:R))=0; rw [ih]; grind only
theorem conjugateProduct (xs : List α) (x y : α→ ComplexScalar R) : innerProduct xs y x=ComplexScalar.star (innerProduct xs x y) := by
  unfold innerProduct; rw [ComplexExterior.starSumOver]; apply sumOverCongr; intro j; rw [ComplexScalar.star_mul,ComplexScalar.star_star]; grind only
theorem exteriorMass (half : R) (h2 : 2*half=1) (xs : List α) (x y : α→ ComplexScalar R) :
    measure half xs (exterior x y)=normSum xs x*normSum xs y-normSq (innerProduct xs x y) := by
  have gram := exteriorGram half h2 xs x y x y
  rw [selfProduct,selfProduct,selfProduct,conjugateProduct xs x y,
    Lean.Grind.CommSemiring.mul_comm (innerProduct xs x y),ComplexScalar.star_mul_self] at gram
  have e := congrArg ComplexScalar.re gram
  simp only [re_mul,re_sub,re_ofReal,im_ofReal,Lean.Grind.Semiring.mul_zero] at e
  unfold measure; grind only
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem complInner [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (Q : Mx α R)
    (x y : α→ ComplexScalar R) :
    innerProduct xs x (image xs (FiniteProjectionAngles.compl Q) y)=innerProduct xs x y-innerProduct xs x (image xs Q y) := by
  let X (i : α) (_ : Unit) := x i
  let Y (i : α) (_ : Unit) := y i
  change matMul xs (dagger X) (matMul xs (FiniteProjectionAngles.compl Q) Y) () ()=_
  unfold FiniteProjectionAngles.compl; rw [subLeft,idLeft xs nd full,subRight]; rfl
theorem projectedMasses [DecidableEq α] (half : R) (h2 : 2*half=1) (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs)
    (Q : Mx α R) (q : Projection xs Q) (x y : α→ ComplexScalar R) (ux : normSum xs x=1) (uy : normSum xs y=1)
    (xy : innerProduct xs x y=0) :
    let S := FiniteProjectionAngles.compl Q
    let w := exterior (image xs Q x) (image xs Q y)
    let z := exterior (image xs S x) (image xs S y)
    let e := 1-half*(energy xs Q x+energy xs Q y)
    let m := measure half xs
    0≤ m z ∧ 0≤ m w ∧ 0≤ e ∧ m z≤ e^2 ∧ (1-m w-m z)+2*m z=2*e := by
  let S := FiniteProjectionAngles.compl Q
  let w := exterior (image xs Q x) (image xs Q y)
  let z := exterior (image xs S x) (image xs S y)
  let U := energy xs Q x
  let V := energy xs Q y
  let C := innerProduct xs x (image xs Q y)
  let e := 1-half*(U+V)
  have hon : 0≤ half := by have := Lean.Grind.OrderedRing.zero_lt_one (R:=R); grind only
  have sn (v : α×α→ ComplexScalar R) : 0≤ measure half xs v :=
    Lean.Grind.OrderedRing.mul_nonneg hon (Compression.sumOverNonnegative _ _ (fun i _ => normSq_nonnegative _))
  have qs := complement xs nd full Q q
  have eQ (u : α→ ComplexScalar R) : normSum xs (image xs Q u)=energy xs Q u := (energyNorm xs Q q u).symm
  have eS (u : α→ ComplexScalar R) : normSum xs (image xs S u)=normSum xs u-energy xs Q u := by
    rw [←energyNorm xs S qs]; unfold S FiniteProjectionAngles.compl; rw [energySub,energyIdentity xs nd full]
  have zGram : innerProduct xs (image xs S x) (image xs S y) = -C := by
    rw [projectedInner xs S qs,complInner xs nd full,xy]; grind only
  have nw : measure half xs w=U*V-normSq C := by
    unfold w; rw [exteriorMass half h2,eQ,eQ,projectedInner xs Q q]
  have nz : measure half xs z=(1-U)*(1-V)-normSq C := by
    unfold z; rw [exteriorMass half h2,eS,eS,ux,uy,zGram]
    simp only [normSq,re_neg,im_neg]; grind only
  have eq : 2*e=2-U-V := by unfold e; grind only
  have uSum := contract xs nd full Q q x
  have vSum := contract xs nd full Q q y
  rw [eQ,ux] at uSum; rw [eQ,uy] at vSum
  change U≤1 at uSum; change V≤1 at vSum
  have s := squareNonnegative (U-V)
  have ee := congrArg (fun c : R => c^2) eq
  change (2*e)^2=(2-U-V)^2 at ee
  have cn := normSq_nonnegative C
  change 0≤ measure half xs z ∧ 0≤ measure half xs w ∧ 0≤ e ∧ measure half xs z≤ e^2 ∧ (1-measure half xs w-measure half xs z)+2*measure half xs z=2*e
  refine ⟨sn z,sn w,by grind only,?_,by grind only⟩
  rw [nz]
  simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul] at s ee ⊢
  grind only
section Lean.Grind.Field
open PhysicalCompressionEffect (OrthonormalFrame)
open HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
end Lean.Grind.Field
end RankSeven.HighestExteriorOccupation
end
section
namespace RankSeven.HighestExteriorComponents
open Lean.Grind Pauli ComplexScalar SymmetricDefect HighestCodeLocalization HighestCosetFourier HighestExteriorOccupation
open FiniteProjectionAngles SlaterUnionBound
open PauliPairContraction (normSum image)
open PhysicalPairedReduction (dagger)
variable {R α : Type} [Lean.Grind.CommRing R]
def sectors (i : Fin 4) : List (Fin 3×Fin 3) :=
  if i=0 then [(0,0),(0,1),(1,0),(1,1)] else if i=1 then [(0,2),(2,0)] else if i=2 then [(1,2),(2,1)] else [(2,2)]
private theorem differentSectors : ∀i j : Fin 4, i≠j → ∀a∈sectors i,∀b∈sectors j,
    (a.1≠b.1 ∨ a.2≠b.2) ∧ (a.1≠b.2 ∨ a.2≠b.1) := by decide
def component (P : Fin 3→ Mx α R) (xs : List α) (x y : α→ ComplexScalar R) (i : Fin 4) (e : α×α) :=
  sumOver (sectors i) (fun a => exterior (image xs (P a.1) x) (image xs (P a.2) y) e)
def orthogonalRanges (xs : List α) (P : Fin 3→ Mx α R) : Prop :=
  ∀i j, i≠j → ∀u v,innerProduct xs (image xs (P i) u) (image xs (P j) v)=0
private theorem innerSums {β γ : Type} (xs : List α) (us : List β) (vs : List γ) (x : β→α→ ComplexScalar R) (y : γ→α→ ComplexScalar R) :
    innerProduct xs (fun i => sumOver us (fun j => x j i)) (fun i => sumOver vs (fun j => y j i))=
    sumOver us (fun j => sumOver vs (fun k => innerProduct xs (x j) (y k))) := by
  unfold innerProduct; simp only [ComplexExterior.starSumOver,sumOverMulRight,sumOverMulLeft]
  rw [sumOverSwap xs vs,sumOverSwap us vs]; apply sumOverCongr; intro j; rw [sumOverSwap xs us]
private theorem zeros {β C : Type} [Lean.Grind.CommRing C] (xs : List β) : sumOver xs (fun _ => (0:C))=0 := by
  induction xs with | nil => rfl | cons i is ih => change 0+sumOver is _=0; rw [ih]; grind only
theorem componentOrthogonal (half : R) (h2 : 2*half=1) (xs : List α) (P : Fin 3→ Mx α R) (o : orthogonalRanges xs P)
    (x y : α→ ComplexScalar R) (i j : Fin 4) (ne : i≠j) :
    innerProduct (productIndices xs xs) (component P xs x y i) (component P xs x y j)=0 := by
  let es := productIndices xs xs
  let w (a : Fin 3×Fin 3) := exterior (image xs (P a.1) x) (image xs (P a.2) y)
  have hh : 2*ofReal half=(1:ComplexScalar R) := by
    have two : (2:ComplexScalar R)=1+1 := by grind only
    rw [two]; apply ComplexScalar.ext <;> simp only [re_mul,re_add,im_mul,im_add,re_ofReal,im_ofReal,re_one,im_one] <;> grind only
  have sep (a : Fin 3×Fin 3) (ha : a∈sectors i) (b : Fin 3×Fin 3) (hb : b∈sectors j) : innerProduct es (w a) (w b)=0 := by
    have e := exteriorGram half h2 xs (image xs (P a.1) x) (image xs (P a.2) y) (image xs (P b.1) x) (image xs (P b.2) y)
    have splits := differentSectors i j ne a ha b hb
    change ofReal half*innerProduct es (w a) (w b)=_ at e
    rcases splits.1 with h|h <;> rcases splits.2 with l|l <;> rw [o _ _ h,o _ _ l] at e <;> grind only
  change innerProduct es (fun t => sumOver (sectors i) (fun a => w a t)) (fun t => sumOver (sectors j) (fun b => w b t))=0
  rw [innerSums]
  have row (a : Fin 3×Fin 3) (ha : a∈sectors i) : sumOver (sectors j) (fun b => innerProduct es (w a) (w b))=0 := by
    rw [AnticommutingDefect.sumCongrMem _ _ (fun _ => 0) (sep a ha),zeros]
  rw [AnticommutingDefect.sumCongrMem _ _ (fun _ => 0) row,zeros]
theorem componentMass (half : R) (h2 : 2*half=1) (xs : List α) (P : Fin 3→ Mx α R) (o : orthogonalRanges xs P)
    (x y : α→ ComplexScalar R) (a b c d : R) :
    let u := component P xs x y
    let m i := HighestExteriorOccupation.measure half xs (u i)
    HighestExteriorOccupation.measure half xs (HighestExteriorStability.output (fun t i => u i t) a b c d)=HighestExteriorStability.diagonal (m 0) (m 1) (m 2) (m 3) a b c d := by
  let es := productIndices xs xs
  let u := component P xs x y
  have off (i j : Fin 4) (ne : i≠j) : sumOver es (fun t => (ComplexScalar.star (u i t)*u j t).re)=0 := by
    have h := congrArg ComplexScalar.re (componentOrthogonal half h2 xs P o x y i j ne)
    simpa only [innerProduct,(realSum _ _).1,re_zero] using h
  dsimp only; unfold HighestExteriorOccupation.measure
  rw [←HighestExteriorStability.columnValue]
  unfold HighestExteriorStability.value HighestExteriorStability.columnForm HighestExteriorStability.diagonal
  dsimp only
  dsimp only [es,u] at off
  rw [off 0 1 (by decide),off 0 2 (by decide),off 0 3 (by decide),off 1 2 (by decide),off 1 3 (by decide),off 2 3 (by decide)]
  simp only [Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]; rfl
open HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
def split {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (c d : Word n) (i : Fin 3) :=
  if i=0 then block half L c else if i=1 then block half L d else FiniteProjectionAngles.compl (PhysicalProjectionAngles.code half L c d)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem orthProduct (xs : List α) (P Q : Mx α R) (hp : dagger P=P) (null : matMul xs P Q=fun _ _ => 0)
    (u v : α→ ComplexScalar R) : innerProduct xs (image xs P u) (image xs Q v)=0 := by
  let U (i : α) (_ : Unit) := u i
  let V (i : α) (_ : Unit) := v i
  change matMul xs (dagger (matMul xs P U)) (matMul xs Q V) () ()=0
  rw [PhysicalPairedReduction.daggerProduct,hp,matMulAssoc,←matMulAssoc xs xs P Q V,null]
  unfold matMul; simp only [Lean.Grind.Semiring.zero_mul,zeros,Lean.Grind.Semiring.mul_zero]
theorem splitOrthogonal {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (c d : Word n)
    (apart : ¬equiv G c d) : orthogonalRanges (qubitIndices n) (split half L c d) := by
  let xs := qubitIndices n
  let P := block (R:=R) half L c
  let D := block half L d
  let Q := addM P D
  let S := FiniteProjectionAngles.compl Q
  have cp := PhysicalProjectionAngles.lineProjection half h2 L c
  have dp := PhysicalProjectionAngles.lineProjection half h2 L d
  have cd : matMul xs P D=fun _ _ => 0 := (blockProduct half h2 L c d).trans (if_neg apart)
  have dc : matMul xs D P=fun _ _ => 0 := (blockProduct half h2 L d c).trans (if_neg (fun h => apart (StabilizerCosetTransform.symm h)))
  have com (T : Mx (Basis n) R) (idem : matMul xs T Q=T) : matMul xs T S=fun _ _ => 0 := by
    unfold S FiniteProjectionAngles.compl; rw [subRight,idRight xs (HyperplaneIncidence.normalsNodup _) qubitIndicesComplete,idem]
    funext i j; unfold subM; grind only
  have ps := com P (by unfold Q; rw [addRight,cp.square,cd]; funext i j; unfold addM; grind only)
  have ds := com D (by unfold Q; rw [addRight,dc,dp.square]; funext i j; unfold addM; grind only)
  have flip (T V : Mx (Basis n) R) (h : ∀u v,innerProduct xs (image xs T u) (image xs V v)=0) (u v : Basis n→ ComplexScalar R) :
      innerProduct xs (image xs V u) (image xs T v)=0 := by
    rw [conjugateProduct xs (image xs T v),h]; apply ComplexScalar.ext <;> simp <;> grind only
  have h01 := orthProduct xs P D cp.herm cd
  have h02 := orthProduct xs P S cp.herm ps
  have h12 := orthProduct xs D S dp.herm ds
  intro i j ne u v
  have cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by revert i; decide
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> first
    | exact False.elim (ne rfl)
    | exact h01 u v
    | exact h02 u v
    | exact h12 u v
    | exact flip _ _ h01 u v
    | exact flip _ _ h02 u v
    | exact flip _ _ h12 u v
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem addImage (xs : List α) (P Q : Mx α R) (u : α→ ComplexScalar R) (i : α) :
    image xs (addM P Q) u i=image xs P u i+image xs Q u i := by
  unfold image addM; simp only [Lean.Grind.Semiring.right_distrib,sumOverAdd]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem splitSum {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (c d : Word n)
    (v : Basis n→ ComplexScalar R) (i : Basis n) :
    let xs := qubitIndices n
    let P := split half L c d
    image xs (P 0) v i+image xs (P 1) v i+image xs (P 2) v i=v i := by
  let xs := qubitIndices n
  let Q := PhysicalProjectionAngles.code half L c d
  let V (i : Basis n) (_ : Unit) := v i
  have rem : image xs (FiniteProjectionAngles.compl Q) v i=v i-image xs Q v i := by
    change matMul xs (FiniteProjectionAngles.compl Q) V i ()=_
    unfold FiniteProjectionAngles.compl; rw [subLeft,idLeft xs (HyperplaneIncidence.normalsNodup _) qubitIndicesComplete]; rfl
  change image xs (block half L c) v i+image xs (block half L d) v i+image xs (FiniteProjectionAngles.compl Q) v i=v i
  rw [←addImage,rem]; change image xs Q v i+(v i-image xs Q v i)=v i; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem componentValues {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (c d : Word n)
    (x y : Basis n→ ComplexScalar R) :
    let xs := qubitIndices n
    let P := split half L c d
    let Q := PhysicalProjectionAngles.code half L c d
    let v := component P xs x y
    v 0=exterior (image xs Q x) (image xs Q y) ∧ v 3=exterior (image xs (FiniteProjectionAngles.compl Q) x) (image xs (FiniteProjectionAngles.compl Q) y) ∧
      HighestExteriorStability.output (fun t i => v i t) 1 1 1 1=exterior x y := by
  let xs := qubitIndices n
  let P := split half L c d
  let Q := PhysicalProjectionAngles.code half L c d
  let v := component P xs x y
  have cs (e : Basis n×Basis n) : v 0 e+v 1 e+v 2 e+v 3 e=exterior x y e := by
    have xx (i : Basis n) := (splitSum half L c d x i).symm
    have yy (i : Basis n) := (splitSum half L c d y i).symm
    conv => rhs; unfold exterior; rw [xx,yy,yy,xx]
    unfold v component
    simp +decide only [sectors,ite_true,ite_false,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,exterior]
    grind only
  refine ⟨?_,?_,?_⟩
  · funext e
    change v 0 e=exterior (image xs Q x) (image xs Q y) e
    unfold v component Q PhysicalProjectionAngles.code
    simp +decide only [sectors,ite_true,ite_false,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,exterior,addImage]
    change _=(image xs (P 0) x e.1+image xs (P 1) x e.1)*(image xs (P 0) y e.2+image xs (P 1) y e.2)-
      (image xs (P 0) y e.1+image xs (P 1) y e.1)*(image xs (P 0) x e.2+image xs (P 1) x e.2)
    grind only
  · funext e; change v 3 e=_; unfold v component
    simp +decide only [sectors,ite_false,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Lean.Grind.Semiring.add_zero]
    rfl
  · funext e
    have one : ofReal (1:R)=(1:ComplexScalar R) := by apply ComplexScalar.ext <;> simp
    change ofReal 1*v 0 e+ofReal 1*v 1 e+ofReal 1*v 2 e+ofReal 1*v 3 e=_
    rw [one]; simpa only [Lean.Grind.Semiring.one_mul] using cs e
theorem physicalSourceMass {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (c d : Word n) (apart : ¬equiv G c d) (A : Basis n→ Fin 7→ ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    let xs := qubitIndices n
    let Q := PhysicalProjectionAngles.code half L c d
    let x i := A i 0
    let y i := A i 1
    let e := 1-half*(energy xs Q x+energy xs Q y)
    let v := component (split half L c d) xs x y
    let m i := HighestExteriorOccupation.measure half xs (v i)
    m 0+m 1+m 2+m 3=1 ∧ 0≤ m 3 ∧ m 1+m 2+2*m 3≤2*e ∧ m 3≤ e^2 ∧ 0≤ e := by
  let xs := qubitIndices n
  let Q := PhysicalProjectionAngles.code half L c d
  let P := split half L c d
  let x i := A i 0
  let y i := A i 1
  let e := 1-half*(energy xs Q x+energy xs Q y)
  let v := component P xs x y
  let m i := HighestExteriorOccupation.measure half xs (v i)
  have un (i : Fin 7) : normSum xs (fun j => A j i)=1 := by
    have h := orth i i
    change innerProduct xs (fun j => A j i) (fun j => A j i)=_ at h
    rw [selfProduct,if_pos rfl] at h
    simpa only [re_ofReal,re_one] using congrArg ComplexScalar.re h
  have xy : innerProduct xs x y=0 := (orth 0 1).trans (if_neg (by decide))
  have full : HighestExteriorOccupation.measure half xs (exterior x y)=1 := by
    rw [exteriorMass half h2,un 0,un 1,xy]; simp only [normSq,re_zero,im_zero]; grind only
  have vals := componentValues half L c d x y
  have sums := componentMass half h2 xs P (splitOrthogonal half h2 L c d apart) x y 1 1 1 1
  change HighestExteriorOccupation.measure half xs (HighestExteriorStability.output (fun t i => v i t) 1 1 1 1)=HighestExteriorStability.diagonal (m 0) (m 1) (m 2) (m 3) 1 1 1 1 at sums
  change _=_ ∧ _=_ ∧ HighestExteriorStability.output (fun t i => v i t) 1 1 1 1=exterior x y at vals
  rw [vals.2.2,full] at sums
  unfold HighestExteriorStability.diagonal at sums
  have input := projectedMasses half h2 xs (HyperplaneIncidence.normalsNodup _) qubitIndicesComplete Q
    (PhysicalProjectionAngles.codeProjection half h2 L c d apart) x y (un _) (un _) xy
  change 0≤_ ∧ 0≤_ ∧ 0≤ e ∧ _≤ e^2 ∧ _+2*_=2*e at input
  rw [←vals.1,←vals.2.1] at input
  change 0≤ m 3 ∧ 0≤ m 0 ∧ 0≤ e ∧ m 3≤ e^2 ∧ 1-m 0-m 3+2*m 3=2*e at input
  change m 0+m 1+m 2+m 3=1 ∧ 0≤ m 3 ∧ m 1+m 2+2*m 3≤2*e ∧ m 3≤ e^2 ∧ 0≤ e
  exact ⟨by grind only,input.1,by grind only,input.2.2.2.1,input.2.2.1⟩
end RankSeven.HighestExteriorComponents
end
section
namespace RankSeven.HighestTailTransfer
open Lean.Grind Pauli ComplexScalar SymmetricDefect HighestCodeLocalization HighestExteriorOccupation HighestExteriorComponents
open PhysicalCutCapacities UpperPairLoss UpperPairPfaffian AnticommutingDefect
open WedgeSquareIntertwiner (wedgeSquareColumn)
open HighestExteriorStability (output)
open MixedDefect (oddWords)
open PauliPairContraction (normSum)
open ExteriorCuts (Wedge7 wedges)
open PackingPolynomial (physicalWeights link)
open UpperPairCap (walls)
variable {R α β : Type} [Lean.Grind.CommRing R]
theorem sumPairs {C : Type} [Lean.Grind.CommRing C] (xs : List α) (ys : List β) (f : α×β→ C) :
    sumOver (productIndices xs ys) f=sumOver xs (fun i => sumOver ys (fun j => f (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
def tailColumn {n : Nat} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) (w : Basis n×Basis n→ ComplexScalar R)
    (i j : Fin 5) (p : Word n) :=
  ofReal half*sumOver (fourIndices (qubitIndices n)) (fun t =>
    ComplexScalar.star (w t.1*(A t.2.1 (rest i)*A t.2.2 (rest j)))*wedgeSquareColumn half p t)
def rows (n : Nat) := productIndices (productIndices (List.finRange 5) (List.finRange 5)) (oddWords n)
def transfer {n : Nat} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) (w : Basis n×Basis n→ ComplexScalar R)
    (i : (Fin 5×Fin 5)×Word n) := tailColumn half A w i.1.2 i.1.1 i.2
theorem linear {n : Nat} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) (v : Fin 4→ Basis n×Basis n→ ComplexScalar R)
    (a b c d : R) (r : (Fin 5×Fin 5)×Word n) :
    transfer half A (output (fun t j => v j t) a b c d) r=output (fun t j => transfer half A (v j) t) a b c d r := by
  let xs := fourIndices (qubitIndices n)
  let K (t : Four (Basis n)) := ComplexScalar.star (A t.2.1 (rest r.1.2)*A t.2.2 (rest r.1.1))*wedgeSquareColumn half r.2 t
  let F (j : Fin 4) (t : Four (Basis n)) := ComplexScalar.star (v j t.1)*K t
  have re (u : R) : ComplexScalar.star (ofReal u)=ofReal u := by apply ComplexScalar.ext <;> simp <;> grind only
  have form (w : Basis n×Basis n→ ComplexScalar R) : transfer half A w r=ofReal half*sumOver xs (fun t => ComplexScalar.star (w t.1)*K t) := by
    unfold transfer tailColumn K; congr 1; apply sumOverCongr; intro t; rw [ComplexScalar.star_mul]; grind only
  unfold output; simp only [form]
  have pt (t : Four (Basis n)) : ComplexScalar.star (ofReal a*v 0 t.1+ofReal b*v 1 t.1+ofReal c*v 2 t.1+ofReal d*v 3 t.1)*K t=
      ofReal a*F 0 t+ofReal b*F 1 t+ofReal c*F 2 t+ofReal d*F 3 t := by unfold F; simp only [ComplexScalar.star_add,ComplexScalar.star_mul,re]; grind only
  rw [sumOverCongr xs pt]; simp only [sumOverAdd,←sumOverMulLeft]; unfold F; grind only
theorem waveSwap {n : Nat} (half : R) (h2 : 2*half=1) (p : Word n) (hp : p∈oddWords n)
    (a b c d : Basis n) : wedgeSquareColumn half p ((b,a),c,d)= -wedgeSquareColumn half p ((a,b),c,d) := by
  rw [physicalColumnPfaffian half h2 p hp,physicalColumnPfaffian half h2 p hp,wordSkew p hp a b]; grind only
theorem fullColumn {n : Nat} (half : R) (h2 : 2*half=1) (A : Basis n→ Fin 7→ ComplexScalar R)
    (i j : Fin 5) (p : Word n) (hp : p∈oddWords n) :
    tailColumn half A (exterior (fun t => A t 0) (fun t => A t 1)) i j p=columnCoef half A ((0,1),rest i,rest j) p := by
  let xs := qubitIndices n
  let K (t : Four (Basis n)) := ComplexScalar.star (A t.2.1 (rest i)*A t.2.2 (rest j))*wedgeSquareColumn half p t
  let f (t : Four (Basis n)) := ComplexScalar.star (A t.1.1 0*A t.1.2 1)*K t
  let g (t : Four (Basis n)) := ComplexScalar.star (A t.1.1 1*A t.1.2 0)*K t
  have ex : tailColumn half A (exterior (fun t => A t 0) (fun t => A t 1)) i j p=
      ofReal half*(sumOver (fourIndices xs) f-sumOver (fourIndices xs) g) := by
    unfold tailColumn; rw [←Compression.sumOverSub]; congr 1; apply sumOverCongr; intro t
    unfold exterior f g K
    have sub (a b : ComplexScalar R) : ComplexScalar.star (a-b)=ComplexScalar.star a-ComplexScalar.star b := by apply ComplexScalar.ext <;> simp <;> grind only
    rw [ComplexScalar.star_mul,sub]; grind only
  have swapped : sumOver (fourIndices xs) g= -(sumOver (fourIndices xs) f) := by
    have neg := sumOverMulLeft (fourIndices xs) f (-1)
    rw [show -(sumOver (fourIndices xs) f)=sumOver (fourIndices xs) (fun t => (-1)*f t) by rw [←neg]; grind only]
    unfold fourIndices; simp only [sumPairs]
    rw [sumOverSwap xs xs]
    apply sumOverCongr; intro a; apply sumOverCongr; intro b
    apply sumOverCongr; intro c; apply sumOverCongr; intro d
    change ComplexScalar.star (A b 1*A a 0)*(ComplexScalar.star (A c (rest i)*A d (rest j))*wedgeSquareColumn half p ((b,a),c,d))=_
    rw [waveSwap half h2 p hp,Lean.Grind.CommSemiring.mul_comm (A b 1)]; unfold f K; grind only
  have id : columnCoef half A ((0,1),rest i,rest j) p=sumOver (fourIndices xs) f := by
    change sumOver (fourIndices xs) (fun t => ComplexScalar.star (tensorFour A t ((0,1),rest i,rest j))*wedgeSquareColumn half p t)=_
    apply sumOverCongr; intro t; unfold tensorFour tensor f K; rw [ComplexScalar.star_mul]; grind only
  have h : 2*ofReal half=(1:ComplexScalar R) := by change ofReal (2:R)*ofReal half=ofReal 1; apply ComplexScalar.ext <;> simp [ofReal] <;> grind only
  rw [ex,id,swapped]; grind only
private theorem wallList : wedges.filter (fun w => PackingDual.occupied w 0 && PackingDual.occupied w 1)=walls := by decide
private theorem filterSum {C α : Type} [Lean.Grind.CommRing C] (xs : List α) (h : α→ Bool) (f : α→ C) :
    sumOver xs (fun i => if h i then f i else 0)=sumOver (xs.filter h) f := by
  induction xs with
  | nil => rfl
  | cons a tail ih => cases b : h a <;> simp [sumOver,b] at ih ⊢ <;> grind only
private theorem zeros {C α : Type} [Lean.Grind.CommRing C] (xs : List α) : sumOver xs (fun _ => (0:C))=0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => change 0+sumOver as _=0; rw [ih]; grind only
private theorem wallSum (x : Wedge7→ R) : link x 0 1=sumOver walls x :=
  (filterSum wedges _ _).trans (congrArg (fun ws => sumOver ws x) wallList)
private theorem offDiagonal (g : Fin 5→ Fin 5→ R) (diag : ∀ i,g i i=0) (flip : ∀ i j,g j i=g i j) :
    sumOver (List.finRange 5) (fun j => sumOver (List.finRange 5) (fun i => g i j)) =
      2*(g 0 1+(g 0 2+(g 0 3+(g 0 4+(g 1 2+(g 1 3+(g 1 4+(g 2 3+(g 2 4+(g 3 4+(0))))))))))) := by
  change (g 0 0+(g 1 0+(g 2 0+(g 3 0+(g 4 0+(0))))))+((g 0 1+(g 1 1+(g 2 1+(g 3 1+(g 4 1+(0))))))+((g 0 2+(g 1 2+(g 2 2+(g 3 2+(g 4 2+(0))))))+((g 0 3+(g 1 3+(g 2 3+(g 3 3+(g 4 3+(0))))))+((g 0 4+(g 1 4+(g 2 4+(g 3 4+(g 4 4+(0))))))+(0))))) = _
  rw [diag 0,diag 1,diag 2,diag 3,diag 4,flip 0 1,flip 0 2,flip 0 3,flip 0 4,flip 1 2,flip 1 3,flip 1 4,flip 2 3,flip 2 4,flip 3 4]; grind only
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem orderedColumns {n} (half : R) (unit : 2*half=1) (A : Basis n→ Fin 7→ ComplexScalar R) :
    sumOver (List.finRange 5) (fun j => sumOver (List.finRange 5) (fun i => rowMass half A ((0,1),rest i,rest j)))=
      2*sumOver walls (fun w => rowMass half A (FrameExteriorSector.sourceTuple w)) := by
  let g i j := rowMass half A ((0,1),rest i,rest j)
  have flip (i j : Fin 5) : g j i=g i j := by
    apply sumCongrMem
    intro p hp
    change normSq (columnCoef half A ((0,1),rest j,rest i) p)=_
    rw [anchoredSkew half unit A p hp]
    simp only [normSq,re_neg,im_neg]; grind only
  have diag (i : Fin 5) : g i i=0 := by
    have zero (p : Word n) (hp : p∈MixedDefect.oddWords n) : columnCoef half A ((0,1),rest i,rest i) p=0 := by
      have skew := anchoredSkew half unit A p hp (rest i) (rest i)
      have re := congrArg ComplexScalar.re skew; have im := congrArg ComplexScalar.im skew
      apply ComplexScalar.ext <;> simp only [re_neg,im_neg,re_zero,im_zero] at * <;> grind only
    change sumOver (MixedDefect.oddWords n) _=0
    rw [sumCongrMem _ _ (fun _ => (0:R)) (fun p hp => by rw [zero p hp]; simp [normSq]; grind only),zeros]
  exact offDiagonal g diag flip
theorem fullTransfer (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar R) :
    normSum (rows (k+3)) (transfer half A (exterior (fun t => A t 0) (fun t => A t 1)))=
      (3*(4*half^(k+3)))*link (physicalWeights half h2 k A) 0 1 := by
  let n := k+3
  let es := List.finRange 5
  let w := exterior (fun t => A t 0) (fun t => A t 1)
  have f (j i : Fin 5) : sumOver (oddWords n) (fun p => normSq (tailColumn half A w i j p))=rowMass half A ((0,1),rest i,rest j) := by
    apply sumCongrMem; intro p hp; rw [fullColumn half h2 A i j p hp]
  change sumOver (rows n) (fun r => normSq (transfer half A w r))=_
  unfold rows; simp only [sumPairs,transfer,f]
  rw [orderedColumns half h2 A,wallSum]
  have price (s : Wedge7) := coordinateMass half h2 k A s
  rw [sumOverMulLeft,sumOverMulLeft]
  apply sumOverCongr; intro s; exact price s
theorem componentTransfer (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar R)
    {G : HeavyPauliGroup.MaximalFamily (k+3)} (L : StabilizerCharacterBasis.Lift G) (c d : Word (k+3)) :
    let v := component (HighestExteriorComponents.split half L c d) (qubitIndices (k+3)) (fun t => A t 0) (fun t => A t 1)
    let z t i := transfer half A (v i) t
    normSum (rows (k+3)) (output z 1 1 1 1)=
      (3*(4*half^(k+3)))*link (physicalWeights half h2 k A) 0 1 := by
  let v := component (HighestExteriorComponents.split half L c d) (qubitIndices (k+3)) (fun t => A t 0) (fun t => A t 1)
  have e := (componentValues half L c d (fun t => A t 0) (fun t => A t 1)).2.2
  have eq := funext (linear half A v 1 1 1 1)
  rw [e] at eq
  dsimp only; rw [←eq]; exact fullTransfer half h2 k A
end RankSeven.HighestTailTransfer
end

section
namespace RankSeven.HighestOneHoleGram
open Lean.Grind Pauli ComplexScalar SymmetricDefect HighestTailTransfer
open PhysicalCutCapacities HighestCosetFourier GenericExteriorKernel FourCopySectors
open PauliPairContraction (normSum)
open ExteriorPauliBase (oddPermutation)
open WedgeSquareIntertwiner (wedgeSquareColumn)
open MixedDefect (oddWords)
variable {R α β : Type} [Lean.Grind.CommRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
def evaluation (xs : List α) (z : α→ ComplexScalar R) (K : α→α→ ComplexScalar R) :=
  sumOver xs (fun a => sumOver xs (fun b => ComplexScalar.star (z a)*K a b*z b))
private theorem reSum (xs : List α) (f : α→ ComplexScalar R) : (sumOver xs f).re=sumOver xs (fun i => (f i).re) := (realSum _ _).1
private def coef {α β : Type} (xs : List α) (z : α → ComplexScalar R) (F : α → β → ComplexScalar R) (p : β) :=
  sumOver xs (fun a => ComplexScalar.star (z a)*F a p)
private theorem pullGram {α β : Type} (xs : List α) (os : List β)
    (z : α → ComplexScalar R) (F : α → β → ComplexScalar R) (K : α → α → ComplexScalar R)
    (rel : ∀ a b,2*sumOver os (fun p => F a p*ComplexScalar.star (F b p))=3*K a b) :
    2*sumOver os (fun p => normSq (coef xs z F p))=3*(evaluation xs z K).re := by
  have e : 2*sumOver os (fun p => coef xs z F p*ComplexScalar.star (coef xs z F p))=3*evaluation xs z K := by
    unfold coef evaluation
    simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulRight,sumOverMulLeft]
    conv => lhs; arg 2; intro p; rw [sumOverSwap xs xs]
    rw [sumOverSwap os xs]
    apply sumOverCongr; intro a
    rw [sumOverSwap os xs]; apply sumOverCongr; intro b
    have g := congrArg (fun w => ComplexScalar.star (z a)*w*z b) (rel a b)
    change ComplexScalar.star (z a)*(2*sumOver os _)*z b=_ at g
    rw [sumOverMulLeft,sumOverMulLeft,sumOverMulRight] at g
    refine (sumOverCongr os (g:=fun p => ComplexScalar.star (z a)*(2*(F a p*ComplexScalar.star (F b p)))*z b) (fun p => ?_)).trans ?_
    · grind only
    · rw [g]; grind only
  have re := congrArg ComplexScalar.re e
  change (ofReal (2:R)*_).re=(ofReal (3:R)*_).re at re
  have er (d : R) (u : ComplexScalar R) : (ofReal d*u).re=d*u.re := by simp [re_mul,ofReal]; grind only
  rw [er,er,reSum] at re
  have diag (p : β) : (coef xs z F p*ComplexScalar.star (coef xs z F p)).re=normSq (coef xs z F p) := by
    rw [Lean.Grind.CommSemiring.mul_comm,re_star_mul_self]
  rw [sumOverCongr _ diag] at re
  grind only
def contracted {n : Nat} (half : R) (z : Triple (Basis n)→ ComplexScalar R) (t : Basis n) (p : Word n) :=
  coef (triples (qubitIndices n)) z (fun s p => wedgeSquareColumn half p (extend s t)) p
theorem oneHoleIdentity {n : Nat} (half : R) (h2 : 2*half=1) (z : Triple (Basis n)→ ComplexScalar R) :
    2*sumOver (oddWords n) (fun p => sumOver (qubitIndices n) (fun t => normSq (contracted half z t p)))=
    (3*(4*half^n))*(evaluation (triples (qubitIndices n)) z tripleAlt).re := by
  let xs := qubitIndices n
  let ts := triples xs
  let T := exteriorKernel (n:=n) (imaginaryUnit (R:=R)) (ofReal half)
  have hh : 2*ofReal half=(1:ComplexScalar R) := by
    change ofReal (2:R)*ofReal half=ofReal 1; apply ComplexScalar.ext <;> simp <;> grind only
  have occ (t : Basis n) : 2*sumOver (oddWords n) (fun p => normSq (contracted half z t p))=
      3*(evaluation ts z (fun a b => T (extend a t) (extend b t))).re :=
    pullGram ts (oddWords n) z _ _ (fun a b => WedgeSquareIntertwiner.physicalWedgeSquareGram half h2 _ _)
  have total : sumOver xs (fun t => evaluation ts z (fun a b => T (extend a t) (extend b t)))=
      ofReal (4*half^n)*evaluation ts z tripleAlt := by
    unfold evaluation; rw [sumOverSwap xs ts]
    conv => lhs; arg 2; intro a; rw [sumOverSwap xs ts]
    simp only [←sumOverMulRight,←sumOverMulLeft]
    have marginal (a b : Triple (Basis n)) : sumOver xs (fun t => T (extend a t) (extend b t))=
        4*ofReal half^n*tripleAlt a b := oneHoleResolution imaginaryUnit (ofReal half) imaginaryUnit_fourth hh a b
    have factor (a b : Triple (Basis n)) : ComplexScalar.star (z a)*(4*ofReal half^n*tripleAlt a b)*z b=
      (4*ofReal half^n)*(ComplexScalar.star (z a)*tripleAlt a b*z b) := by grind only
    simp only [marginal,factor,←sumOverMulLeft]
    have real : 4*ofReal half^n=ofReal (4*half^n) := by
      rw [←PhysicalPairedReduction.realEmbeddingPow]
      change ofReal (4:R)*ofReal (half^n)=ofReal (4*half^n); apply ComplexScalar.ext <;> simp <;> grind only
    rw [real]
  rw [sumOverSwap,sumOverMulLeft,sumOverCongr xs occ,←sumOverMulLeft,←reSum,total]
  simp only [re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul]; grind only
def tripleSource (w : α×α→ ComplexScalar R) (y : α→ ComplexScalar R) (b : Triple α) := w b.1*y b.2
private theorem nodup3 (xs : List α) (nd : xs.Nodup) : (triples xs).Nodup :=
  HyperplaneInduction.pairsNodup _ _ (HyperplaneInduction.pairsNodup _ _ nd nd) nd
private theorem full3 (xs : List α) (full : ∀i,i∈xs) (u : Triple α) : u∈triples xs := by
  change u∈(productIndices xs xs).flatMap (fun a => xs.map (fun b => (a,b)))
  exact List.mem_flatMap.mpr ⟨u.1,HyperplaneInduction.pairMember (full _) (full _),List.mem_map.mpr ⟨u.2,full _,rfl⟩⟩
private theorem byPerm [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (z : Triple α→ ComplexScalar R) :
    evaluation (triples xs) z tripleAlt=
    sumOver (triples xs) (fun b => (sumOver triplePerms (fun p => signed (oddPermutation p) (ComplexScalar.star (z (permute b p)))))*z b) := by
  let ts := triples xs
  let S (p : Perm) := signed (oddPermutation p) (1:ComplexScalar R)
  let D (a b : Triple α) (p : Perm) := if a=permute b p then S p else 0
  change sumOver ts (fun a => sumOver ts (fun b => ComplexScalar.star (z a)*(sumOver triplePerms (D a b))*z b))=_
  simp only [sumOverMulLeft,sumOverMulRight]
  rw [sumOverSwap ts ts]
  apply sumOverCongr; intro b; rw [sumOverSwap]
  apply sumOverCongr; intro p
  have hit := ExteriorPauliBase.sumOnIndex ts (permute b p) (fun a => S p*ComplexScalar.star (z a)*z b) (nodup3 xs nd) (full3 xs full _)
  have eq (a : Triple α) : ComplexScalar.star (z a)*D a b p*z b=(if permute b p=a then S p*ComplexScalar.star (z a)*z b else 0) := by
    unfold D; by_cases h : a=permute b p <;> simp [h,Ne.symm] <;> grind only
  rw [sumOverCongr ts eq,hit]
  unfold S signed; split <;> grind only
private theorem permRow (w : α×α→ ComplexScalar R) (sk : ∀i j,w (j,i)= -w (i,j)) (y : α→ ComplexScalar R) (a b c : α) :
    sumOver triplePerms (fun p => signed (oddPermutation p) (ComplexScalar.star (tripleSource w y (permute ((a,b),c) p))))=
      2*(ComplexScalar.star (w (a,b)*y c)-ComplexScalar.star (w (a,c)*y b)+ComplexScalar.star (w (b,c)*y a)) := by
  change ComplexScalar.star (w (a,b)*y c)+(-ComplexScalar.star (w (a,c)*y b)+(-ComplexScalar.star (w (b,a)*y c)+(ComplexScalar.star (w (b,c)*y a)+(ComplexScalar.star (w (c,a)*y b)+(-ComplexScalar.star (w (c,b)*y a)+0)))))=_
  rw [sk a b,sk a c,sk b c]
  have neg (x : ComplexScalar R) : ComplexScalar.star (-x)= -ComplexScalar.star x := by apply ComplexScalar.ext <;> simp <;> grind only
  simp only [Lean.Grind.Ring.neg_mul,neg]; grind only
theorem tripleMassIdentity [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (w : α×α→ ComplexScalar R)
    (sk : ∀i j,w (j,i)= -w (i,j)) (y : α→ ComplexScalar R) :
    let contraction (a : α) := sumOver xs (fun b => w (a,b)*ComplexScalar.star (y b))
    (evaluation (triples xs) (tripleSource w y) tripleAlt).re=
      2*(normSum (productIndices xs xs) w*normSum xs y)-4*normSum xs contraction := by
  let es := productIndices xs xs
  let ts := triples xs
  let z := tripleSource w y
  let A (q : Triple α) := ComplexScalar.star (w q.1*y q.2)*z q
  let B (q : Triple α) := ComplexScalar.star (w (q.1.1,q.2)*y q.1.2)*z q
  let D (q : Triple α) := ComplexScalar.star (w (q.1.2,q.2)*y q.1.1)*z q
  let u (a : α) := sumOver xs (fun b => w (a,b)*ComplexScalar.star (y b))
  have perm := byPerm xs nd full z
  have pt (q : Triple α) :
      (sumOver triplePerms (fun p => signed (oddPermutation p) (ComplexScalar.star (z (permute q p)))))*z q=2*(A q-B q+D q) := by
    rcases q with ⟨⟨a,b⟩,c⟩; change (sumOver triplePerms _)*z _=_
    rw [permRow w sk y a b c]; unfold A B D; grind only
  rw [sumOverCongr _ pt,←sumOverMulLeft,sumOverAdd,Compression.sumOverSub] at perm
  have flip : sumOver ts D= -sumOver ts B := by
    have f := sumOverMulLeft ts B (-1)
    rw [show -sumOver ts B=sumOver ts (fun t => (-1)*B t) by rw [←f]; grind only]
    unfold ts triples; simp only [HighestTailTransfer.sumPairs]; rw [sumOverSwap xs xs]
    apply sumOverCongr; intro a; apply sumOverCongr; intro b; apply sumOverCongr; intro c
    change ComplexScalar.star (w (a,c)*y b)*(w (b,a)*y c)=(-1)*(ComplexScalar.star (w (a,c)*y b)*(w (a,b)*y c))
    rw [sk a b]; grind only
  have contracted : sumOver ts B=ofReal (normSum xs u) := by
    rw [←HighestExteriorOccupation.selfProduct xs u]
    unfold ts triples HighestCodeLocalization.innerProduct; simp only [HighestTailTransfer.sumPairs]
    apply sumOverCongr; intro a; unfold u
    simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulRight,sumOverMulLeft]
    apply sumOverCongr; intro b; apply sumOverCongr; intro c
    change ComplexScalar.star (w (a,c)*y b)*(w (a,b)*y c)=_
    rw [ComplexScalar.star_mul]; grind only
  have atomic : sumOver ts A=ofReal (normSum es w)*ofReal (normSum xs y) := by
    rw [←HighestExteriorOccupation.selfProduct es w,←HighestExteriorOccupation.selfProduct xs y]
    unfold HighestCodeLocalization.innerProduct; rw [sumOverMulRight]
    unfold ts triples; rw [HighestTailTransfer.sumPairs]; apply sumOverCongr; intro e; rw [sumOverMulLeft]
    apply sumOverCongr; intro c; change ComplexScalar.star (w e*y c)*(w e*y c)=_; rw [ComplexScalar.star_mul]; grind only
  change evaluation ts z tripleAlt=2*(sumOver ts A-sumOver ts B+sumOver ts D) at perm
  rw [flip,atomic,contracted] at perm
  have rr := congrArg ComplexScalar.re perm
  change (evaluation ts z tripleAlt).re=2*(normSum es w*normSum xs y)-4*normSum xs u
  have two : (2:ComplexScalar R)=1+1 := by grind only
  rw [two] at rr
  simp only [re_add,im_add,re_sub,im_sub,re_neg,im_neg,re_mul,im_mul,re_one,im_one,re_ofReal,im_ofReal] at rr
  grind only
theorem oneHoleBound [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    {n : Nat} (half : R) (h2 : 2*half=1) (w : Basis n×Basis n→ ComplexScalar R) (sk : ∀i j,w (j,i)= -w (i,j))
    (y : Basis n→ ComplexScalar R) (uy : normSum (qubitIndices n) y=1) :
    2*sumOver (oddWords n) (fun p => sumOver (qubitIndices n) (fun t => normSq (contracted half (tripleSource w y) t p)))≤
    (3*(4*half^n))*(2*normSum (productIndices (qubitIndices n) (qubitIndices n)) w) := by
  let xs := qubitIndices n
  rw [oneHoleIdentity half h2,tripleMassIdentity xs (HyperplaneIncidence.normalsNodup _) qubitIndicesComplete w sk y,uy,Lean.Grind.Semiring.mul_one]
  have pos (k : Nat) : 0≤ half^k := by
    have one := Lean.Grind.OrderedRing.zero_lt_one (R:=R)
    induction k with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; grind only
    | succ i ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by grind only)
  have p := pos n
  have non := Compression.sumOverNonnegative xs (fun a => normSq (sumOver xs (fun b => w (a,b)*ComplexScalar.star (y b)))) (fun a _ => normSq_nonnegative _)
  apply Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left _ (by grind only)
  unfold normSum; grind only
end RankSeven.HighestOneHoleGram
end
section
namespace RankSeven.HighestTransferBound
open Lean.Grind Pauli ComplexScalar SymmetricDefect PhysicalCutCapacities HighestOneHoleGram HighestTailTransfer
open HighestCodeLocalization HighestExteriorOccupation HighestExteriorComponents
open PauliPairContraction (normSum)
open PhysicalCompressionEffect (OrthonormalFrame)
open UpperPairLoss (rest)
open MixedDefect (oddWords)
open WedgeSquareIntertwiner (wedgeSquareColumn)
variable {R α : Type} [Lean.Grind.CommRing R]
theorem factored {n : Nat} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) (w : Basis n×Basis n→ ComplexScalar R) (i j : Fin 5) (p : Word n) :
    tailColumn half A w i j p=ofReal half*sumOver (qubitIndices n) (fun t => ComplexScalar.star (A t (rest j))*
      contracted half (tripleSource w (fun t => A t (rest i))) t p) := by
  let xs := qubitIndices n
  let ps := productIndices xs xs
  let F (t : Four (Basis n)) := wedgeSquareColumn half p t
  change ofReal half*sumOver (productIndices ps ps) (fun t => ComplexScalar.star (w t.1*(A t.2.1 (rest i)*A t.2.2 (rest j)))*F t)=
    ofReal half*sumOver xs (fun t => ComplexScalar.star (A t (rest j))*sumOver (productIndices ps xs) (fun u => ComplexScalar.star (w u.1*A u.2 (rest i))*F (extend u t)))
  congr 1
  rw [HighestTailTransfer.sumPairs]; simp only [HighestTailTransfer.sumPairs,sumOverMulLeft]
  rw [sumOverSwap xs ps]
  apply sumOverCongr; intro ab
  change sumOver (productIndices xs xs) _=_
  rw [HighestTailTransfer.sumPairs,sumOverSwap xs xs]
  apply sumOverCongr; intro t; apply sumOverCongr; intro c
  simp only [ComplexScalar.star_mul,extend]; grind only
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem sumLE (xs : List α) (f g : α→ R) (h : ∀i∈xs,f i≤ g i) : sumOver xs f≤ sumOver xs g := by
  have e := Compression.sumOverNonnegative xs (fun i => g i-f i) (fun i hi => by have := h i hi; grind only)
  rw [Compression.sumOverSub] at e; grind only
theorem oneTail {n : Nat} (half : R) (h2 : 2*half=1) (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A)
    (w : Basis n×Basis n→ ComplexScalar R) (sk : ∀i j,w (j,i)= -w (i,j)) (i : Fin 5) :
    2*sumOver (oddWords n) (fun p => sumOver (List.finRange 5) (fun j => normSq (tailColumn half A w i j p)))≤
      (3*(4*half^n))*HighestExteriorOccupation.measure half (qubitIndices n) w := by
  let xs := qubitIndices n
  let es := List.finRange 5
  let os := oddWords n
  let B t j := A t (rest j)
  let V t p := contracted half (tripleSource w (fun t => B t i)) t p
  have ort (j l : Fin 5) : sumOver xs (fun t => ComplexScalar.star (B t j)*B t l)=if j=l then 1 else 0 := by
    change sumOver xs (fun t => ComplexScalar.star (A t (rest j))*A t (rest l))=_
    have inj (a b : Fin 5) : rest a=rest b ↔ a=b := by
      constructor
      · intro eq; apply Fin.ext; have g := congrArg Fin.val eq; dsimp only [rest] at g; omega
      · intro eq; rw [eq]
    rw [orth]; by_cases h : j=l <;> simp [h,inj]
  have u : normSum xs (fun t => B t i)=1 := by
    have e := ort i i
    change innerProduct xs (fun t => B t i) (fun t => B t i)=_ at e
    rw [selfProduct,if_pos rfl] at e; simpa only [re_ofReal,re_one] using congrArg ComplexScalar.re e
  have cmp (p : Word n) : sumOver es (fun j => normSq (tailColumn half A w i j p))≤
      half^2*sumOver xs (fun t => normSq (V t p)) := by
    have bv := frameBessel es xs (List.nodup_finRange _) List.mem_finRange B ort (fun t => V t p)
    have fac (j : Fin 5) : normSq (tailColumn half A w i j p)=half^2*normSq (sumOver xs (fun t => ComplexScalar.star (B t j)*V t p)) := by
      rw [factored,normSq_mul,normSq_ofReal]
    rw [sumOverCongr _ fac,←sumOverMulLeft]; exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left bv (squareNonnegative half)
  have le := sumLE os _ _ (fun p _ => cmp p)
  rw [←sumOverMulLeft] at le
  have oh := oneHoleBound half h2 w sk (fun t => B t i) u
  change 2*sumOver os (fun p => sumOver xs (fun t => normSq (V t p)))≤(3*(4*half^n))*(2*normSum (productIndices xs xs) w) at oh
  have bound := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left oh (squareNonnegative half)
  let M := sumOver os (fun p => sumOver es (fun j => normSq (tailColumn half A w i j p)))
  let T := sumOver os (fun p => sumOver xs (fun t => normSq (V t p)))
  let q := 3*(4*half^n)
  let N := normSum (productIndices xs xs) w
  change M≤ half^2*T at le
  change half^2*(2*T)≤ half^2*(q*(2*N)) at bound
  have id : half^2*(q*(2*N))=q*(half*N) := by grind only
  rw [id] at bound
  change 2*M≤ q*(half*N)
  have dbl := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left le (show (0:R)≤2 by have := Lean.Grind.OrderedRing.zero_lt_one (R:=R); grind only)
  exact Std.le_trans dbl (show 2*(half^2*T)≤ q*(half*N) by rw [show 2*(half^2*T)=half^2*(2*T) by grind only]; exact bound)
theorem allTails {n : Nat} (half : R) (h2 : 2*half=1) (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A)
    (w : Basis n×Basis n→ ComplexScalar R) (sk : ∀i j,w (j,i)= -w (i,j)) :
    2*normSum (rows n) (transfer half A w)≤5*(3*(4*half^n))*HighestExteriorOccupation.measure half (qubitIndices n) w := by
  let es := List.finRange 5
  let os := oddWords n
  let m i j p := normSq (tailColumn half A w i j p)
  let C := (3*(4*half^n))*HighestExteriorOccupation.measure half (qubitIndices n) w
  have bound := sumLE es (fun i => 2*sumOver os (fun p => sumOver es (fun j => m i j p))) (fun _ => C)
    (fun i _ => oneTail half h2 A orth w sk i)
  have cross : normSum (rows n) (transfer half A w)=sumOver es (fun i => sumOver os (fun p => sumOver es (fun j => m i j p))) := by
    unfold normSum rows transfer; simp only [HighestTailTransfer.sumPairs]; rw [sumOverSwap es es]
    apply sumOverCongr; intro i; rw [sumOverSwap es os]
  rw [←sumOverMulLeft,←cross] at bound
  change 2*normSum (rows n) (transfer half A w)≤ C+(C+(C+(C+(C+0)))) at bound
  change 2*normSum (rows n) (transfer half A w)≤5*(3*(4*half^n))*HighestExteriorOccupation.measure half (qubitIndices n) w
  unfold C at bound; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem componentSkew (P : Fin 3→ SlaterUnionBound.Mx α R) (xs : List α) (x y : α→ ComplexScalar R) (r : Fin 4) (i j : α) :
    component P xs x y r (j,i)= -component P xs x y r (i,j) := by
  have neg := sumOverMulLeft (sectors r) (fun p => exterior (PauliPairContraction.image xs (P p.1) x) (PauliPairContraction.image xs (P p.2) y) (i,j)) (-1)
  unfold component; rw [show -(sumOver (sectors r) _)=(-1)*(sumOver (sectors r) (fun p => exterior (PauliPairContraction.image xs (P p.1) x) (PauliPairContraction.image xs (P p.2) y) (i,j))) by grind only,neg]
  apply sumOverCongr; intro p; unfold exterior; grind only
theorem componentUpper {n : Nat} (half : R) (h2 : 2*half=1) (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A)
    {G : HeavyPauliGroup.MaximalFamily n} (L : StabilizerCharacterBasis.Lift G) (c d : Word n) (apart : ¬StabilizerCosetTransform.equiv G c d)
    (a b f g : R) :
    let xs := qubitIndices n
    let v := component (HighestExteriorComponents.split half L c d) xs (fun t => A t 0) (fun t => A t 1)
    let m i := HighestExteriorOccupation.measure half xs (v i)
    let z t i := transfer half A (v i) t
    2*normSum (rows n) (HighestExteriorStability.output z a b f g)≤
      5*(3*(4*half^n))*HighestExteriorStability.diagonal (m 0) (m 1) (m 2) (m 3) a b f g := by
  let xs := qubitIndices n
  let P := HighestExteriorComponents.split half L c d
  let v := component P xs (fun t => A t 0) (fun t => A t 1)
  let w := HighestExteriorStability.output (fun t j => v j t) a b f g
  have sk (i j : Basis n) : w (j,i)= -w (i,j) := by
    have s (r : Fin 4) : v r (j,i)= -v r (i,j) := componentSkew _ _ _ _ _ _ _
    unfold w HighestExteriorStability.output; simp only [s]; grind only
  have e := allTails half h2 A orth w sk
  have src := componentMass half h2 xs P (splitOrthogonal half h2 L c d apart) (fun t => A t 0) (fun t => A t 1) a b f g
  change HighestExteriorOccupation.measure half xs w=_ at src
  rw [src] at e
  have t := funext (linear half A v a b f g)
  change transfer half A w=_ at t
  rwa [t] at e
end RankSeven.HighestTransferBound
end
section
namespace RankSeven.HighestAnchorReduction
open Lean.Grind Pauli ComplexScalar HighestCodeLocalization HighestExteriorOccupation HighestExteriorComponents
open FiniteProjectionAngles SlaterUnionBound HighestTailTransfer HighestTransferBound HighestExteriorStability
open HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open PhysicalCompressionEffect (OrthonormalFrame)
open PauliPairContraction (normSum)
open WeightedProbeShift (physicalPayment)
open PackingPolynomial (physicalWeights link)
open UpperFrameTrace (highExcess)
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
def anchorTests {n : Nat} (half : F) (A : Basis n→ Fin 7→ ComplexScalar F)
    {G : MaximalFamily n} (L : Lift G) (c d : Word n) : Prop :=
  let xs := qubitIndices n
  let v := component (HighestExteriorComponents.split half L c d) xs (fun t => A t 0) (fun t => A t 1)
  let m i := HighestExteriorOccupation.measure half xs (v i)
  let z t i := transfer half A (v i) t
  let q := 3*(4*half^n)
  normSum (rows n) (output z 1 2 0 0)≤2*q*diagonal (m 0) (m 1) (m 2) (m 3) 1 2 0 0 ∧
  normSum (rows n) (output z 1 0 2 0)≤2*q*diagonal (m 0) (m 1) (m 2) (m 3) 1 0 2 0
theorem forCode (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar F)
    (orth : OrthonormalFrame A) {G : MaximalFamily (k+3)} (L : Lift G) (c d : Word (k+3)) (dif : ¬equiv G c d)
    (tests : anchorTests half A L c d)
    (sm : let xs := qubitIndices (k+3); let Q := PhysicalProjectionAngles.code half L c d
          14*(1-half*(energy xs Q (fun t => A t 0)+energy xs Q (fun t => A t 1)))≤5) :
    let xs := qubitIndices (k+3)
    let Q := PhysicalProjectionAngles.code half L c d
    let e := 1-half*(energy xs Q (fun t => A t 0)+energy xs Q (fun t => A t 1))
    2*highExcess (physicalWeights half h2 k A)≤13*e-7*e^2 := by
  let n := k+3
  let xs := qubitIndices n
  let Q := PhysicalProjectionAngles.code half L c d
  let e := 1-half*(energy xs Q (fun t => A t 0)+energy xs Q (fun t => A t 1))
  let v := component (HighestExteriorComponents.split half L c d) xs (fun t => A t 0) (fun t => A t 1)
  let m i := HighestExteriorOccupation.measure half xs (v i)
  let z t i := transfer half A (v i) t
  let q := 3*(4*half^n)
  let s := q⁻¹
  let D := diagonal (m 0) (m 1) (m 2) (m 3)
  have hn : 0< half := by have := Lean.Grind.OrderedRing.zero_lt_one (R:=F); grind only
  have pow (r : Nat) : 0< half^r := by
    induction r with | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_lt_one | succ r ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_pos ih hn
  have qp : 0< q := by unfold q; have := pow n; grind only
  have inv : q*s=1 := Lean.Grind.Field.mul_inv_cancel (show q≠0 by grind only)
  have sn : 0≤ s := by
    by_cases ok : 0≤ s
    · exact ok
    · have bad := Lean.Grind.OrderedRing.mul_pos qp (show 0< -s by grind only)
      grind only
  have inequality (x y b : F) (e : x≤ b*q*y) : s*x≤ b*y := by
    have pr := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left e sn
    have id : s*(b*q*y)=b*y := by grind only
    rwa [id] at pr
  have bnd (a b c' d' : F) : 2*(s*normSum (rows n) (output z a b c' d'))≤5*D a b c' d' := by
    have bound := componentUpper half h2 A orth L c d dif a b c' d'
    change 2*normSum (rows n) (output z a b c' d')≤5*q*D a b c' d' at bound
    have h := inequality _ _ _ bound; grind only
  change normSum (rows n) (output z 1 2 0 0)≤2*q*D 1 2 0 0 ∧ normSum (rows n) (output z 1 0 2 0)≤2*q*D 1 0 2 0 at tests
  have src := physicalSourceMass half h2 L c d dif A orth
  change m 0+m 1+m 2+m 3=1 ∧ 0≤ m 3 ∧ m 1+m 2+2*m 3≤2*e ∧ m 3≤ e^2 ∧ 0≤ e at src
  obtain ⟨all,nn,single,last,en⟩ := src
  have paid := componentStability (rows n) s sn z (m 0) (m 1) (m 2) (m 3) e bnd
    (inequality _ _ _ tests.1) (inequality _ _ _ tests.2) all nn single last en sm
  have linkEq := componentTransfer half h2 k A L c d
  change normSum (rows n) (output z 1 1 1 1)=q*link (physicalWeights half h2 k A) 0 1 at linkEq
  rw [linkEq,←Lean.Grind.Semiring.mul_assoc s q,Lean.Grind.CommSemiring.mul_comm s q,inv,Lean.Grind.Semiring.one_mul] at paid
  exact paid
theorem physicalHighest (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar F)
    (mu : Fin 7→ F) (orth : OrthonormalFrame A)
    (anchors : ∀{G : MaximalFamily (k+3)} (L : Lift G) (c d : Word (k+3)), ¬equiv G c d → anchorTests half A L c d) :
    10*highExcess (physicalWeights half h2 k A)≤21*(physicalPayment half h2 k A mu).kappaOne := by
  let K := (physicalPayment half h2 k A mu).kappaOne
  by_cases large : 10≤63*K
  · exact HighestAnchorSelection.largeGram half h2 k A mu orth large
  · obtain ⟨G,L,c,d,dif,unit,near,price⟩ := HighestPhysicalConcentration.physicalStabilizerPlane half h2 k A mu orth (by change 63*K≤10; grind only)
    let xs := qubitIndices (k+3)
    let Q := PhysicalProjectionAngles.code half L c d
    let E := energy xs Q (fun t => A t 0)+energy xs Q (fun t => A t 1)
    let e := 1-half*E
    change E≤2 at unit; change 947<500*E at near; change 130*(2-E)-35*(2-E)^2≤84*K at price
    have eq : 2*e=2-E := by unfold e; grind only
    have paid := forCode half h2 k A orth L c d dif (anchors L c d dif) (by change 14*e≤5; grind only)
    change 2*highExcess (physicalWeights half h2 k A)≤13*e-7*e^2 at paid
    change 10*highExcess (physicalWeights half h2 k A)≤21*K
    rw [←eq] at price
    grind only
end RankSeven.HighestAnchorReduction
end
section
namespace RankSeven.HighestStabilizerLine
open Lean.Grind Pauli ComplexScalar SymmetricDefect HighestCodeLocalization HighestCosetFourier HighestExteriorOccupation
open FiniteProjectionAngles SlaterUnionBound
open PauliPairContraction (normSum image)
open PhysicalPairedReduction (dagger)
open HeavyPauliGroup StabilizerCharacterBasis
variable {R α : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem entryLE (xs : List α) (f : α→ R) (hn : ∀i,0≤ f i) (i : α) (hi : i∈xs) : f i≤ sumOver xs f := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change f i≤ f a+sumOver xs f
    rcases List.mem_cons.mp hi with rfl|hi
    · have s := Compression.sumOverNonnegative xs f (fun j _ => hn j); grind only
    · have s := ih hi; have p := hn a; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem columnIP (xs : List α) (P : Mx α R) (p : Projection xs P) (i j : α) :
    innerProduct xs (fun a => P a i) (fun a => P a j)=P i j := by
  have eq : matMul xs (dagger P) P=P := by rw [p.herm,p.square]
  exact congrFun (congrFun eq i) j
theorem projectionMinors (half : R) (h2 : 2*half=1) (xs : List α) (full : ∀i,i∈xs)
    (P : Mx α R) (p : Projection xs P) (tr : trace xs P=1) (i j a b : α) :
    P a i*P b j=P a j*P b i := by
  let col i := fun a => P a i
  let es := productIndices xs xs
  let mass i j := HighestExteriorOccupation.measure half xs (exterior (col i) (col j))
  let u i := (P i i).re
  have diag (i : α) : normSum xs (col i)=u i := by
    have h := columnIP xs P p i i; rw [selfProduct] at h
    exact congrArg ComplexScalar.re h
  have loc (i j : α) : mass i j=u i*u j-normSq (P i j) := by
    unfold mass; rw [exteriorMass half h2,diag,diag,columnIP xs P p]
  have norm : sumOver xs u=1 := by
    have h := congrArg ComplexScalar.re tr
    simpa only [trace,(realSum _ _).1,re_one,u] using h
  have byrow (j : α) : sumOver xs (fun i => normSq (P i j))=u j := diag j
  have total : sumOver xs (fun i => sumOver xs (mass i))=0 := by
    change sumOver xs (fun i => sumOver xs (fun j => mass i j))=0
    simp only [loc,Compression.sumOverSub,←sumOverMulLeft,norm]
    rw [sumOverSwap xs xs,sumOverCongr xs byrow]
    simp only [Lean.Grind.Semiring.mul_one]; grind only
  have hn : 0< half := by have := Lean.Grind.OrderedRing.zero_lt_one (R:=R); grind only
  have mn (i j : α) : 0≤ mass i j := Lean.Grind.OrderedRing.mul_nonneg (Std.le_of_lt hn)
    (Compression.sumOverNonnegative _ _ (fun t _ => normSq_nonnegative _))
  have k0 := entryLE xs (fun i => sumOver xs (mass i)) (fun t => Compression.sumOverNonnegative xs _ (fun r _ => mn t r)) i (full i)
  have k1 := entryLE xs (mass i) (mn i) j (full j)
  have mz : mass i j=0 := by have := mn i j; grind only
  let v := exterior (col i) (col j)
  change half*normSum es v=0 at mz
  have nz : normSum es v=0 := by
    have s := Compression.sumOverNonnegative es (fun t => normSq (v t)) (fun t _ => normSq_nonnegative _)
    change 0≤ normSum es v at s
    by_cases ok : normSum es v=0
    · exact ok
    · have no := Lean.Grind.OrderedRing.mul_pos hn (show 0< normSum es v by grind only); grind only
  have at0 := entryLE es (fun t => normSq (v t)) (fun _ => normSq_nonnegative _) (a,b) (HyperplaneInduction.pairMember (full _) (full _))
  change normSq (v (a,b))≤ normSum es v at at0
  have real := squareNonnegative (v (a,b)).re
  have imag := squareNonnegative (v (a,b)).im
  change (v (a,b)).re^2+(v (a,b)).im^2≤ normSum es v at at0
  have zr (t : R) (ht : t^2≤0) : t=0 := by
    by_cases e : t=0
    · exact e
    · by_cases h : 0< t
      · have bad := Lean.Grind.OrderedRing.mul_pos h h; grind only
      · have m : 0< -t := by grind only
        have bad := Lean.Grind.OrderedRing.mul_pos m m; grind only
  have vz : v (a,b)=0 := by apply ComplexScalar.ext <;> first
    | simpa only [re_zero] using zr (v (a,b)).re (by grind only)
    | simpa only [im_zero] using zr (v (a,b)).im (by grind only)
  change P a i*P b j-P a j*P b i=0 at vz
  grind only
private theorem sumZero {S : Type} [Lean.Grind.CommRing S] (ls : List α) : sumOver ls (fun _ => (0:S))=0 := by
  induction ls with | nil => rfl | cons i is ih => change 0+sumOver is _=0; rw [ih]; grind only
theorem projectedExteriorZero (half : R) (h2 : 2*half=1) (xs : List α) (full : ∀i,i∈xs) (P : Mx α R) (p : Projection xs P)
    (tr : trace xs P=1) (x y : α→ ComplexScalar R) : exterior (image xs P x) (image xs P y)=fun _ => 0 := by
  funext e
  rcases e with ⟨a,b⟩
  unfold exterior image
  simp only [sumOverMulRight,sumOverMulLeft]
  conv => lhs; arg 1; rw [sumOverSwap xs xs]
  rw [←Compression.sumOverSub]
  have row (i : α) : sumOver xs (fun j => P a i*x i*(P b j*y j))-sumOver xs (fun j => P a j*y j*(P b i*x i))=0 := by
    rw [←Compression.sumOverSub]
    have eq (j : α) : P a i*x i*(P b j*y j)-P a j*y j*(P b i*x i)=0 := by
      have k := projectionMinors half h2 xs full P p tr i j a b
      grind only
    rw [sumOverCongr _ eq]
    exact sumZero _
  rw [sumOverCongr _ row]
  exact sumZero _
theorem pivot (half : R) (h2 : 2*half=1) (xs : List α) (full : ∀i,i∈xs)
    (P : Mx α R) (p : Projection xs P) (tr : trace xs P=1) :
    ∃k∈xs,0<(P k k).re ∧ P k k=ofReal (P k k).re ∧
      ∀(x : α→ ComplexScalar R) (a : α),ofReal (P k k).re*image xs P x a=P a k*image xs P x k := by
  classical
  have one : sumOver xs (fun i => (P i i).re)=1 := by
    simpa only [trace,(realSum _ _).1,re_one] using congrArg ComplexScalar.re tr
  have ex : ∃k∈xs,0<(P k k).re := by
    apply Classical.byContradiction; intro no
    have nn (i : α) (hi : i∈xs) : 0≤ -(P i i).re := by
      have bad : ¬0<(P i i).re := fun h => no ⟨i,hi,h⟩
      grind only
    have t := Compression.sumOverNonnegative _ _ nn
    have neg := sumOverMulLeft xs (fun i => (P i i).re) (-1)
    simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at neg
    rw [←neg,one] at t; have := Lean.Grind.OrderedRing.zero_lt_one (R:=R); grind only
  obtain ⟨k,hk,positive⟩ := ex
  have diag := columnIP xs P p k k
  rw [selfProduct] at diag
  have val : P k k=ofReal (P k k).re := by rw [←diag,re_ofReal]
  refine ⟨k,hk,positive,val,?_⟩
  intro x a; rw [←val]; unfold image; simp only [sumOverMulLeft]
  apply sumOverCongr; intro j; have id := projectionMinors half h2 xs full P p tr j k a k
  grind only
theorem characterPivot {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (c : Word n) :
    let B := block half L c
    ∃k∈qubitIndices n, 0<(B k k).re ∧ B k k=ofReal (B k k).re ∧
      ∀(x : Basis n→ ComplexScalar R) (a : Basis n), ofReal (B k k).re*image (qubitIndices n) B x a=B a k*image (qubitIndices n) B x k :=
  pivot half h2 _ qubitIndicesComplete _ (PhysicalProjectionAngles.lineProjection half h2 L c) (blockTrace half h2 L c)
end RankSeven.HighestStabilizerLine
end
section
namespace RankSeven.HighestAnchorVectors
open Lean.Grind Pauli ComplexScalar SymmetricDefect HighestCodeLocalization HighestExteriorOccupation HighestExteriorComponents
open FiniteProjectionAngles SlaterUnionBound HighestStabilizerLine HighestTailTransfer HighestExteriorStability
open HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open PhysicalCompressionEffect (OrthonormalFrame)
open PauliPairContraction (normSum image)
variable {R α : Type} [Lean.Grind.CommRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
def testSource (b : Bool) (u : Fin 4→α→ ComplexScalar R) : α→ ComplexScalar R :=
  if b then output (fun t i => u i t) 1 0 2 0 else output (fun t i => u i t) 1 2 0 0
theorem wedgeFactor (s x y u v : α→ ComplexScalar R) (h l m : ComplexScalar R) (xl : ∀i,h*x i=s i*l) (yl : ∀i,h*y i=s i*m)
    (t : α×α) :
    h*(exterior x v t+exterior u y t)=exterior s (fun i => l*v i-m*u i) t := by
  let a := t.1
  let b := t.2
  have one := xl a; have two := xl b; have three := yl a; have four := yl b
  change h*(x a*v b-v a*x b+(u a*y b-y a*u b))=s a*(l*v b-m*u b)-(l*v a-m*u a)*s b
  grind only
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem sourceShape {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (c d : Word n)
    (b : Bool) (x y : Basis n→ ComplexScalar R) (t : Basis n×Basis n) :
    let xs := qubitIndices n
    let u := component (HighestExteriorComponents.split half L c d) xs x y
    let B := block half L (if b then d else c)
    let D := block half L (if b then c else d)
    let S := FiniteProjectionAngles.compl (PhysicalProjectionAngles.code half L c d)
    let tail (v : Basis n→ ComplexScalar R) i := image xs D v i+2*image xs S v i
    testSource b u t=exterior (image xs B x) (tail y) t+exterior (tail x) (image xs B y) t := by
  let xs := qubitIndices n
  let C := block half L c
  let D := block half L d
  let S := FiniteProjectionAngles.compl (PhysicalProjectionAngles.code half L c d)
  let P := HighestExteriorComponents.split half L c d
  have null (i : Word n) : exterior (image xs (block half L i) x) (image xs (block half L i) y) t=0 :=
    congrFun (projectedExteriorZero half h2 xs qubitIndicesComplete (block half L i) (PhysicalProjectionAngles.lineProjection half h2 L i) (blockTrace half h2 L i) x y) t
  have n0 : exterior (image xs (P 0) x) (image xs (P 0) y) t=0 := null c
  have n1 : exterior (image xs (P 1) x) (image xs (P 1) y) t=0 := null d
  have scalar0 : ofReal (0:R)=(0:ComplexScalar R) := rfl
  have scalar1 : ofReal (1:R)=(1:ComplexScalar R) := rfl
  have scalar2 : ofReal (2:R)=(2:ComplexScalar R) := rfl
  change testSource b (component P xs x y) t=_
  cases b <;>
    simp +decide only [testSource,output,component,sectors,ite_true,ite_false,
      sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,n0,n1,scalar0,scalar1,scalar2,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]
  all_goals
    unfold exterior
    simp only [P,HighestExteriorComponents.split]
    simp +decide only [ite_false,ite_true]
    grind only
theorem testHasPhysicalAnchor {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (c d : Word n)
    (b : Bool) (x y : Basis n→ ComplexScalar R) :
    let xs := qubitIndices n
    let B := block half L (if b then d else c)
    let u := component (HighestExteriorComponents.split half L c d) xs x y
    ∃i∈xs, 0<(B i i).re ∧ ∃v : Basis n→ ComplexScalar R, ∀t,
      ofReal (B i i).re*testSource b u t=exterior (fun a => B a i) v t := by
  let xs := qubitIndices n
  let B := block half L (if b then d else c)
  let D := block half L (if b then c else d)
  let S := FiniteProjectionAngles.compl (PhysicalProjectionAngles.code half L c d)
  let tail (v : Basis n→ ComplexScalar R) i := image xs D v i+2*image xs S v i
  obtain ⟨i,hi,p,_,col⟩ := characterPivot half h2 L (if b then d else c)
  let u := component (HighestExteriorComponents.split half L c d) xs x y
  refine ⟨i,hi,p,fun j => image xs B x i*tail y j-image xs B y i*tail x j,?_⟩
  intro t
  have e := sourceShape half h2 L c d b x y t
  change testSource b u t=exterior (image xs B x) (tail y) t+exterior (tail x) (image xs B y) t at e
  change ofReal (B i i).re*testSource b u t=_
  rw [e]; exact wedgeFactor (fun a => B a i) (image xs B x) (image xs B y) (tail x) (tail y) _ _ _ (col x) (col y) t
def lineBound {n : Nat} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) {G : MaximalFamily n}
    (L : Lift G) (c : Word n) : Prop :=
  ∀i : Basis n, 0<(block half L c i i).re → ∀v : Basis n→ ComplexScalar R,
    let w := exterior (fun a => block half L c a i) v
    normSum (rows n) (transfer half A w)≤2*(3*(4*half^n))*HighestExteriorOccupation.measure half (qubitIndices n) w
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem transferScale {n : Nat} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) (w : Basis n×Basis n→ ComplexScalar R) (s : R)
    (r : (Fin 5×Fin 5)×Word n) :
    transfer half A (fun t => ofReal s*w t) r=ofReal s*transfer half A w r := by
  have real : ComplexScalar.star (ofReal s)=ofReal s := by apply ComplexScalar.ext <;> simp <;> grind only
  let F (t : Four (Basis n)) := ComplexScalar.star (w t.1*(A t.2.1 (UpperPairLoss.rest r.1.2)*A t.2.2 (UpperPairLoss.rest r.1.1)))*WedgeSquareIntertwiner.wedgeSquareColumn half r.2 t
  have e (t : Four (Basis n)) : ComplexScalar.star (ofReal s*w t.1*(A t.2.1 (UpperPairLoss.rest r.1.2)*A t.2.2 (UpperPairLoss.rest r.1.1)))*
      WedgeSquareIntertwiner.wedgeSquareColumn half r.2 t=ofReal s*F t := by unfold F; simp only [ComplexScalar.star_mul,real]; grind only
  unfold transfer tailColumn; rw [sumOverCongr _ e,←sumOverMulLeft]; unfold F; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem normScale (xs : List α) (w : α→ ComplexScalar R) (s : R) :
    normSum xs (fun i => ofReal s*w i)=s^2*normSum xs w := by unfold normSum; simp only [normSq_mul,normSq_ofReal,←sumOverMulLeft]
theorem anchorTransfer {n : Nat} (half : R) (h2 : 2*half=1) (A : Basis n→ Fin 7→ ComplexScalar R)
    {G : MaximalFamily n} (L : Lift G) (c d : Word n) (b : Bool) (x y : Basis n→ ComplexScalar R)
    (hyp : lineBound half A L (if b then d else c)) :
    let xs := qubitIndices n
    let u := component (HighestExteriorComponents.split half L c d) xs x y
    let t := testSource b u
    normSum (rows n) (transfer half A t)≤2*(3*(4*half^n))*HighestExteriorOccupation.measure half xs t := by
  let xs := qubitIndices n
  let B := block half L (if b then d else c)
  let u := component (HighestExteriorComponents.split half L c d) xs x y
  let w := testSource b u
  let q := 3*(4*half^n)
  obtain ⟨i,_,pos,v,e⟩ := testHasPhysicalAnchor half h2 L c d b x y
  let h := (B i i).re
  have eq : (fun j => ofReal h*w j)=exterior (fun a => B a i) v := funext e
  have bd := hyp i pos v
  change normSum (rows n) (transfer half A (exterior (fun a => B a i) v))≤2*q*HighestExteriorOccupation.measure half xs (exterior (fun a => B a i) v) at bd
  rw [←eq] at bd
  have moved : transfer half A (fun i => ofReal h*w i)=fun r => ofReal h*transfer half A w r := funext (transferScale half A w h)
  rw [moved,normScale] at bd
  unfold HighestExteriorOccupation.measure at bd
  rw [normScale] at bd
  change 0< h at pos
  change normSum (rows n) (transfer half A w)≤2*q*(half*normSum (productIndices xs xs) w)
  by_cases ok : normSum (rows n) (transfer half A w)≤2*q*(half*normSum (productIndices xs xs) w)
  · exact ok
  · have bad := Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos pos pos)
      (show 0< normSum (rows n) (transfer half A w)-2*q*(half*normSum (productIndices xs xs) w) by grind only)
    grind only
section Lean.Grind.Field
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
theorem testsFromLines {n : Nat} (half : F) (h2 : 2*half=1) (A : Basis n→ Fin 7→ ComplexScalar F)
    {G : MaximalFamily n} (L : Lift G) (c d : Word n) (dif : ¬equiv G c d)
    (first : lineBound half A L c) (second : lineBound half A L d) : HighestAnchorReduction.anchorTests half A L c d := by
  let xs := qubitIndices n
  let P := HighestExteriorComponents.split half L c d
  let x i := A i 0
  let y i := A i 1
  let u := component P xs x y
  let m i := HighestExteriorOccupation.measure half xs (u i)
  let z t i := transfer half A (u i) t
  let D := diagonal (m 0) (m 1) (m 2) (m 3)
  let q := 3*(4*half^n)
  have v (a b c' d' : F) : HighestExteriorOccupation.measure half xs (output (fun t i => u i t) a b c' d')=D a b c' d' :=
    componentMass half h2 xs P (splitOrthogonal half h2 L c d dif) x y a b c' d'
  have l (a b c' d' : F) : transfer half A (output (fun t i => u i t) a b c' d')=output z a b c' d' :=
    funext (linear half A u a b c' d')
  have f := anchorTransfer half h2 A L c d false x y first
  have s := anchorTransfer half h2 A L c d true x y second
  change normSum (rows n) (transfer half A (output (fun t i => u i t) 1 2 0 0))≤2*q*HighestExteriorOccupation.measure half xs (output (fun t i => u i t) 1 2 0 0) at f
  change normSum (rows n) (transfer half A (output (fun t i => u i t) 1 0 2 0))≤2*q*HighestExteriorOccupation.measure half xs (output (fun t i => u i t) 1 0 2 0) at s
  rw [l,v] at f s
  exact ⟨f,s⟩
theorem physicalHighestFromLines (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar F)
    (mu : Fin 7→ F) (orth : OrthonormalFrame A)
    (anchors : ∀{G : MaximalFamily (k+3)} (L : Lift G) (c : Word (k+3)),lineBound half A L c) :
    10*UpperFrameTrace.highExcess (PackingPolynomial.physicalWeights half h2 k A)≤
      21*(WeightedProbeShift.physicalPayment half h2 k A mu).kappaOne :=
  HighestAnchorReduction.physicalHighest half h2 k A mu orth
    (fun L c d dif => testsFromLines half h2 A L c d dif (anchors L c) (anchors L d))
end Lean.Grind.Field
end RankSeven.HighestAnchorVectors
end
section
namespace RankSeven.HighestAnchorMetric
open Lean.Grind Pauli ComplexScalar SymmetricDefect HighestCodeLocalization HighestExteriorOccupation HighestExteriorComponents
open HighestStabilizerLine HighestAnchorVectors HighestTailTransfer HighestCosetFourier FiniteProjectionAngles SlaterUnionBound
open HeavyPauliGroup StabilizerCharacterBasis
open PhysicalCompressionEffect (OrthonormalFrame)
open PauliPairContraction (normSum image)
open PhysicalPairedReduction (dagger)
variable {R α : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem column (xs : List α) (P : Mx α R) (pr : Projection xs P) (v : α→ ComplexScalar R) (i : α) :
    innerProduct xs (fun a => P a i) v=image xs P v i := by
  unfold innerProduct image; apply sumOverCongr; intro a
  have eq : ComplexScalar.star (P a i)=P i a := congrFun (congrFun pr.herm i) a
  rw [eq]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem orthogonalPartner [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (P : Mx α R)
    (pr : Projection xs P) (v : α→ ComplexScalar R) (i : α) :
    innerProduct xs (fun a => P a i) (image xs (FiniteProjectionAngles.compl P) v)=0 := by
  rw [column xs P pr,imageComp]; change image xs (matMul xs P (FiniteProjectionAngles.compl P)) v i=0
  unfold FiniteProjectionAngles.compl; rw [subRight,idRight xs nd full,pr.square]
  unfold image subM
  have eq (a : α) : (P i a-P i a)*v a=0 := by grind only
  rw [sumOverCongr _ eq]
  have zz (ls : List α) : sumOver ls (fun _ => (0:ComplexScalar R))=0 := by
    induction ls with | nil => rfl | cons j js ih => change 0+sumOver js _=0; rw [ih]; grind only
  exact zz _
theorem removeParallel [DecidableEq α] (half : R) (h2 : 2*half=1) (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs)
    (P : Mx α R) (pr : Projection xs P) (tr : trace xs P=1) (v : α→ ComplexScalar R) (i : α) :
    exterior (fun a => P a i) v=exterior (fun a => P a i) (image xs (FiniteProjectionAngles.compl P) v) := by
  have rem (j : α) : image xs (FiniteProjectionAngles.compl P) v j=v j-image xs P v j := by
    let V (j : α) (_ : Unit) := v j
    change matMul xs (FiniteProjectionAngles.compl P) V j ()=_
    unfold FiniteProjectionAngles.compl; rw [subLeft,idLeft xs nd full]; rfl
  funext t; rcases t with ⟨a,b⟩
  have kill : P a i*image xs P v b=image xs P v a*P b i := by
    unfold image; rw [sumOverMulLeft,sumOverMulRight]; apply sumOverCongr; intro j
    have eq := projectionMinors half h2 xs full P pr tr i j a b; grind only
  unfold exterior; simp only [rem]; grind only
theorem characterWedgeMass {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (c : Word n)
    (i : Basis n) (v : Basis n→ ComplexScalar R) :
    let xs := qubitIndices n
    let P := block half L c
    let s a := P a i
    let y := image xs (FiniteProjectionAngles.compl P) v
    exterior s v=exterior s y ∧ innerProduct xs s y=0 ∧ normSum xs s=(P i i).re ∧
      HighestExteriorOccupation.measure half xs (exterior s v)=(P i i).re*normSum xs y := by
  let xs := qubitIndices n
  let P := block half L c
  let s a := P a i
  let y := image xs (FiniteProjectionAngles.compl P) v
  have pr := PhysicalProjectionAngles.lineProjection half h2 L c
  have tr := blockTrace half h2 L c
  have eq := removeParallel half h2 xs (HyperplaneIncidence.normalsNodup _) qubitIndicesComplete P pr tr v i
  have orth := orthogonalPartner xs (HyperplaneIncidence.normalsNodup _) qubitIndicesComplete P pr v i
  have col : innerProduct xs s s=P i i := by
    have g : matMul xs (dagger P) P=P := by rw [pr.herm,pr.square]
    exact congrFun (congrFun g i) i
  rw [selfProduct] at col
  have ns : normSum xs s=(P i i).re := congrArg ComplexScalar.re col
  refine ⟨eq,orth,ns,?_⟩
  rw [eq,exteriorMass half h2,orth,ns]
  simp only [normSq,re_zero,im_zero]; grind only
theorem lineBoundFromOrthogonal {n : Nat} (half : R) (h2 : 2*half=1) (A : Basis n→ Fin 7→ ComplexScalar R)
    {G : MaximalFamily n} (L : Lift G) (c : Word n)
    (score : ∀(i : Basis n),0<(block half L c i i).re → ∀(v : Basis n→ ComplexScalar R),
      let xs := qubitIndices n
      let s a := block half L c a i
      innerProduct xs s v=0 → normSum (rows n) (transfer half A (exterior s v))≤
        2*(3*(4*half^n))*((block half L c i i).re*normSum xs v)) : HighestAnchorVectors.lineBound half A L c := by
  intro i pos v
  let xs := qubitIndices n
  let P := block half L c
  let s a := P a i
  let y := image xs (FiniteProjectionAngles.compl P) v
  have met := characterWedgeMass half h2 L c i v
  have eq : exterior s v=exterior s y := met.1
  have h := score i pos y met.2.1
  change normSum (rows n) (transfer half A (exterior s v))≤2*(3*(4*half^n))*HighestExteriorOccupation.measure half xs (exterior s v)
  rw [met.2.2.2,eq]; exact h
end RankSeven.HighestAnchorMetric
end
section
namespace RankSeven.HighestAnchorPauliTrace
open Lean.Grind Pauli ComplexScalar SymmetricDefect HighestCodeLocalization HighestExteriorOccupation
open HighestTailTransfer HighestCosetFourier FrameExteriorSector
open UpperPairLoss (rest)
open UpperPairCap (walls)
open PauliPairContraction (normSum)
open ExteriorCuts (Wedge7 wedges)
open PackingPolynomial (physicalWeights link)
open ExteriorPauliBase (permutations oddPermutation)
open GenericExteriorKernel (signed reorder)
open HyperplaneInduction (minor4 sourceSite)
open StabilizerCharacterBasis (act)
variable {R α : Type} [Lean.Grind.CommRing R]
def headFrame {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (s v : Basis n→ ComplexScalar R)
    (t : Basis n) (j : Fin 7) := if j=0 then s t else if j=1 then v t else A t j
theorem sameTail {n : Nat} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) (s v : Basis n→ ComplexScalar R) (w : Basis n×Basis n→ ComplexScalar R) :
    transfer half (headFrame A s v) w=transfer half A w := by
  have non (i : Fin 5) : rest i≠0 ∧ rest i≠1 := by revert i; decide
  funext r; unfold transfer tailColumn headFrame
  simp only [(non _).1,(non _).2,ite_false]
private theorem productIP {β : Type} (xs : List α) (ys : List β) (x u : α→ ComplexScalar R) (y v : β→ ComplexScalar R) :
    innerProduct (productIndices xs ys) (fun t => x t.1*y t.2) (fun t => u t.1*v t.2)=innerProduct xs x u*innerProduct ys y v := by
  unfold innerProduct
  rw [←factorProductSum]; apply sumOverCongr; intro t; rw [ComplexScalar.star_mul]; grind only
theorem frameTensorAction {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (p : Word n) (x y : Four (Fin 7)) :
    tensorFour (FrameExteriorSector.framedWord A p) x y=
      innerProduct (fourIndices (qubitIndices n)) (fun t => tensorFour A t x)
      (fun t => tensorFour (fun a j => act p (fun b => A b j) a) t y) := by
  let xs := qubitIndices n
  let F (j : Fin 7) (a : Basis n) := A a j
  let V (j : Fin 7) := act p (F j)
  have h (j k : Fin 7) : FrameExteriorSector.framedWord A p j k=innerProduct xs (F j) (V k) := rfl
  let f (j : Fin 7×Fin 7) (t : Basis n×Basis n) := F j.1 t.1*F j.2 t.2
  let v (j : Fin 7×Fin 7) (t : Basis n×Basis n) := V j.1 t.1*V j.2 t.2
  let ps := productIndices xs xs
  have split (j l : Fin 7×Fin 7) : innerProduct ps (f j) (v l)=innerProduct xs (F j.1) (V l.1)*innerProduct xs (F j.2) (V l.2) :=
    productIP xs xs _ _ _ _
  have full := productIP ps ps (f x.1) (v y.1) (f x.2) (v y.2)
  change _=innerProduct (productIndices ps ps) (fun t => f x.1 t.1*f x.2 t.2) (fun t => v y.1 t.1*v y.2 t.2)
  rw [full,split,split]; rfl
def wordExpectation {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (p : Word n) (w : Wedge7) :=
  sumOver permutations (fun σ => signed (oddPermutation σ)
    (innerProduct (fourIndices (qubitIndices n)) (fun t => tensorFour A t (FrameExteriorSector.sourceTuple w))
      (fun t => tensorFour (fun a j => act p (fun b => A b j) a) t (reorder (FrameExteriorSector.sourceTuple w) σ))))
theorem wordExpectationMinor {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (p : Word n) (w : Wedge7) :
    wordExpectation A p w=minor4 (FrameExteriorSector.framedWord A p) (sourceSite w) w := by
  rw [←FrameExteriorSector.tensorExteriorSector]; unfold wordExpectation FrameExteriorSector.exteriorSector
  apply sumOverCongr; intro σ; rw [frameTensorAction]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem wallSum (x : Wedge7→ R) : link x 0 1=sumOver walls x := by
  have cut : wedges.filter (fun w => PackingDual.occupied w 0 && PackingDual.occupied w 1)=walls := by decide
  have select (xs : List Wedge7) (f : Wedge7→ Bool) : sumOver xs (fun i => if f i then x i else 0)=sumOver (xs.filter f) x := by
    induction xs with | nil => rfl | cons i xs ih => cases e : f i <;> simp [sumOver,e] at ih ⊢ <;> grind only
  exact (select wedges _).trans (congrArg (fun ws => sumOver ws x) cut)
theorem anchorWordTrace (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar R) (s v : Basis (k+3)→ ComplexScalar R) :
    let n := k+3
    let H := headFrame A s v
    normSum (rows n) (transfer half A (exterior s v))=
      3*half^(n+n)*sumOver walls (fun w => sumOver (words n) (fun p => (wordExpectation H p w).re)) := by
  let n := k+3
  let H := headFrame A s v
  let q := 4*half^n
  let h := half^(n+n)
  have m := fullTransfer half h2 k H
  have f0 : (fun t => H t 0)=s := by funext t; rfl
  have f1 : (fun t => H t 1)=v := by funext t; rfl
  rw [f0,f1,sameTail,wallSum] at m
  let weights := physicalWeights half h2 k H
  have pt (w : Wedge7) : q*weights w=h*sumOver (words n) (fun p => (wordExpectation H p w).re) := by
    have e := FrameExteriorSector.sector_eq_weight_mul_physicalEntry half h2 k H w w
    rw [FrameExteriorSector.frameTwirl_exteriorSector,←PhysicalPairedReduction.realEmbeddingPow] at e
    have r := congrArg ComplexScalar.re e
    simp only [re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul,(realSum _ _).1,←wordExpectationMinor] at r
    change h*(sumOver (words n) (fun p => (wordExpectation H p w).re))-0=q*weights w-0 at r
    grind only
  have scalar := sumOverCongr walls pt
  rw [←sumOverMulLeft,←sumOverMulLeft] at scalar
  change normSum (rows n) (transfer half A (exterior s v))=(3*q)*sumOver walls weights at m
  change normSum (rows n) (transfer half A (exterior s v))=3*h*sumOver walls (fun w => sumOver (words n) (fun p => (wordExpectation H p w).re))
  grind only
open HeavyPauliGroup StabilizerCharacterBasis
open PhysicalCompressionEffect (OrthonormalFrame)
theorem lineBoundFromWords (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar R)
    {G : MaximalFamily (k+3)} (L : Lift G) (c : Word (k+3))
    (bound : ∀i : Basis (k+3),0<(block half L c i i).re → ∀v : Basis (k+3)→ ComplexScalar R,
      let s t := block half L c t i
      innerProduct (qubitIndices (k+3)) s v=0 →
      half^(k+3)*sumOver walls (fun w => sumOver (words (k+3)) (fun p => (wordExpectation (headFrame A s v) p w).re))≤
        8*((block half L c i i).re*normSum (qubitIndices (k+3)) v)) :
    HighestAnchorVectors.lineBound half A L c := by
  apply HighestAnchorMetric.lineBoundFromOrthogonal half h2 A L c
  intro i pos v
  dsimp only; intro orth
  let n := k+3
  let s t := block half L c t i
  let C := sumOver walls (fun w => sumOver (words n) (fun p => (wordExpectation (headFrame A s v) p w).re))
  let m := (block half L c i i).re*normSum (qubitIndices n) v
  have h := bound i pos v orth
  change half^n*C≤8*m at h
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=R)
  have pp (t : Nat) : 0≤ half^t := by
    induction t with | zero => rw [Lean.Grind.Semiring.pow_zero]; grind only | succ t ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by grind only)
  have sc := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h (pp n)
  have eq := anchorWordTrace half h2 k A s v
  change normSum (rows n) (transfer half A (exterior s v))=3*half^(n+n)*C at eq
  rw [Lean.Grind.Semiring.pow_add] at eq
  change normSum (rows n) (transfer half A (exterior s v))≤2*(3*(4*half^n))*m
  grind only
section Lean.Grind.Field
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
theorem physicalHighestFromWords (half : F) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar F)
    (mu : Fin 7→ F) (orth : OrthonormalFrame A)
    (bound : ∀{G : MaximalFamily (k+3)} (L : Lift G) (c : Word (k+3)) (i : Basis (k+3)),
      0<(block half L c i i).re → ∀v : Basis (k+3)→ ComplexScalar F,
      let s t := block half L c t i
      innerProduct (qubitIndices (k+3)) s v=0 →
      half^(k+3)*sumOver walls (fun w => sumOver (words (k+3)) (fun p => (wordExpectation (headFrame A s v) p w).re))≤
        8*((block half L c i i).re*normSum (qubitIndices (k+3)) v)) :
    10*UpperFrameTrace.highExcess (physicalWeights half h2 k A)≤21*(WeightedProbeShift.physicalPayment half h2 k A mu).kappaOne :=
  HighestAnchorVectors.physicalHighestFromLines half h2 k A mu orth (fun L c => lineBoundFromWords half h2 k A L c (bound L c))
end Lean.Grind.Field
end RankSeven.HighestAnchorPauliTrace
end

section
namespace RankSeven.HighestCharacterChart
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup
open StabilizerCharacterBasis StabilizerCosetTransform CharacterFourOrbits StabilizerPopulationRounding
open HighestCodeLocalization HighestExteriorOccupation HighestCosetFourier
open HighestStabilizerLine AnchorMixedCAR
open FiniteProjectionAngles SlaterUnionBound
open PauliPairContraction (normSum image)
variable {R I : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def analysis {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (x : Basis n→ (ComplexScalar R)) (b : Line T) :=
  image (qubitIndices n) (block half F c) (act (wordAdd c b.val) x) i
theorem columnProduct {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G)
    (c : Word n) (i : Basis n) (x z : Basis n→ (ComplexScalar R)) :
    ComplexScalar.star (image (qubitIndices n) (block half F c) x i)*image (qubitIndices n) (block half F c) z i=
      block half F c i i*innerProduct (qubitIndices n) x (image (qubitIndices n) (block half F c) z) := by
  let B:=block half F c
  let xs:=qubitIndices n
  have herm (j : Basis n) : ComplexScalar.star (B i j)=B j i:=congrFun (congrFun (blockHerm (R:=R) half F c) j) i
  have m (j k : Basis n) : B j i*B i k=B j k*B i i:=
    projectionMinors half h2 xs qubitIndicesComplete B (PhysicalProjectionAngles.lineProjection half h2 F c) (blockTrace half h2 F c) i k j i
  change ComplexScalar.star (sumOver xs (fun j=> B i j*x j))*(sumOver xs (fun k=> B i k*z k))=
    B i i*sumOver xs (fun j=> ComplexScalar.star (x j)*sumOver xs (fun k=> B j k*z k))
  rw [ComplexExterior.starSumOver,sumOverMulRight,sumOverMulLeft]
  apply sumOverCongr; intro j
  rw [ComplexScalar.star_mul,herm,sumOverMulLeft,sumOverMulLeft,sumOverMulLeft]; apply sumOverCongr; intro k
  have e:=m j k; grind only
theorem columnPrice {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G)
    (c : Word n) (i : Basis n) (x : Basis n→ (ComplexScalar R)) :
    normSq (image (qubitIndices n) (block half F c) x i)=(block half F c i i).re*pop half F c x := by
  have eq:=congrArg ComplexScalar.re (columnProduct half h2 F c i x x)
  have herm:=congrFun (congrFun (blockHerm (R:=R) half F c) i) i
  change ComplexScalar.star (block half F c i i)=block half F c i i at herm
  have eqi:=congrArg ComplexScalar.im herm; rw [im_star] at eqi
  have zero : (block half F c i i).im=0:=by grind only
  rw [re_star_mul_self,re_mul,zero] at eq
  change _=(block half F c i i).re*(innerProduct _ x (image _ _ x)).re
  grind only
theorem chartNorm {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (x : Basis n→ (ComplexScalar R)) :
    normSum T.reps.attach (analysis half F T c i x)=(block half F c i i).re*normSum (qubitIndices n) x := by
  have e (r : Line T) : normSq (analysis half F T c i x r)=(block half F c i i).re*pop half F r.val x := by
    unfold analysis; rw [columnPrice half h2,HighestCodeTransport.actPopulation half h2,←wordAddAssoc,wordAddSelf,wordAddComm (unitWord n),wordAddZero]
  unfold normSum; rw [sumOverCongr _ e,←sumOverMulLeft,lineSum T (fun a=> pop half F a x),popTotal half h2]; rfl
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem analysisLinear {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (x z : Basis n→ (ComplexScalar R)) (b : (ComplexScalar R)) :
    analysis half F T c i (fun j=> x j+b*z j)=fun r=> analysis half F T c i x r+b*analysis half F T c i z r := by
  funext r; unfold analysis
  let p:=wordAdd c r.val
  have e : act p (fun j=> x j+b*z j)=fun j=> act p x j+b*act p z j := by funext j; rw [actAdd,actScale]
  change image _ _ (act p _) _ = _; rw [e]
  unfold image; rw [sumOverMulLeft,←sumOverAdd]; apply sumOverCongr; intro j; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem polar (L : List I) (x z : I→ (ComplexScalar R)) (b : (ComplexScalar R)) :
    normSum L (fun j=> x j+b*z j)=normSum L x+normSq b*normSum L z+2*(b*dot L x z).re := by
  induction L with
  | nil => change 0=0+normSq b*0+2*(b*0).re; simp only [Lean.Grind.Semiring.mul_zero,re_zero]; grind only
  | cons j L ih =>
    change normSq (x j+b*z j)+normSum L _=normSq (x j)+normSum L x+normSq b*(normSq (z j)+normSum L z)+2*(b*(ComplexScalar.star (x j)*z j+dot L x z)).re
    rw [ih]; simp only [normSq,re_mul,im_mul,re_add,im_add,re_star,im_star]; grind only
theorem chartGram {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (x z : Basis n→ (ComplexScalar R)) :
    dot T.reps.attach (analysis half F T c i x) (analysis half F T c i z)=
      ofReal (block half F c i i).re*dot (qubitIndices n) x z := by
  let φ:= analysis half F T c i
  let A:=dot T.reps.attach (φ x) (φ z)
  let B:=dot (qubitIndices n) x z
  let h:=(block half F c i i).re
  have e (b : (ComplexScalar R)) : (b*A).re=h*(b*B).re := by
    have n0:=chartNorm half h2 F T c i (fun j=> x j+b*z j)
    rw [analysisLinear,polar,polar,chartNorm half h2,chartNorm half h2] at n0
    change _+_+2*(b*A).re=h*(_+_+2*(b*B).re) at n0
    grind only
  have r:=e 1; rw [Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.one_mul] at r
  have m:=e imaginaryUnit
  change A=ofReal h*B
  apply ComplexScalar.ext
  · rw [re_mul,re_ofReal,im_ofReal]; grind only
  · simp only [re_mul,im_mul,re_ofReal,im_ofReal] at m ⊢
    change 0*A.re-1*A.im=h*(0*B.re-1*B.im) at m
    grind only
open UpperPairLoss (rest)
open UpperPairCap (walls)
open ExteriorCuts (Wedge7)
open AnchorVacantScore (sites)
open HighestFivePairMinors (pairs coefficient)
open PhysicalCompressionEffect (OrthonormalFrame)
open HighestAnchorPauliTrace (headFrame wordExpectation)
open PackingPolynomial (physicalWeights)
def tail {n} (A : Basis n→ Fin 7→ (ComplexScalar R)) (j : Fin 5) (i : Basis n) := A i (rest j)
theorem physicalCoordinateCap {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G)
    (T : Transversal G) [DecidableEq (Line T)] (a : Line T) (c : Word n) (i : Basis n)
    (pos : 0<(block half F c i i).re) (A : Basis n→ Fin 7→ (ComplexScalar R)) (orth : OrthonormalFrame A) (v : Basis n→ (ComplexScalar R)) :
    let φ:=analysis half F T c i
    sumOver (sites a T.reps.attach) (fun t=> sumOver pairs (fun p=> normSq (coefficient (φ v) (fun j=>φ (tail A j)) t p)))≤
      2*(block half F c i i).re^3*normSum (qubitIndices n) v := by
  let φ:=analysis half F T c i
  let h:=(block half F c i i).re
  have orth' (u v : Fin 5) : dot (qubitIndices n) (tail A u) (tail A v)=if u=v then 1 else 0 := by
    have inj : rest u=rest v ↔ u=v:=by revert u v; decide
    have eq:=orth (rest u) (rest v)
    simp only [inj] at eq; exact eq
  have norm (j : Fin 5) : dot T.reps.attach (φ (tail A j)) (φ (tail A j))=ofReal h := by
    simp only [φ,chartGram half h2,orth',ite_true,Lean.Grind.Semiring.mul_one]; rfl
  have apart (j k : Fin 5) (ne : j≠k) : dot T.reps.attach (φ (tail A j)) (φ (tail A k))=0 := by
    simp only [φ,chartGram half h2,orth',ne,ite_false,Lean.Grind.Semiring.mul_zero]
  have b:=HighestScaledSlater.anchoredScaledFive a T.reps.attach (linesNodup T) (φ v) (fun j=>φ (tail A j)) h pos norm apart
  let price:=sumOver (sites a T.reps.attach) (fun t=> sumOver pairs (fun p=> normSq (coefficient (φ v) (fun j=>φ (tail A j)) t p)))
  change price ≤ 2*h^2*normSum T.reps.attach (φ v) at b
  have vn : normSum T.reps.attach (φ v)=h*normSum (qubitIndices n) v:=chartNorm half h2 F T c i v
  rw [vn] at b
  change price≤2*h^3*normSum (qubitIndices n) v; grind only
def wallPair (w : Wedge7) : Fin 5×Fin 5 := (Fin.ofNat 5 (w.k.val-2),Fin.ofNat 5 (w.m.val-2))
theorem wallTable : walls.map wallPair=pairs := by decide
private theorem sumLE {B : Type} (xs : List B) (f g : B→ R) (le : ∀w∈xs,f w≤ g w) : sumOver xs f≤ sumOver xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i xs ih =>
    have a:=le i List.mem_cons_self; have b:=ih (fun w hw=> le w (List.mem_cons_of_mem i hw))
    change f i+sumOver xs f≤ g i+sumOver xs g; grind only
def wallDomination {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G)
    (a : Line T) (c : Word n) (i : Basis n) (A : Basis n→ Fin 7→ (ComplexScalar R)) (v : Basis n→ (ComplexScalar R)) : Prop :=
  let s t:=block half F c t i
  let h:=(block half F c i i).re
  let φ:=analysis half F T c i
  ∀w∈walls, h^2*half^n*sumOver (words n) (fun p=>(wordExpectation (headFrame A s v) p w).re) ≤
    4*sumOver (sites a T.reps.attach) (fun t=> normSq (coefficient (φ v) (fun j=>φ (tail A j)) t (wallPair w)))
theorem wordPrice {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    [DecidableEq (Line T)] (a : Line T) (c : Word n) (i : Basis n) (A : Basis n→ Fin 7→ (ComplexScalar R)) (orth : OrthonormalFrame A)
    (pos : 0<(block half F c i i).re) (v : Basis n→ (ComplexScalar R)) (one : wallDomination half F T a c i A v) :
    let s t:=block half F c t i
    half^n*sumOver walls (fun w=> sumOver (words n) (fun p=>(wordExpectation (headFrame A s v) p w).re))≤
      8*((block half F c i i).re*normSum (qubitIndices n) v) := by
  let s t:=block half F c t i
  let h:=(block half F c i i).re
  let φ:=analysis half F T c i
  let cost w:=sumOver (words n) (fun p=>(wordExpectation (headFrame A s v) p w).re)
  let wt t p:=normSq (coefficient (φ v) (fun j=>φ (tail A j)) t p)
  let B:=sites a T.reps.attach
  have b:=sumLE walls (fun w=> h^2*half^n*cost w) (fun w=>4*sumOver B (fun t=> wt t (wallPair w))) one
  rw [←sumOverMulLeft,←sumOverMulLeft,sumOverSwap walls B] at b
  have tbl (t) : sumOver walls (fun w=> wt t (wallPair w))=sumOver pairs (wt t) := by
    rw [←wallTable]; simp only [sumOver,List.map_map,Function.comp_def]
  rw [sumOverCongr B tbl] at b
  have cap:=physicalCoordinateCap half h2 F T a c i pos A orth v
  let total:=sumOver B (fun t=> sumOver pairs (wt t))
  let m:=normSum (qubitIndices n) v
  change total≤2*h^3*m at cap
  change h^2*half^n*sumOver walls cost≤4*total at b
  change half^n*sumOver walls cost≤8*(h*m)
  have hh : 0< h*h := Lean.Grind.OrderedRing.mul_pos pos pos
  apply Classical.byContradiction; intro neg
  have strict : 8*(h*m)< half^n*sumOver walls cost:=by grind only
  have bad:=Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left strict hh; grind only
section Lean.Grind.Field
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]
theorem physicalHighestFromWall (half : K) (h2 : 2*half=1) (k : Nat)
    (A : Basis (k+3)→ Fin 7→ ComplexScalar K) (mu : Fin 7→ K) (orth : OrthonormalFrame A)
    (anchor : ∀{G : MaximalFamily (k+3)} (F : Lift G) (c : Word (k+3)) (i : Basis (k+3)),
      0<(block half F c i i).re → ∀v : Basis (k+3)→ ComplexScalar K,
      innerProduct (qubitIndices (k+3)) (fun t=> block half F c t i) v=0 →
      ∃(T : Transversal G) (a : Line T),wallDomination half F T a c i A v) :
    10*UpperFrameTrace.highExcess (physicalWeights half h2 k A)≤21*(WeightedProbeShift.physicalPayment half h2 k A mu).kappaOne := by
  classical
  apply HighestAnchorPauliTrace.physicalHighestFromWords half h2 k A mu orth
  intro G F c i hi v
  dsimp only; intro hv
  obtain ⟨T,a,one⟩:=anchor F c i hi v hv
  exact wordPrice half h2 F T a c i A orth hi v one
end Lean.Grind.Field
end RankSeven.HighestCharacterChart
end
section
namespace RankSeven.AnchorCharacterSupport
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup
open PhysicalAntiQuartic StabilizerCharacterBasis CharacterFourOrbits StabilizerCosetTransform AnchorSteiner
variable {R : Type} [Lean.Grind.CommRing R]
theorem parityCriterion {n} {G : MaximalFamily n} {T : Transversal G} (a r b c : Line T) :
    plane a r b c ↔ ∀g∈G.labels,(((anti a.val g ^^ anti r.val g) ^^ anti b.val g) ^^ anti c.val g)=false := by
  unfold plane; rw [G.criterion]; simp only [antiAddLeft]
def column {n} {G : MaximalFamily n} (F : Lift G) (a : Word n) (j i : Basis n) : (ComplexScalar R) := raw F a i j
private theorem charAct {n} {G : MaximalFamily n} (F : Lift G) (a g : Word n) (hg : g∈G.labels) (j i : Basis n) :
    act g (column (R:=R) F a j) i = (phase (F.sign g)*chi a g)*column F a j i := by
  have e:=rawEigen (R:=R) F a g hg i j
  have eq : phase (F.sign g)*act g (column (R:=R) F a j) i =
       matMul (qubitIndices n) (lifted F g) (raw F a) i j := by
    unfold act column matMul lifted; rw [sumOverMulLeft]; apply sumOverCongr; intro k; grind only
  rw [←eq] at e
  cases s:F.sign g <;> simp only [column,s,phase,Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;> grind only
theorem coefficientShift {n} {G : MaximalFamily n} (F : Lift G) (a g p : Word n) (hg : g∈G.labels)
    (j i : Basis n) :
    cocycle imaginaryUnit p g * act (wordAdd p g) (column (R:=R) F a j) i =
    (phase (F.sign g)*chi a g)*act p (column F a j) i := by
  rw [←actProduct]
  have e : act g (column (R:=R) F a j)=fun k=>(phase (F.sign g)*chi a g)*column F a j k :=
    funext (charAct F a g hg j)
  rw [e,actScale]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end RankSeven.AnchorCharacterSupport
end
section
namespace RankSeven.AnchorOrbitBound
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup
open CharacterFourOrbits StabilizerCosetTransform AnchorSteiner AnchorSteinerTest
variable {R J : Type} [Lean.Grind.CommRing R]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
theorem orbitCount {n} {G : MaximalFamily n} (T : Transversal G) (a : Line T) (f : Line T→ R) :
    sumOver (words n) (fun p=> f (shift T p a)) = (2:R)^n*sumOver T.reps.attach f := by
  let F:=fun p=> f (shift T p a)
  have fixed (g : Word n) (hg : g∈G.labels) : shift T g a=a := by
    apply Subtype.ext; apply StabilizerSmallCodes.repClass _ _ _ a.property
    change wordAdd (wordAdd a.val g) a.val∈G.labels
    rwa [wordAddComm a.val g,wordAddCancel]
  have invariant (p g : Word n) (hg:g∈G.labels) : F (wordAdd g p)=F p := by
    dsimp [F]; rw [←shiftSum,fixed g hg]
  rw [classFunction T F invariant,cardinalCast (R:=R) G,←lineSum T F]
  have flip (z : Line T) : F z.val=f (shift T a.val z) := by
    change f ⟨_,_⟩=f ⟨_,_⟩; congr 1; apply Subtype.ext
    change StabilizerPairedCharacters.representative T (wordAdd a.val z.val)=StabilizerPairedCharacters.representative T (wordAdd z.val a.val)
    rw [wordAddComm a.val z.val]
  rw [sumOverCongr T.reps.attach flip,translationSum T a.val f]
private theorem sumLe (B : List J) {f g : J→ R} (h : ∀i∈B,f i≤ g i) :
    sumOver B f≤ sumOver B g := by
  induction B with
  | nil => exact Std.le_refl _
  | cons j B ih =>
    have x:=h j List.mem_cons_self; have z:=ih (fun i hi=> h i (List.mem_cons_of_mem _ hi))
    change f j+sumOver B f≤ g j+sumOver B g; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem permSum {B B' : List J} (h : B.Perm B') (f : J→ R) : sumOver B f=sumOver B' f := by
  induction h with
  | nil => rfl
  | cons j _ ih => exact congrArg (fun z=> f j+z) ih
  | swap x y B => change f y+(f x+sumOver B f)=f x+(f y+sumOver B f); grind only
  | trans _ _ ih jh => exact ih.trans jh
private theorem localPrice (x y t : (ComplexScalar R)) (unit : normSq t=1) :
    2*(ComplexScalar.star x*(t*y)).re ≤ normSq x+normSq y := by
  have e : normSq (x-(t*y))=normSq x+normSq (t*y)-2*(ComplexScalar.star x*(t*y)).re := by
    generalize t*y=z; unfold normSq; simp; grind only
  have nn:=normSq_nonnegative (x-(t*y)); rw [e,normSq_mul,unit,Lean.Grind.Semiring.one_mul] at nn; grind only
noncomputable def gate {n} {G : MaximalFamily n} {T : Transversal G}
    (b : Line T) (occ : J→ List (Line T)) (v : J→ (ComplexScalar R)) (j : J) : (ComplexScalar R) :=
    @ite (ComplexScalar R) (b∈occ j) (Classical.propDecidable _) (v j) 0
theorem occupationPrice {n} {G : MaximalFamily n} (T : Transversal G) (a : Line T) (p : Word n)
    (B : List J) (occ : J→ List (Line T)) (move : J→ J) (v phase : J→ (ComplexScalar R))
    (perm : (B.map move).Perm B) (inv : ∀j,move (move j)=j)
    (cov : ∀j,a∈occ (move j)↔shift T p a∈occ j)
    (anch : ∀j,a∉occ j→ v j=0) (unit : ∀j,normSq (phase j)=1) :
    sumOver B (fun j=>(ComplexScalar.star (v j)*(phase j*v (move j))).re)
      ≤ mass B (gate (shift T p a) occ v) := by
  classical
  let r:=shift T p a
  let V:=gate r occ v
  have same (j : J) : (ComplexScalar.star (v j)*(phase j*v (move j))).re=(ComplexScalar.star (V j)*(phase j*V (move j))).re := by
    by_cases hj : r∈occ j
    · by_cases hk : r∈occ (move j)
      · simp only [V,gate,hj,hk,ite_true]
      · have z:=anch j (fun ha=> hk ((cov (move j)).mp (by rwa [inv])))
        simp only [V,gate,hj,hk,ite_true,ite_false,z]; simp; grind only
    · have z:=anch (move j) (fun ha=> hj ((cov j).mp ha))
      by_cases hk : r∈occ (move j) <;> simp only [V,gate,hj,hk,ite_true,ite_false,z] <;> simp <;> grind only
  have reindexed : sumOver B (fun j=> normSq (V (move j)))=sumOver B (fun j=> normSq (V j)) := by
    simpa only [sumOver,List.map_map,Function.comp_def] using permSum perm (fun j=> normSq (V j))
  rw [sumOverCongr B same]
  have price:=sumLe B (fun j _=> localPrice (V j) (V (move j)) (phase j) (unit j))
  rw [←sumOverMulLeft,sumOverAdd,reindexed] at price
  change _ ≤ sumOver B (fun j=> normSq (V j))
  grind only
end RankSeven.AnchorOrbitBound
end
section
namespace RankSeven.HighestChartAction
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup
open StabilizerCharacterBasis StabilizerCosetTransform CharacterFourOrbits StabilizerPairedCharacters
open HighestCodeLocalization HighestExteriorOccupation HighestCharacterChart PhysicalAntiQuartic
open PauliPairContraction (normSum image)
variable {R : Type} [Lean.Grind.CommRing R]
private theorem adjoint {n} (p : Word n) (x z : Basis n→ (ComplexScalar R)) :
    innerProduct (qubitIndices n) (act p x) z=innerProduct (qubitIndices n) x (act p z) := by
  unfold innerProduct act
  simp only [ComplexExterior.starSumOver,sumOverMulRight,sumOverMulLeft,ComplexScalar.star_mul]
  rw [sumOverSwap]; apply sumOverCongr; intro j; apply sumOverCongr; intro i
  rw [ComplexPauliMoment.wordHermitian]; grind only
def vector {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (b : Line T) :=
  act (wordAdd c b.val) (fun j=> block half F c j i)
theorem analysisVector {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (b : Line T) (x : Basis n→ (ComplexScalar R)) :
    analysis half F T c i x b=innerProduct (qubitIndices n) (vector half F T c i b) x := by
  unfold vector; rw [adjoint]; apply sumOverCongr; intro j
  have h:=congrFun (congrFun (blockHerm (R:=R) half F c) i) j
  change ComplexScalar.star (block half F c j i)=block half F c i j at h; rw [h]
private theorem cocycleNorm {n : Nat} (p q : Word n) : normSq (cocycle (imaginaryUnit (R:=R)) p q)=1 := by
  induction p with
  | empty => cases q; change normSq (1:(ComplexScalar R))=1; unfold normSq; rw [re_one,im_one]; grind only
  | cons a p ih => cases q with | cons b q =>
        rw [cocycle,normSq_mul,ih]; cases a <;> cases b <;> simp only [axisCocycle,normSq,imaginaryUnit,re_one,im_one,re_neg,im_neg] <;> grind only
private theorem cancelLeft {n} (p q r : Word n) : wordAdd (wordAdd p q) (wordAdd p r)=wordAdd q r := by
  rw [wordAddComm p q,wordAddAssoc,←wordAddAssoc p p r,wordAddSelf,wordAddComm (unitWord n),wordAddZero]
noncomputable def step {n} {G : MaximalFamily n} (F : Lift G) (T : Transversal G) (c p : Word n) (b : Line T) : (ComplexScalar R) :=
  let u:=wordAdd c b.val
  let t:=wordAdd c (shift T p b).val
  let g:=wordAdd (wordAdd p u) t
  cocycle imaginaryUnit p u*ComplexScalar.star (cocycle imaginaryUnit t g)*(phase (F.sign g)*chi c g)
theorem stepUnit {n} {G : MaximalFamily n} (F : Lift G) (T : Transversal G) (c p : Word n) (b : Line T) :
    normSq (step (R:=R) F T c p b)=1 := by
  unfold step; dsimp only
  simp only [normSq_mul,normSq_star,cocycleNorm]
  unfold chi; generalize F.sign _=s; generalize anti c _=e
  cases s <;> cases e <;> simp only [phase,Bool.false_eq_true,ite_false,ite_true,normSq,re_neg,im_neg,re_one,im_one] <;> grind only
theorem vectorAction {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G)
    (c p : Word n) (i : Basis n) (b : Line T) :
    act p (vector half F T c i b)=fun j=> step F T c p b*vector half F T c i (shift T p b) j := by
  let u:=wordAdd c b.val
  let l:=shift T p b
  let t:=wordAdd c l.val
  let g:=wordAdd (wordAdd p u) t
  have eq : wordAdd p u=wordAdd c (wordAdd b.val p) := by unfold u; rw [wordAddComm p,wordAddAssoc]
  have mem : g∈G.labels := by
    change wordAdd (wordAdd p u) (wordAdd c l.val)∈G.labels
    rw [eq,cancelLeft]; exact (represents T (wordAdd b.val p)).2
  have rg : wordAdd t g=wordAdd p u := by unfold g; rw [wordAddComm t,wordAddCancel]
  let h:=(ofReal half)^n
  let S j:=AnchorCharacterSupport.column (R:=R) F c i j
  let Z:=cocycle (imaginaryUnit (R:=R)) t g
  let η : (ComplexScalar R):=phase (F.sign g)*chi c g
  have one : ComplexScalar.star Z*Z=1:=by rw [ComplexScalar.star_mul_self,cocycleNorm]; rfl
  funext j
  have shiftEq:=AnchorCharacterSupport.coefficientShift (R:=R) F c g t mem i j
  rw [rg] at shiftEq
  change Z*act (wordAdd p u) S j=η*act t S j at shiftEq
  change act p (act u (fun j=> h*S j)) j=(cocycle imaginaryUnit p u*ComplexScalar.star Z*η)*act t (fun j=> h*S j) j
  rw [actProduct,actScale,actScale]
  have eq':=congrArg (fun z=> ComplexScalar.star Z*z) shiftEq
  change ComplexScalar.star Z*(Z*act (wordAdd p u) S j)=ComplexScalar.star Z*(η*act t S j) at eq'
  grind only
theorem analysisAction {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G)
    (c p : Word n) (i : Basis n) (b : Line T) (x : Basis n→ (ComplexScalar R)) :
    analysis half F T c i (act p x) b=ComplexScalar.star (step F T c p b)*analysis half F T c i x (shift T p b) := by
  rw [analysisVector,←adjoint,vectorAction,analysisVector]; unfold innerProduct
  rw [sumOverMulLeft]; apply sumOverCongr; intro j; rw [ComplexScalar.star_mul]; grind only
noncomputable def anchor {n} {G : MaximalFamily n} (T : Transversal G) (c : Word n) : Line T :=
  ⟨representative T c,(represents T c).1⟩
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem anchorOff {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (b : Line T) (off : b≠anchor T c) :
    analysis half F T c i (fun j=> block half F c j i) b=0 := by
  let u:=wordAdd c b.val
  let B:=block half F
  let X:=qubitIndices n
  let W:=wordEntry (imaginaryUnit (R:=R)) u
  have classNe : wordAdd b.val c∉G.labels := by
    intro eq; apply off; apply Subtype.ext
    exact (StabilizerSmallCodes.repClass T c b.val b.property (StabilizerCosetTransform.symm eq)).symm
  have m:=StabilizerOddSector.wordBlock half F u b.val
  have e : wordAdd b.val u=c := by unfold u; rw [wordAddComm b.val,wordAddCancel]
  rw [e] at m
  change matMul X W (B b.val)=matMul X (B c) W at m
  have z : matMul X (B b.val) (B c)=(fun _ _=>0) := by
    rw [blockProduct half h2]; simp only [classNe,ite_false]
  change matMul X (B c) (matMul X W (B c)) i i=0
  rw [←matMulAssoc,←m,matMulAssoc,z]
  change sumOver X (fun j=> W i j*0)=0
  simp only [Lean.Grind.Semiring.mul_zero]
  induction X with
  | nil => rfl
  | cons j X ih => change 0+sumOver X _=0; rw [ih]; grind only
theorem anchorNorm {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) :
    normSq (analysis half F T c i (fun j=> block half F c j i) (anchor T c))=(block half F c i i).re^2 := by
  classical
  let s j:=block half F c j i
  let ψ:=analysis half F T c i s
  let a:=anchor T c
  have norm:=chartNorm half h2 F T c i s
  have col:=congrFun (congrFun (blockIsometry (R:=R) half h2 F c) i) i
  change innerProduct (qubitIndices n) s s=block half F c i i at col
  have rn:=congrArg ComplexScalar.re col
  rw [selfProduct,re_ofReal] at rn
  have val (j : Line T) : normSq (ψ j)=if a=j then normSq (ψ j) else 0 := by
    by_cases eq:a=j
    · simp [eq]
    · simp only [eq,ite_false]; have zz : ψ j=0:=anchorOff half h2 F T c i j (Ne.symm eq)
      rw [zz]; simp only [normSq,re_zero,im_zero]; grind only
  change sumOver T.reps.attach (fun j=> normSq (ψ j))=_ at norm
  rw [sumOverCongr _ val,ExteriorPauliBase.sumOnIndex T.reps.attach a _ (linesNodup T) (List.mem_attach _ _),rn] at norm
  change normSq (ψ a)=_; grind only
end RankSeven.HighestChartAction
end
section
namespace RankSeven.HighestChartMinorTrace
open Lean.Grind Pauli ComplexScalar SymmetricDefect GenericExteriorKernel
open FourCopySectors (rawBlock coefficient Equivariant PermutedList tensorEquivariant)
open PhysicalPairedReduction (dagger)
open ExteriorCuts (Wedge7)
open FrameExteriorSector (sourceTuple framedWord)
open HighestCharacterChart HighestChartAction HighestAnchorPauliTrace
open HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform CharacterFourOrbits
variable {R I J K : Type} [Lean.Grind.CommRing R]
def blade (U : I→ J→ (ComplexScalar R)) := rawBlock .antisymmetric (tensorFour U)
private theorem daggerAlt (U : I→ J→ (ComplexScalar R)) :
    dagger (blade U)=rawBlock .antisymmetric (dagger (tensorFour U)) := by
  funext u v
  rw [AlternatingTrace.alternatingRight _ (by
    intro p hp a b
    exact congrArg ComplexScalar.star (tensorEquivariant U p hp b a)) u v]
  change ComplexScalar.star (FourCopySectors.act (coefficient .antisymmetric) (fun z=> tensorFour U z u) v)=_
  unfold FourCopySectors.act; rw [ComplexExterior.starSumOver]; apply sumOverCongr; intro p
  rw [ComplexScalar.star_mul]; exact congrArg (fun z=> z*ComplexScalar.star (tensorFour U (reorder v p) u)) ((scalarConjugation (R:=R)).fixesInteger _)
theorem bladeGram (xs : List I) (perm : PermutedList (fourIndices xs)) (U : I→ J→ (ComplexScalar R)) (V : I→ K→ (ComplexScalar R))
    (j : Four J) (k : Four K) :
    matMul (fourIndices xs) (dagger (blade U)) (blade V) j k=
      24*rawBlock .antisymmetric (tensorFour (matMul xs (dagger U) V)) j k := by
  let B:=fourIndices xs
  let X:=dagger (tensorFour U)
  let Y:=tensorFour V
  have eqv : Equivariant X:= fun p hp a b=> congrArg ComplexScalar.star (tensorEquivariant U p hp b a)
  have e : matMul B (dagger (blade U)) (blade V)=
      rawBlock .antisymmetric (rawBlock .antisymmetric (matMul B X Y)) := by
    rw [daggerAlt]; change matMul B (rawBlock .antisymmetric X) (rawBlock .antisymmetric Y)=_
    rw [←FourCopySectors.blockLeft,←FourCopySectors.blockRight B perm .antisymmetric X Y eqv]
  have dg : dagger (tensorFour U)=tensorFour (dagger U) := by
    unfold dagger; rw [PhysicalPairedReduction.conjugateFour,←fourTranspose]
  have scaled:=FourCopySectors.actProduct .antisymmetric .antisymmetric (fun a=> matMul B X Y a k) j
  change rawBlock .antisymmetric (rawBlock .antisymmetric (matMul B X Y)) j k=_ at scaled
  have q : matMul B X Y=tensorFour (matMul xs (dagger U) V) := by unfold X Y B; rw [dg,←fourMatMul]
  rw [e,scaled,if_pos rfl]; change 24*rawBlock .antisymmetric (matMul B X Y) j k=_; rw [q]
def columns {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G) (c : Word n) (i : Basis n)
    (A : Basis n→ J→ (ComplexScalar R)) (b : Line T) (j : J) := analysis half F T c i (fun r=> A r j) b
def moved {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G) (c : Word n) (i : Basis n)
    (A : Basis n→ J→ (ComplexScalar R)) (p : Word n) (b : Line T) (j : J) := analysis half F T c i (act p (fun r=> A r j)) b
private theorem bladeScale (z : (ComplexScalar R)) (M : J→ K→ (ComplexScalar R)) : blade (fun j k=> z*M j k)=fun j k=> z^4*blade M j k := by
  funext j k; unfold blade rawBlock FourCopySectors.act
  rw [sumOverMulLeft]; apply sumOverCongr; intro p; unfold tensorFour tensor; grind only
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem physicalBladeGram {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (A : Basis n→ Fin 7→ (ComplexScalar R)) (p : Word n) (w : Wedge7) :
    let h:=(block half F c i i).re
    let U:=columns half F T c i A
    let V:=moved half F T c i A p
    let x:=sourceTuple w
    sumOver (fourIndices T.reps.attach) (fun r=> ComplexScalar.star (blade U r x)*blade V r x)=
      24*(ofReal h)^4*wordExpectation A p w := by
  classical
  let h:=(block half F c i i).re
  let U:=columns half F T c i A
  let V:=moved half F T c i A p
  let x:=sourceTuple w
  have m : matMul T.reps.attach (dagger U) V=(fun j k=> ofReal h*framedWord A p j k) := by
    funext j k; exact chartGram half h2 F T c i (fun r=> A r j) (act p (fun r=> A r k))
  have e:=bladeGram T.reps.attach (FourCopySectors.fullPermuted _ (linesNodup T) (fun r=> List.mem_attach _ _)) U V x x
  rw [m] at e
  change _=24*blade (fun j k=> ofReal h*framedWord A p j k) x x at e
  rw [bladeScale] at e
  change _=24*((ofReal h)^4*rawBlock .antisymmetric (tensorFour (framedWord A p)) x x) at e
  rw [AlternatingTrace.alternatingSortedEntry _ (tensorEquivariant _) w w,FrameExteriorSector.tensorExteriorSector,←wordExpectationMinor] at e
  change sumOver _ (fun r=> ComplexScalar.star (blade U r x)*blade V r x)=24*((ofReal h)^4)*wordExpectation A p w
  exact e.trans (by grind only)
def fourMap {A D : Type} (f : A→ D) (r : Four A) : Four D := ((f r.1.1,f r.1.2),(f r.2.1,f r.2.2))
def fourProduct {A : Type} (f : A→ (ComplexScalar R)) (r : Four A) := (f r.1.1*f r.1.2)*(f r.2.1*f r.2.2)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem movedBlade {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G) (c p : Word n) (i : Basis n)
    (A : Basis n→ J→ (ComplexScalar R)) (r : Four (Line T)) (x : Four J) :
    blade (moved half F T c i A p) r x=
      fourProduct (fun u=> ComplexScalar.star (step F T c p u)) r*blade (columns half F T c i A) (fourMap (shift T p) r) x := by
  unfold blade
  rw [AlternatingTrace.alternatingRight _ (tensorEquivariant _) r,
    AlternatingTrace.alternatingRight _ (tensorEquivariant _) (fourMap (shift T p) r)]
  unfold FourCopySectors.act; rw [sumOverMulLeft]
  apply sumOverCongr; intro σ
  unfold tensorFour tensor moved fourProduct fourMap columns
  simp only [analysisAction]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem fourStepUnit {n} {G : MaximalFamily n} (F : Lift G) (T : Transversal G) (c p : Word n) (r : Four (Line T)) :
    normSq (fourProduct (R:=R) (fun u=> ComplexScalar.star (step F T c p u)) r)=1 := by
  unfold fourProduct; simp only [normSq_mul,normSq_star,stepUnit,Lean.Grind.Semiring.one_mul]
theorem wordOrbitTrace {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (A : Basis n→ Fin 7→ (ComplexScalar R)) (p : Word n) (w : Wedge7) :
    let h:=(block half F c i i).re
    let D:=fun r=> blade (columns half F T c i A) r (sourceTuple w)
    sumOver (fourIndices T.reps.attach) (fun r=>(ComplexScalar.star (D r)*(fourProduct (fun u=> ComplexScalar.star (step F T c p u)) r*D (fourMap (shift T p) r))).re)=
      24*h^4*(wordExpectation A p w).re := by
  have e:=congrArg ComplexScalar.re (physicalBladeGram half h2 F T c i A p w)
  rw [(HighestCosetFourier.realSum _ _).1] at e
  simp only [movedBlade] at e
  refine e.trans ?_
  let h:=(block half F c i i).re
  let z:=wordExpectation A p w
  change ((24*(ofReal h)^4)*z).re=24*h^4*z.re
  rw [←PhysicalPairedReduction.realEmbeddingPow]
  have cc : (24:(ComplexScalar R))=ofReal (24:R):=rfl
  rw [cc]; simp only [re_mul,im_mul,re_ofReal,im_ofReal]; grind only
end RankSeven.HighestChartMinorTrace
end
section
namespace RankSeven.HighestChartSelection
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup
open StabilizerCharacterBasis StabilizerCosetTransform CharacterFourOrbits StabilizerPairedCharacters
open HighestCharacterChart HighestChartAction HighestChartMinorTrace PhysicalAntiQuartic AnchorSteiner
variable {R J : Type} [Lean.Grind.CommRing R]
private theorem cocNorm {n} (p q : Word n) : normSq (cocycle (imaginaryUnit (R:=R)) p q)=1 := by
  induction p with
  | empty => cases q; change normSq (1:(ComplexScalar R))=1; unfold normSq; rw [re_one,im_one]; grind only
  | cons a p ih => cases q with | cons b q =>
      rw [cocycle,normSq_mul,ih]; cases a <;> cases b <;> simp only [axisCocycle,normSq,imaginaryUnit,re_one,im_one,re_neg,im_neg] <;> grind only
private theorem cocFour {n} (p q : Word n) : (cocycle (imaginaryUnit (R:=R)) p q)^4=1 := by
  rw [cocyclePhaseBits _ imaginaryUnit_sq]
  have e:=imaginaryUnit_fourth (R:=R)
  cases negativeProduct p q <;> cases anti p q <;> simp [phase] <;> grind only
theorem stable {n} {G : MaximalFamily n} (T : Transversal G) (g : Word n) (hg : g∈G.labels) (b : Line T) :
    shift T g b=b := by
  apply Subtype.ext; apply StabilizerSmallCodes.repClass _ _ _ b.property
  change wordAdd (wordAdd b.val g) b.val∈G.labels
  rwa [wordAddComm b.val g,wordAddCancel]
theorem stableStep {n} {G : MaximalFamily n} (F : Lift G) (T : Transversal G) (c g : Word n) (hg : g∈G.labels) (b : Line T) :
    ComplexScalar.star (step (R:=R) F T c g b)=phase (F.sign g)*chi b.val g := by
  let u:=wordAdd c b.val
  unfold step; rw [stable T g hg b]; dsimp only; rw [wordAddCancel]
  change ComplexScalar.star (cocycle imaginaryUnit g u*ComplexScalar.star (cocycle imaginaryUnit u g)*(phase (F.sign g)*chi c g))=_
  rw [cocycleSwap (imaginaryUnit (R:=R)) g u]
  have norm:=ComplexScalar.star_mul_self (cocycle (imaginaryUnit (R:=R)) u g)
  rw [cocNorm] at norm
  have z : ofReal (1:R)=(1:(ComplexScalar R)):=rfl
  rw [z] at norm
  have mult : chi g u*cocycle imaginaryUnit u g*ComplexScalar.star (cocycle imaginaryUnit u g)=(chi g u:(ComplexScalar R)):=by grind only
  rw [mult]; unfold u
  rw [show (chi g (wordAdd c b.val):(ComplexScalar R))=chi (wordAdd c b.val) g from by unfold chi;rw [antiSymm],StabilizerOddSector.charAddLeft]
  unfold chi
  cases anti c g <;> cases anti b.val g <;> cases F.sign g <;>
    apply ComplexScalar.ext <;> simp [phase] <;> grind only
theorem rowEigen {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G) (c g : Word n) (hg : g∈G.labels)
    (i : Basis n) (b : Line T) (x : Basis n→ (ComplexScalar R)) :
    analysis half F T c i (act g x) b=(phase (F.sign g)*chi b.val g)*analysis half F T c i x b := by
  rw [analysisAction,stable T g hg,stableStep F T c g hg]
theorem phaseRow {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G) (c g p : Word n) (hg : g∈G.labels)
    (i : Basis n) (b : Line T) (x : Basis n→ (ComplexScalar R)) :
    cocycle imaginaryUnit g p*analysis half F T c i (act (wordAdd p g) x) b=
    (phase (F.sign g)*chi b.val g)*analysis half F T c i (act p x) b := by
  have eq:=rowEigen half F T c g hg i b (act p x)
  have m (j : Basis n) := actProduct (R:=R) g p x j
  rw [wordAddComm g p] at m
  rw [funext m] at eq
  rw [analysisVector] at eq
  unfold HighestCodeLocalization.innerProduct at eq
  rw [←eq,analysisVector]; unfold HighestCodeLocalization.innerProduct
  rw [sumOverMulLeft]; apply sumOverCongr; intro j; grind only
private theorem rowMul {I K : Type} (U : I→ K→ (ComplexScalar R)) (z : I→ (ComplexScalar R)) (r : Four I) (x : Four K) :
    blade (fun b j=> z b*U b j) r x=fourProduct z r*blade U r x := by
  unfold blade
  rw [AlternatingTrace.alternatingRight _ (FourCopySectors.tensorEquivariant _) r,
    AlternatingTrace.alternatingRight _ (FourCopySectors.tensorEquivariant _) r]
  unfold FourCopySectors.act; rw [sumOverMulLeft]; apply sumOverCongr; intro σ
  unfold tensorFour tensor fourProduct; grind only
def parity {n} {G : MaximalFamily n} {T : Transversal G} (r : Four (Line T)) (g : Word n) :=
  ((anti r.1.1.val g ^^ anti r.1.2.val g) ^^ anti r.2.1.val g) ^^ anti r.2.2.val g
theorem translatedBlade {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G) (c g p : Word n) (hg : g∈G.labels)
    (i : Basis n) (A : Basis n→ J→ (ComplexScalar R)) (r : Four (Line T)) (x : Four J) :
    blade (moved half F T c i A (wordAdd p g)) r x=phase (parity r g)*blade (moved half F T c i A p) r x := by
  let U (p : Word n):=moved half F T c i A p
  let u:=cocycle (imaginaryUnit (R:=R)) g p
  let η (b : Line T) : (ComplexScalar R):=phase (F.sign g)*chi b.val g
  let z (p : Word n):=blade (U p) r x
  have m : (fun b j=> u*U (wordAdd p g) b j)=(fun b j=>η b*U p b j):=by
    funext b j; exact phaseRow half F T c g p hg i b (fun t=> A t j)
  have prod:=congrArg (fun M=> blade M r x) m
  change blade (fun b j=> u*U (wordAdd p g) b j) r x=blade (fun b j=>η b*U p b j) r x at prod
  rw [rowMul (U (wordAdd p g)) (fun _=> u),rowMul (U p) η] at prod
  have unit : fourProduct (fun _ : Line T=> u) r=1:=by
    have e:=cocFour (R:=R) g p; change u^4=1 at e; unfold fourProduct; grind only
  have amp : fourProduct η r=phase (parity r g) := by
    unfold fourProduct η parity chi
    cases F.sign g <;> cases anti r.1.1.val g <;> cases anti r.1.2.val g <;> cases anti r.2.1.val g <;> cases anti r.2.2.val g <;>
      simp [phase] <;> grind only
  rw [unit,Lean.Grind.Semiring.one_mul,amp] at prod; exact prod
def affine {n} {G : MaximalFamily n} {T : Transversal G} (r : Four (Line T)) := plane r.1.1 r.1.2 r.2.1 r.2.2
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem offPlane {n} {G : MaximalFamily n} (half : R) (F : Lift G) (T : Transversal G) (c : Word n)
    (i : Basis n) (A : Basis n→ J→ (ComplexScalar R)) (r : Four (Line T)) (x : Four J) (off : ¬affine r) :
    sumOver (words n) (fun p=> blade (moved half F T c i A p) r x)=0 := by
  let f (p : Word n):=blade (moved half F T c i A p) r x
  have ex : ∃g∈G.labels, parity r g=true:=by
    apply Classical.byContradiction; intro no; apply off
    apply (AnchorCharacterSupport.parityCriterion ..).mpr; intro g hg
    cases e:parity r g with
    | false => exact e
    | true => exact False.elim (no ⟨g,hg,e⟩)
  obtain ⟨g,hg,odd⟩:=ex
  have row (p : Word n) : f (wordAdd p g)=(-1)*f p:=by unfold f; rw [translatedBlade half F T c g p hg,odd]; rfl
  have eq:=AntiPairIncidence.sumShift g f
  rw [sumOverCongr _ row,←sumOverMulLeft] at eq
  have a:=congrArg ComplexScalar.re eq; have b:=congrArg ComplexScalar.im eq
  apply ComplexScalar.ext <;> simp at a b ⊢ <;> grind only
omit [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem shiftAffine {n} {G : MaximalFamily n} (T : Transversal G) (p : Word n) (r : Four (Line T)) :
    affine (fourMap (shift T p) r) ↔ affine r := by
  have same (b : Line T) (g : Word n) (hg : g∈G.labels) :
      anti (shift T p b).val g=(anti b.val g ^^ anti p g) := by
    have h:=(G.criterion _).mp (represents T (wordAdd b.val p)).2 g hg
    rw [antiAddLeft,antiAddLeft] at h
    change anti (representative T (wordAdd b.val p)) g=_
    cases x:anti b.val g <;> cases y:anti p g <;> cases z:anti (representative T (wordAdd b.val p)) g <;> simp_all
  have eq (g : Word n) (hg : g∈G.labels) : parity (fourMap (shift T p) r) g=parity r g:=by
    unfold parity fourMap; simp only [same _ g hg]
    cases anti r.1.1.val g <;> cases anti r.1.2.val g <;> cases anti r.2.1.val g <;> cases anti r.2.2.val g <;> cases anti p g <;> rfl
  unfold affine; rw [AnchorCharacterSupport.parityCriterion,AnchorCharacterSupport.parityCriterion]
  change (∀g∈G.labels, parity (fourMap (shift T p) r) g=false)↔(∀g∈G.labels,parity r g=false)
  exact ⟨fun h g hg=>(eq g hg).symm.trans (h g hg),fun h g hg=>(eq g hg).trans (h g hg)⟩
noncomputable def masked {n} {G : MaximalFamily n} {T : Transversal G} (D : Four (Line T)→ (ComplexScalar R)) (r : Four (Line T)) : (ComplexScalar R) :=
  @ite (ComplexScalar R) (affine r) (Classical.propDecidable _) (D r) 0
theorem planeTrace {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (A : Basis n→ Fin 7→ (ComplexScalar R)) (w : ExteriorCuts.Wedge7) :
    let h:=(block half F c i i).re
    let D:=fun r=> blade (columns half F T c i A) r (FrameExteriorSector.sourceTuple w)
    sumOver (words n) (fun p=> sumOver (fourIndices T.reps.attach)
      (fun r=>(ComplexScalar.star (masked D r)*(fourProduct (fun u=> ComplexScalar.star (step F T c p u)) r*masked D (fourMap (shift T p) r))).re))=
      24*h^4*sumOver (words n) (fun p=>(HighestAnchorPauliTrace.wordExpectation A p w).re) := by
  classical
  let B:=fourIndices T.reps.attach
  let x:=FrameExteriorSector.sourceTuple w
  let D r:=blade (columns half F T c i A) r x
  let V:=masked D
  let phase4 (p : Word n) (r : Four (Line T)):=fourProduct (fun u=> ComplexScalar.star (step (R:=R) F T c p u)) r
  let m (p : Word n):=fourMap (shift T p)
  let row (f : Four (Line T)→ (ComplexScalar R)) (p : Word n) (r : Four (Line T)):=(ComplexScalar.star (f r)*(phase4 p r*f (m p r))).re
  have same (r : Four (Line T)) : sumOver (words n) (fun p=> row V p r)=sumOver (words n) (fun p=> row D p r) := by
    by_cases yes:affine r
    · apply sumOverCongr; intro p; have other:affine (m p r):=(shiftAffine T p r).mpr yes
      simp only [row,V,masked,yes,other,ite_true]
    · have eq : sumOver (words n) (fun p=> phase4 p r*D (m p r))=0:=by
        have e:=offPlane half F T c i A r x yes; simp only [movedBlade] at e; exact e
      have en:=congrArg ComplexScalar.re (congrArg (fun q=> ComplexScalar.star (D r)*q) eq)
      change (ComplexScalar.star (D r)*sumOver (words n) _).re=(ComplexScalar.star (D r)*0).re at en
      rw [sumOverMulLeft,(HighestCosetFourier.realSum _ _).1,Lean.Grind.Semiring.mul_zero,re_zero] at en
      have z : V r=0:=by simp only [V,masked,yes,ite_false]
      have same0 (p : Word n) : row V p r=0:=by unfold row; rw [z]; simp; grind only
      change sumOver (words n) (fun p=> row D p r)=0 at en
      rw [en,sumOverCongr _ same0]
      generalize words n=ps; induction ps with
      | nil => rfl
      | cons p ps ih => change 0+sumOver ps _=0; rw [ih]; grind only
  let h:=(block half F c i i).re
  change sumOver (words n) (fun p=> sumOver B (row V p))=24*h^4*_
  rw [sumOverSwap,sumOverCongr B same,sumOverSwap B (words n),sumOverMulLeft (words n) _ (24*h^4)]
  apply sumOverCongr; intro p; exact wordOrbitTrace half h2 F T c i A p w
end RankSeven.HighestChartSelection
end
section
namespace RankSeven.HighestChartOrbitPrice
open Lean.Grind Pauli ComplexScalar SymmetricDefect GenericExteriorKernel
open HeavyPauliGroup StabilizerCosetTransform CharacterFourOrbits
open HighestCharacterChart HighestChartAction HighestChartMinorTrace HighestChartSelection
open AnchorSteinerTest (mass)
open AnchorOrbitBound (gate orbitCount occupationPrice)
open FiniteProjectionAngles
variable {R I : Type} [Lean.Grind.CommRing R]
def occ (r : Four I) := [r.1.1,r.1.2,r.2.1,r.2.2]
theorem posMem (r : Four I) (k : Fin 4) : position r k∈occ r := by
  have ex : k=0∨k=1∨k=2∨k=3:=by omega
  rcases ex with h|h|h|h <;> subst h <;> simp [occ,position]
private theorem fullFour (L : List I) (full : ∀i,i∈L) (r : Four I) : r∈fourIndices L :=
  HyperplaneInduction.pairMember (HyperplaneInduction.pairMember (full _) (full _))
    (HyperplaneInduction.pairMember (full _) (full _))
theorem moveTwice {n} {G : MaximalFamily n} (T : Transversal G) (p : Word n) (r : Four (Line T)) :
    fourMap (shift T p) (fourMap (shift T p) r)=r := by simp only [fourMap,shiftTwice]
theorem movePerm {n} {G : MaximalFamily n} (T : Transversal G) (p : Word n) :
    ((fourIndices T.reps.attach).map (fourMap (shift T p))).Perm (fourIndices T.reps.attach) := by
  classical
  let B:=fourIndices T.reps.attach
  let m:=fourMap (shift T p)
  have inv (r : Four (Line T)) : m (m r)=r:=moveTwice T p r
  have nd : B.Nodup:=
    HyperplaneInduction.pairsNodup _ _ (HyperplaneInduction.pairsNodup _ _ (linesNodup T) (linesNodup T))
      (HyperplaneInduction.pairsNodup _ _ (linesNodup T) (linesNodup T))
  have inj {r s : Four (Line T)} (h:m r=m s) : r=s:=by have eq:=congrArg m h; rwa [inv,inv] at eq
  have nn : (B.map m).Nodup:=List.Pairwise.map _ (fun _ _ neq eq=> neq (inj eq)) nd
  have full (r : Four (Line T)) : r∈B:=fullFour _ (fun b=> List.mem_attach _ b) r
  apply List.perm_iff_count.mpr; intro r
  have mem : r∈B.map m:=List.mem_map.mpr ⟨m r,full _,inv r⟩
  change (B.map m).count r=B.count r; rw [nn.count,nd.count]; simp only [mem,full,ite_true]
theorem moveOcc {n} {G : MaximalFamily n} (T : Transversal G) (p : Word n) (a : Line T) (r : Four (Line T)) :
    a∈occ (fourMap (shift T p) r) ↔ shift T p a∈occ r := by
  have e (b : Line T) : a=shift T p b ↔ shift T p a=b:=by
    constructor
    · intro h; rw [h,shiftTwice]
    · intro h; rw [←h,shiftTwice]
  simp only [occ,fourMap,List.mem_cons,List.not_mem_nil,or_false,e]
private theorem zeros {B H : Type} [Lean.Grind.CommRing H] (xs : List B) : sumOver xs (fun _=>(0:H))=0 := by
  induction xs with | nil => rfl | cons i xs ih => change 0+sumOver xs _=0; rw [ih]; grind only
open HighestAnchorPauliTrace (headFrame wordExpectation)
open FrameExteriorSector (sourceTuple)
open StabilizerCharacterBasis (Lift block)
open UpperPairCap (walls)
theorem fixedAnchor {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (c : Word n) (i : Basis n) (A : Basis n→ Fin 7→ (ComplexScalar R)) (v : Basis n→ (ComplexScalar R)) (w : ExteriorCuts.Wedge7) (hw : w∈walls)
    (r : Four (Line T)) (off : anchor T c∉occ r) :
    let H:=headFrame A (fun j=> block half F c j i) v
    blade (columns half F T c i H) r (sourceTuple w)=0 := by
  let H:=headFrame A (fun j=> block half F c j i) v
  have head : ∀w∈walls,w.i=0:=by decide
  have av (b : Line T) (hb : b∈occ r) : columns half F T c i H b w.i=0 := by
    rw [head w hw]; exact anchorOff half h2 F T c i b (fun eq=> off (eq ▸ hb))
  change blade (columns half F T c i H) r (sourceTuple w)=0
  unfold blade FourCopySectors.rawBlock FourCopySectors.act
  have one (p : ExteriorPauliBase.Permutation) :
      tensorFour (columns half F T c i H) (reorder r p) (sourceTuple w)=0 := by
    unfold tensorFour tensor reorder sourceTuple; rw [av _ (posMem r _)]; grind only
  simp only [one,Lean.Grind.Semiring.mul_zero,zeros]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem sumLE {B : Type} (xs : List B) (f g : B→ R) (le : ∀w∈xs,f w≤ g w) : sumOver xs f≤ sumOver xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i xs ih =>
    have a:=le i List.mem_cons_self; have b:=ih (fun w hw=> le w (List.mem_cons_of_mem i hw))
    change f i+sumOver xs f≤ g i+sumOver xs g; grind only
private theorem countFour {A : Type} [DecidableEq A] (L : List A) (nd : L.Nodup) (full : ∀a,a∈L)
    (r : Four A) (q : R) (nn : 0≤ q) :
    sumOver L (fun a=> if a∈occ r then q else 0)≤4*q := by
  let test (j a : A):=if j=a then q else 0
  let f a:=test r.1.1 a+test r.1.2 a+test r.2.1 a+test r.2.2 a
  have e (a : A) : (if a∈occ r then q else 0)≤ f a := by
    unfold f test; simp only [occ,List.mem_cons,List.not_mem_nil,or_false]
    have flip (j : A) : (if j=a then q else 0)=(if a=j then q else 0):=by
      by_cases h:j=a
      · subst j; rfl
      · simp only [h,Ne.symm h,ite_false]
    rw [flip,flip,flip,flip]
    by_cases h:a=r.1.1 <;> by_cases k:a=r.1.2 <;> by_cases l:a=r.2.1 <;> by_cases m:a=r.2.2 <;>
      simp [h,k,l,m] <;> grind only
  have sum (j : A) : sumOver L (test j)=q:=ExteriorPauliBase.sumOnIndex L j (fun _=> q) nd (full j)
  have bound:=sumLE L _ _ (fun a _=> e a)
  unfold f at bound; simp only [sumOverAdd,sum] at bound; grind only
theorem orbitFour {n} {G : MaximalFamily n} (F : Lift G) (T : Transversal G) (a : Line T) (c : Word n) (V : Four (Line T)→ (ComplexScalar R))
    (supported : ∀r,a∉occ r → V r=0) :
    let B:=fourIndices T.reps.attach
    sumOver (words n) (fun p=> sumOver B (fun r=>(ComplexScalar.star (V r)*(fourProduct (fun u=> ComplexScalar.star (step F T c p u)) r*V (fourMap (shift T p) r))).re))
      ≤ (2:R)^n*(4*mass B V) := by
  classical
  let B:=fourIndices T.reps.attach
  let price (b : Line T):=mass B (gate b occ V)
  let e (p : Word n):=sumOver B (fun r=>(ComplexScalar.star (V r)*(fourProduct (fun u=> ComplexScalar.star (step F T c p u)) r*V (fourMap (shift T p) r))).re)
  have bound : sumOver (words n) e≤ sumOver (words n) (fun p=> price (shift T p a)):=by
    apply sumLE; intro p _
    exact occupationPrice T a p B occ (fourMap (shift T p)) V (fourProduct (fun u=> ComplexScalar.star (step F T c p u)))
      (movePerm T p) (moveTwice T p) (moveOcc T p a) supported (fourStepUnit F T c p)
  rw [orbitCount T a price] at bound
  have total : sumOver T.reps.attach price≤4*mass B V:=by
    change sumOver T.reps.attach (fun b=> sumOver B (fun r=> normSq (gate b occ V r)))≤4*sumOver B (fun r=> normSq (V r))
    rw [sumOverSwap,sumOverMulLeft B _ 4]
    apply sumLE; intro r _
    have point (b : Line T) : normSq (gate b occ V r)=(if b∈occ r then normSq (V r) else 0):=by by_cases t:b∈occ r <;> simp [gate,t]
    rw [sumOverCongr _ point]
    apply Std.le_trans _ (countFour _ (linesNodup T) (fun b=> List.mem_attach _ b) r (normSq (V r)) (normSq_nonnegative (V r)))
    apply sumLE; intro b _; by_cases t:b∈occ r <;> simp [t]
  have pos (k : Nat) : 0≤(2:R)^k:=by
    induction k with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Std.le_of_lt Lean.Grind.OrderedRing.zero_lt_one
    | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by have :=Lean.Grind.OrderedRing.zero_lt_one (R:=R); grind only)
  exact Std.le_trans bound (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left total (pos n))
theorem physicalOrbitPrice {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (A : Basis n→ Fin 7→ (ComplexScalar R)) (v : Basis n→ (ComplexScalar R)) (w : ExteriorCuts.Wedge7) (hw : w∈walls) :
    let h:=(block half F c i i).re
    let H:=headFrame A (fun j=> block half F c j i) v
    let D:=fun r=> blade (columns half F T c i H) r (sourceTuple w)
    24*h^4*half^n*sumOver (words n) (fun p=>(wordExpectation H p w).re)≤4*mass (fourIndices T.reps.attach) (masked D) := by
  classical
  let h:=(block half F c i i).re
  let H:=headFrame A (fun j=> block half F c j i) v
  let D:=fun r=> blade (columns half F T c i H) r (sourceTuple w)
  let a:=anchor T c
  let B:=fourIndices T.reps.attach
  let W:=sumOver (words n) (fun p=>(wordExpectation H p w).re)
  have av (r : Four (Line T)) (off : a∉occ r) : masked D r=0 := by
    have zero : D r=0:=fixedAnchor half h2 F T c i A v w hw r off
    by_cases aff:affine r <;> simp only [masked,zero,aff,ite_false,ite_true]
  have price:=orbitFour F T a c (masked D) av
  have e:=planeTrace half h2 F T c i H w
  change _=24*h^4*W at e
  have bound : 24*h^4*W≤(2:R)^n*(4*mass B (masked D)):=e ▸ price
  have nn (k : Nat) : 0≤ half^k := by
    induction k with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Std.le_of_lt Lean.Grind.OrderedRing.zero_lt_one
    | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by have :=Lean.Grind.OrderedRing.zero_lt_one (R:=R); grind only)
  have sc:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left bound (nn n)
  have inv:=SectorDefectAccounting.dimensionInverse half h2 n
  rw [←Lean.Grind.Semiring.mul_assoc (half^n) ((2:R)^n),
    Lean.Grind.CommSemiring.mul_comm (half^n) ((2:R)^n),inv,Lean.Grind.Semiring.one_mul,
    ←Lean.Grind.Semiring.mul_assoc (half^n) (24*h^4),Lean.Grind.CommSemiring.mul_comm (half^n) (24*h^4)] at sc
  exact sc
end RankSeven.HighestChartOrbitPrice
end

section
namespace RankSeven.HighestTripleCounting
open Lean.Grind Pauli ComplexScalar AnchorScoreEnumeration
open HeavyPauliGroup StabilizerCosetTransform CharacterFourOrbits AnchorSteiner
open HighestFivePairMinors (coefficient)
open AnchorVacantScore (sites)
variable {R I : Type} [Lean.Grind.CommRing R]
private theorem app {J : Type} (L M : List J) (f : J→ R) : sumOver (L++M) f=sumOver L f+sumOver M f := by
  induction L with | nil => change _=0+_; grind only | cons i L ih => change f i+sumOver (L++M) f=f i+sumOver L f+sumOver M f; rw [ih]; grind only
private theorem sumMap {J K : Type} (L : List J) (g : J→ K) (f : K→ R) : sumOver (L.map g) f=sumOver L (fun i=> f (g i)) := by
  simp only [sumOver,List.map_map,Function.comp_def]
theorem doubleSheet (L : List I) (f : I→ I→ R) (symm : ∀i j,f j i=f i j) (diag : ∀i,f i i=0) :
    sumOver L (fun i=> sumOver L (f i))=2*sumOver (pairList L) (fun p=> f p.1 p.2) := by
  induction L with
  | nil => change 0=2*0; grind only
  | cons i L ih =>
    have e (j : I):sumOver (i::L) (f j)=f i j+sumOver L (f j):=by change f j i+_= _; rw [symm i j]; rfl
    change (f i i+sumOver L (f i))+sumOver L (fun j=> sumOver (i::L) (f j))=_
    rw [diag,sumOverCongr L e,sumOverAdd,ih,pairList,app,sumMap]; grind only
theorem tripleSheet (L : List I) (f : I→ I→ I→ R)
    (s12 : ∀i j k,f j i k=f i j k) (s23 : ∀i j k,f i k j=f i j k) (diag : ∀i k,f i i k=0) :
    sumOver L (fun i=> sumOver L (fun j=> sumOver L (f i j)))=6*sumOver (tripleList L) (fun p=> f p.1 p.2.1 p.2.2) := by
  have xx (i j : I) : f i j i=0:=by rw [s23 i i j,diag]
  have yy (i j : I) : f i j j=0:=by rw [s12 j i j,xx]
  have zs {A : Type} (xs : List A) : sumOver xs (fun _=>(0:R))=0:=by
    induction xs with | nil => rfl | cons a xs ih => change 0+sumOver xs _=0; rw [ih]; grind only
  induction L with
  | nil => change 0=6*0; grind only
  | cons i L ih =>
    have inner (u v : I) : sumOver (i::L) (f u v)=f u v i+sumOver L (f u v):=rfl
    have cyc (u v : I) : f u v i=f i u v := (s23 u i v).trans (s12 i u v)
    have one (u : I) : sumOver (i::L) (fun v=> sumOver (i::L) (f u v))=
        sumOver L (f i u)+sumOver L (f i u)+sumOver L (fun v=> sumOver L (f u v)) := by
      change sumOver (i::L) (f u i)+sumOver L (fun v=> sumOver (i::L) (f u v))=_
      rw [inner,yy]; simp only [inner,cyc,sumOverAdd]
      have e : f u i=f i u:=funext (s12 i u)
      rw [e]; grind only
    change sumOver (i::L) (fun v=> sumOver (i::L) (f i v))+sumOver L (fun u=> sumOver (i::L) (fun v=> sumOver (i::L) (f u v)))=_
    have d0 : f i i=fun _=>0:=funext (diag i)
    rw [one]; simp only [one,sumOverAdd,d0,zs,ih,doubleSheet L (f i) (s23 i) (yy i),tripleList,app,sumMap]
    grind only
noncomputable def price {n} {G : MaximalFamily n} {T : Transversal G} (a : Line T)
    (y : Line T→ (ComplexScalar R)) (Y : Fin 5→ Line T→ (ComplexScalar R)) (p : Fin 5×Fin 5) (i j k : Line T) :=
  if hit a i j k then normSq (coefficient y Y (i,j,k) p) else 0
private theorem hitEq {n} {G : MaximalFamily n} {T : Transversal G} (a i j k : Line T) :
    hit a i j k=true ↔ plane a i j k := @decide_eq_true_eq _ (Classical.propDecidable _) |> Iff.of_eq
theorem anchoredTriples {n} {G : MaximalFamily n} {T : Transversal G} (a : Line T) (L : List (Line T))
    (y : Line T→ (ComplexScalar R)) (Y : Fin 5→ Line T→ (ComplexScalar R)) (p : Fin 5×Fin 5) :
    sumOver L (fun i=> sumOver L (fun j=> sumOver L (price a y Y p i j)))=
      6*sumOver (sites a L) (fun t=> normSq (coefficient y Y t p)) := by
  let f:=price a y Y p
  have nz (z : (ComplexScalar R)) : normSq (-z)=normSq z:=by simp only [normSq,re_neg,im_neg]; grind only
  have zero : normSq (0:(ComplexScalar R))=0:=by simp only [normSq,re_zero,im_zero]; grind only
  have symm1 (i j k : Line T) : f j i k=f i j k:=by
    have eq : coefficient y Y (j,i,k) p= -coefficient y Y (i,j,k) p:=by unfold coefficient; grind only
    unfold f price; rw [eq,nz]
    have cond : hit a j i k=hit a i j k:=by
      have e:hit a j i k=true ↔ hit a i j k=true:= (hitEq ..).trans ((swapAnchorTriple ..).trans (hitEq ..).symm)
      cases x:hit a j i k <;> cases z:hit a i j k <;> simp_all
    rw [cond]
  have symm2 (i j k : Line T) : f i k j=f i j k:=by
    have eq : coefficient y Y (i,k,j) p= -coefficient y Y (i,j,k) p:=by unfold coefficient; grind only
    unfold f price; rw [eq,nz]
    have cond : hit a i k j=hit a i j k:=by
      have e:hit a i k j=true ↔ hit a i j k=true:= (hitEq ..).trans ((swapTail ..).trans (hitEq ..).symm)
      cases x:hit a i k j <;> cases z:hit a i j k <;> simp_all
    rw [cond]
  have diag (i k : Line T) : f i i k=0:=by
    have eq : coefficient y Y (i,i,k) p=0:=by unfold coefficient; grind only
    unfold f price; rw [eq,zero]; split <;> rfl
  have eq:=tripleSheet L f symm1 symm2 diag
  apply eq.trans; apply congrArg (fun z=>6*z)
  have filt {J : Type} (xs : List J) (b : J→ Bool) (u : J→ R) :
      sumOver xs (fun z=> if b z then u z else 0)=sumOver (xs.filter b) u := by
    induction xs with | nil => rfl | cons i xs ih => cases t:b i <;> simp [sumOver,t] at ih ⊢ <;> grind only
  exact filt (tripleList L) (fun t=> hit a t.1 t.2.1 t.2.2) (fun t=> normSq (coefficient y Y t p))
end RankSeven.HighestTripleCounting
end
section
namespace RankSeven.HighestAnchorCoefficient
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel ExteriorPauliBase
open HeavyPauliGroup StabilizerCosetTransform CharacterFourOrbits AnchorSteiner
open HighestCharacterChart HighestChartAction HighestChartMinorTrace HighestChartSelection HighestChartOrbitPrice
open HighestFivePairMinors (coefficient)
variable {R I : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
def det3 (v f g : I→ (ComplexScalar R)) (i j k : I) :=
  v i*(f j*g k-f k*g j)-v j*(f i*g k-f k*g i)+v k*(f i*g j-f j*g i)
theorem laplace {K : Type} (U : I→ K→ (ComplexScalar R)) (i j k l : I) (a b c d : K) :
    let s:=fun t=> U t a
    let v:=fun t=> U t b
    let f:=fun t=> U t c
    let g:=fun t=> U t d
    blade U ((i,j),(k,l)) ((a,b),(c,d))=
      s i*det3 v f g j k l-s j*det3 v f g i k l+s k*det3 v f g i j l-s l*det3 v f g i j k := by
  let r:Four I:=((i,j),(k,l))
  let x:Four K:=((a,b),(c,d))
  let sign (p:Permutation):(ComplexScalar R):=Int.cast (FourCopySectors.coefficient .antisymmetric p)
  let term (p:Permutation):=sign p*tensorFour U (reorder r p) x
  change sumOver permutations term=_
  have pp : permutations=[((0,1),(2,3)),((0,1),(3,2)),((0,2),(1,3)),((0,2),(3,1)),((0,3),(1,2)),((0,3),(2,1)),((1,0),(2,3)),((1,0),(3,2)),((1,2),(0,3)),((1,2),(3,0)),((1,3),(0,2)),((1,3),(2,0)),((2,0),(1,3)),((2,0),(3,1)),((2,1),(0,3)),((2,1),(3,0)),((2,3),(0,1)),((2,3),(1,0)),((3,0),(1,2)),((3,0),(2,1)),((3,1),(0,2)),((3,1),(2,0)),((3,2),(0,1)),((3,2),(1,0))]:=by decide
  rw [pp]
  unfold sumOver; simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  let t (i₁ i₂ i₃ i₄ : I):=U i₁ a*U i₂ b*U i₃ c*U i₄ d
  have spell (p:Permutation) : term p=sign p*t (position r p.1.1) (position r p.1.2) (position r p.2.1) (position r p.2.2):=by
    unfold term tensorFour tensor reorder x t; grind only
  simp only [spell]
  have signEq (p : Permutation) : sign p=if oddPermutation p then -1 else 1:=by
    unfold sign FourCopySectors.coefficient; cases oddPermutation p <;> simp <;> grind
  simp only [signEq]
  change (1)*t i j k l+((-1)*t i j l k+((-1)*t i k j l+((1)*t i k l j+((1)*t i l j k+((-1)*t i l k j+((-1)*t j i k l+((1)*t j i l k+((1)*t j k i l+((-1)*t j k l i+((-1)*t j l i k+((1)*t j l k i+((1)*t k i j l+((-1)*t k i l j+((-1)*t k j i l+((1)*t k j l i+((1)*t k l i j+((-1)*t k l j i+((-1)*t l i j k+((1)*t l i k j+((1)*t l j i k+((-1)*t l j k i+((-1)*t l k i j+((1)*t l k j i+(0))))))))))))))))))))))))=_
  unfold t det3; grind only
private theorem zeroMod : normSq (0:(ComplexScalar R))=0:=by simp only [normSq,re_zero,im_zero]; grind only
def expand4 (a b c d u v x y : (ComplexScalar R)) := a*u-b*v+c*x-d*y
private theorem swap1 (v f g : I→ (ComplexScalar R)) (i j k : I) : det3 v f g i j k= -det3 v f g j i k:=by unfold det3; grind only
private theorem swap2 (v f g : I→ (ComplexScalar R)) (i j k : I) : det3 v f g i j k= -det3 v f g i k j:=by unfold det3; grind only
private theorem cyc (v f g : I→ (ComplexScalar R)) (i j k : I) : det3 v f g i j k=det3 v f g k i j:=by unfold det3; grind only
theorem deltaBound [DecidableEq I] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (a : I) (z : (ComplexScalar R)) (v f g : I→ (ComplexScalar R)) (i j k l : I) :
    let δ (t : I):=if t=a then z else 0
    let d:=det3 v f g
    normSq (expand4 (δ i) (δ j) (δ k) (δ l) (d j k l) (d i k l) (d i j l) (d i j k))≤
      normSq z*((if i=a then normSq (d j k l) else 0)+(if j=a then normSq (d i k l) else 0)+
        (if k=a then normSq (d i j l) else 0)+(if l=a then normSq (d i j k) else 0)) := by
  let d:=det3 v f g
  have d1 (i j : I) : d i i j=0:=by unfold d det3; grind only
  have d2 (i j : I) : d i j i=0:=by unfold d det3; grind only
  have d3 (i j : I) : d j i i=0:=by unfold d det3; grind only
  dsimp only
  change normSq (expand4 _ _ _ _ (d j k l) (d i k l) (d i j l) (d i j k))≤ normSq z*
      ((if i=a then normSq (d j k l) else 0)+(if j=a then normSq (d i k l) else 0)+
       (if k=a then normSq (d i j l) else 0)+(if l=a then normSq (d i j k) else 0))
  have rhs : 0≤ normSq z*((if i=a then normSq (d j k l) else 0)+(if j=a then normSq (d i k l) else 0)+
       (if k=a then normSq (d i j l) else 0)+(if l=a then normSq (d i j k) else 0)) := by
    apply Lean.Grind.OrderedRing.mul_nonneg (normSq_nonnegative _)
    have each (q : Prop) [Decidable q] (u : (ComplexScalar R)) : 0≤ if q then normSq u else 0:=by split; exact normSq_nonnegative _; exact Std.le_refl _
    have e0:=each (i=a) (d j k l); have e1:=each (j=a) (d i k l); have e2:=each (k=a) (d i j l); have e3:=each (l=a) (d i j k)
    grind only
  by_cases h₀:i=a <;> by_cases h₁:j=a <;> by_cases h₂:k=a <;> by_cases h₃:l=a <;>
    subst_vars <;> simp_all [expand4] <;>
    simp only [normSq,re_sub,im_sub,re_add,im_add,re_zero,im_zero,re_mul,im_mul] at rhs ⊢ <;> try grind only
  · simp only [d,swap1 v f g k j l,re_neg,im_neg] at rhs ⊢
    grind only
  · simp only [d,cyc v f g j k l] at rhs ⊢
    grind only
  · simp only [d,swap2 v f g i l k,re_neg,im_neg] at rhs ⊢
    grind only
def punctures [DecidableEq I] (a : I) (f : I→ I→ I→ R) (r : Four I) :=
  (if r.1.1=a then f r.1.2 r.2.1 r.2.2 else 0)+(if r.1.2=a then f r.1.1 r.2.1 r.2.2 else 0)+
  (if r.2.1=a then f r.1.1 r.1.2 r.2.2 else 0)+(if r.2.2=a then f r.1.1 r.1.2 r.2.1 else 0)
private theorem moveFirst {n} {G : MaximalFamily n} {T : Transversal G} (a b c d : Line T) :
    plane a b c d ↔ plane b a c d := by unfold plane; rw [PauliEdgeBlocks.wordAddComm a.val b.val]
theorem maskedHoles {n} {G : MaximalFamily n} {T : Transversal G} [DecidableEq (Line T)] (a : Line T)
    (q : Line T→ Line T→ Line T→ R) (u v f g : Line T) :
    @ite R (affine ((u,v),(f,g))) (Classical.propDecidable _) (punctures a q ((u,v),(f,g))) 0=
      punctures a (fun b c d=> if hit a b c d then q b c d else 0) ((u,v),(f,g)) := by
  classical
  let on:=affine ((u,v),(f,g))
  have e0 : u=a → (on ↔ plane a v f g):=by intro e; subst u; rfl
  have e1 : v=a → (on ↔ plane a u f g):=by intro e; subst v; exact moveFirst ..
  have e2 : f=a → (on ↔ plane a u v g):=by intro e; subst f; exact (swapAnchorTriple ..).trans (moveFirst ..)
  have e3 : g=a → (on ↔ plane a u v f):=by intro e; subst g; exact (swapTail ..).trans ((swapAnchorTriple ..).trans (moveFirst ..))
  have gate (b c d t : Line T) (eq : t=a→(on ↔ plane a b c d)) :
      (if on then (if t=a then q b c d else 0) else 0)=(if t=a then (if hit a b c d then q b c d else 0) else 0) := by
    by_cases ht:t=a
    · have b':(hit a b c d=true) ↔ on:=
        (Iff.of_eq (@decide_eq_true_eq (plane a b c d) (Classical.propDecidable _))).trans (eq ht).symm
      by_cases h:on <;> simp [ht,b',h]
    · simp [ht]
  have add (x y z w : R) : (if on then x+y+z+w else 0)=
      (if on then x else 0)+(if on then y else 0)+(if on then z else 0)+(if on then w else 0):=by
    by_cases h:on <;> simp [h] <;> grind only
  change (if on then _ else 0)=_
  unfold punctures; rw [add,gate _ _ _ _ e0,gate _ _ _ _ e1,gate _ _ _ _ e2,gate _ _ _ _ e3]
open StabilizerCharacterBasis (block Lift)
open HighestAnchorPauliTrace (headFrame)
open UpperPairCap (walls)
open FrameExteriorSector (sourceTuple)
open UpperPairLoss (rest)
open HighestTripleCounting (price)
open AnchorSteinerTest (mass)
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem markedRow {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    [DecidableEq (Line T)] (c : Word n) (i : Basis n) (A : Basis n→ Fin 7→ (ComplexScalar R)) (v : Basis n→ (ComplexScalar R))
    (w : ExteriorCuts.Wedge7) (hw : w∈walls) (r : Four (Line T)) :
    let φ:=analysis half F T c i
    let s t:=block half F c t i
    let h:=(s i).re
    let a:=anchor T c
    let D t:=blade (columns half F T c i (headFrame A s v)) t (sourceTuple w)
    normSq (masked D r)≤ h^2*punctures a (price a (φ v) (fun j=>φ (tail A j)) (wallPair w)) r := by
  classical
  let φ:=analysis half F T c i
  let s t:=block half F c t i
  let h:=(s i).re
  let a:=anchor T c
  let H:=headFrame A s v
  let U:=columns half F T c i H
  let p:=wallPair w
  let y:=φ v
  let Y j:=φ (tail A j)
  let f:=Y p.1
  let g:=Y p.2
  let z:=φ s a
  let D t:=blade U t (sourceTuple w)
  let q (j k l : Line T):=normSq (det3 y f g j k l)
  have wall : ∀w∈walls,w.i=0 ∧ w.j=1 ∧ rest (wallPair w).1=w.k ∧ rest (wallPair w).2=w.m:=by decide
  obtain ⟨w0,w1,w2,w3⟩:=wall w hw
  have hn : normSq z=h^2:=anchorNorm half h2 F T c i
  have non (j : Fin 5) : rest j≠0 ∧ rest j≠1:=by revert j; decide
  have first (t : Line T) : U t w.i=(if t=a then z else 0):=by
    rw [w0]; change φ s t=_
    by_cases eq:t=a
    · subst t; simp [z]
    · rw [if_neg eq]; exact anchorOff half h2 F T c i t eq
  have second (t : Line T) : U t w.j=y t:=by rw [w1]; rfl
  have third (t : Line T) : U t w.k=f t:=by
    rw [←w2]; unfold U columns H headFrame; simp only [(non _).1,(non _).2,ite_false]; rfl
  have fourth (t : Line T) : U t w.m=g t:=by
    rw [←w3]; unfold U columns H headFrame; simp only [(non _).1,(non _).2,ite_false]; rfl
  obtain ⟨⟨p₀,p₁⟩,p₂,p₃⟩:=r
  let r:Four (Line T):=((p₀,p₁),(p₂,p₃))
  have dec : D r=expand4 (if p₀=a then z else 0) (if p₁=a then z else 0) (if p₂=a then z else 0) (if p₃=a then z else 0)
      (det3 y f g p₁ p₂ p₃) (det3 y f g p₀ p₂ p₃) (det3 y f g p₀ p₁ p₃) (det3 y f g p₀ p₁ p₂) := by
    have m:=laplace U p₀ p₁ p₂ p₃ w.i w.j w.k w.m
    simp only [first,second,third,fourth] at m; exact m
  have bound : normSq (D r)≤ h^2*punctures a q r := by
    rw [dec,←hn]; exact deltaBound a z y f g p₀ p₁ p₂ p₃
  have qeq (x t u : Line T) : det3 y f g x t u=coefficient y Y (x,t,u) p:=by unfold det3 coefficient f g; grind only
  have m : (if affine r then punctures a q r else 0)=punctures a (price a y Y p) r:=by
    have eq:=maskedHoles a q p₀ p₁ p₂ p₃
    refine eq.trans ?_
    apply congrArg (fun Q=> punctures a Q r)
    funext x t u; unfold price q; rw [qeq]
  change normSq (masked D r)≤ h^2*punctures a (price a y Y p) r
  rw [←m]
  by_cases aff:affine r
  · simp only [aff,masked,ite_true]; exact bound
  · simp only [aff,masked,ite_false,zeroMod,Lean.Grind.Semiring.mul_zero]; exact Std.le_refl _
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem punctureSum [DecidableEq I] (L : List I) (nd : L.Nodup) (a : I) (mem : a∈L) (f : I→ I→ I→ R) :
    sumOver (fourIndices L) (punctures a f)=4*sumOver L (fun i=> sumOver L (fun j=> sumOver L (f i j))) := by
  have four (Q : Four I→ R) : sumOver (fourIndices L) Q=
      sumOver L (fun i=> sumOver L (fun j=> sumOver L (fun k=> sumOver L (fun l=> Q ((i,j),(k,l)))))) := by
    unfold fourIndices; simp only [HighestTailTransfer.sumPairs]
  have zz (xs : List I) : sumOver xs (fun _=>(0:R))=0:=by
    induction xs with | nil => rfl | cons j xs ih => change 0+sumOver xs _=0; rw [ih]; grind only
  have zero:=zz L
  have gate (p : Prop) [Decidable p] (u : I→ R) : sumOver L (fun b=> if p then u b else 0)=(if p then sumOver L u else 0):=by
    by_cases h:p <;> simp only [h,ite_true,ite_false,zero]
  have sel (z : R) : sumOver L (fun b=> if b=a then z else 0)=z:=by
    have e (b:I) : (if b=a then z else 0)=(if a=b then z else 0):=by
      by_cases h:b=a; subst b; rfl; simp only [h,Ne.symm h,ite_false]
    rw [sumOverCongr L e]; exact ExteriorPauliBase.sumOnIndex L a (fun _=> z) nd mem
  rw [four]; simp only [punctures,sumOverAdd,gate,sel]; grind only
theorem maskMass {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    [DecidableEq (Line T)] (c : Word n) (i : Basis n) (A : Basis n→ Fin 7→ (ComplexScalar R)) (v : Basis n→ (ComplexScalar R))
    (w : ExteriorCuts.Wedge7) (hw : w∈walls) :
    let φ:=analysis half F T c i
    let h:=(block half F c i i).re
    let H:=headFrame A (fun t=> block half F c t i) v
    let D r:=blade (columns half F T c i H) r (sourceTuple w)
    mass (fourIndices T.reps.attach) (masked D) ≤ 24*h^2*
      sumOver (AnchorVacantScore.sites (anchor T c) T.reps.attach)
        (fun t=> normSq (coefficient (φ v) (fun j=>φ (tail A j)) t (wallPair w))) := by
  classical
  let a:=anchor T c
  let φ:=analysis half F T c i
  let h:=(block half F c i i).re
  let H:=headFrame A (fun t=> block half F c t i) v
  let D r:=blade (columns half F T c i H) r (sourceTuple w)
  let y:=φ v
  let Y j:=φ (tail A j)
  let p:=wallPair w
  let q:=price a y Y p
  let B:=fourIndices T.reps.attach
  let f r:=normSq (masked D r)
  have row (r) : 0≤ h^2*punctures a q r-f r:=by have eq:=markedRow half h2 F T c i A v w hw r; change f r≤ h^2*punctures a q r at eq; grind only
  have eq:=Compression.sumOverNonnegative B _ (fun r _=> row r)
  rw [Compression.sumOverSub,←sumOverMulLeft] at eq
  have loc : sumOver B (punctures a q)=4*sumOver T.reps.attach (fun i=> sumOver T.reps.attach (fun j=> sumOver T.reps.attach (q i j))) :=
    punctureSum _ (linesNodup T) a (List.mem_attach _ a) q
  rw [loc,HighestTripleCounting.anchoredTriples a T.reps.attach y Y p] at eq
  change sumOver B f≤24*h^2*sumOver _ (fun t=> normSq (coefficient y Y t p)); grind only
theorem physicalWallDomination {n} {G : MaximalFamily n} (half : R) (h2 : 2*half=1) (F : Lift G) (T : Transversal G)
    (c : Word n) (i : Basis n) (pos : 0<(block half F c i i).re) (A : Basis n→ Fin 7→ (ComplexScalar R)) (v : Basis n→ (ComplexScalar R)) :
    wallDomination half F T (anchor T c) c i A v := by
  classical
  intro w hw
  let h:=(block half F c i i).re
  let H:=headFrame A (fun t=> block half F c t i) v
  let D r:=blade (columns half F T c i H) r (sourceTuple w)
  let m:=mass (fourIndices T.reps.attach) (masked D)
  let W:=sumOver (words n) (fun p=>(HighestAnchorPauliTrace.wordExpectation H p w).re)
  let φ:=analysis half F T c i
  let B:=sumOver (AnchorVacantScore.sites (anchor T c) T.reps.attach)
      (fun t=> normSq (coefficient (φ v) (fun j=>φ (tail A j)) t (wallPair w)))
  have physical:=physicalOrbitPrice half h2 F T c i A v w hw
  have massBound:=maskMass half h2 F T c i A v w hw
  change 24*h^4*half^n*W≤4*m at physical
  change m≤24*h^2*B at massBound
  change h^2*half^n*W≤4*B
  have hh : 0< h*h:=Lean.Grind.OrderedRing.mul_pos pos pos
  have pp : 0<24*(h*h):=by grind only
  apply Classical.byContradiction; intro neg
  have bad : 4*B< h^2*half^n*W:=by grind only
  have fail:=Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left bad pp; grind only
section Lean.Grind.Field
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]
theorem physicalHighest (half : K) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar K)
    (mu : Fin 7→ K) (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    10*UpperFrameTrace.highExcess (PackingPolynomial.physicalWeights half h2 k A)≤21*(WeightedProbeShift.physicalPayment half h2 k A mu).kappaOne := by
  apply physicalHighestFromWall half h2 k A mu orth
  intro G F c i pos v _
  obtain ⟨T⟩:=transversalExists G
  exact ⟨T,anchor T c,physicalWallDomination half h2 F T c i pos A v⟩
end Lean.Grind.Field
end RankSeven.HighestAnchorCoefficient
end

open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
open scoped ComplexConjugate
namespace Seven.Translate
open RankSeven RankSeven.Pauli
noncomputable section
abbrev Q (n : ℕ) := Fin n → Bool
abbrev P (n : ℕ) := Fin n → Fin 4
abbrev C := ComplexScalar ℝ
variable {n : ℕ}
def bits : (n : ℕ) → Basis n → Q n
  | 0, _ => Fin.elim0
  | n+1, (b,x) => Fin.cons b (bits n x)
def tag : Axis → Fin 4
  | .identity => 0
  | .x => 1
  | .y => 2
  | .z => 3
def labels : {n : ℕ} → Word n → P n
  | _, .empty => Fin.elim0
  | _, .cons a p => Fin.cons (tag a) (labels p)
lemma extend_iff {α : Type} (b c : α) (x y : Fin n → α) :
    (Fin.cons b x : Fin (n+1) → α) = Fin.cons c y ↔ b = c ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h i.succ⟩
  · rintro ⟨rfl,rfl⟩
    rfl
lemma bitsBij (n : ℕ) : Function.Bijective (bits n) := by
  induction n with
  | zero =>
    constructor
    · intro x y _; cases x; cases y; rfl
    · exact fun y => ⟨(), funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    constructor
    · rintro ⟨b,x⟩ ⟨c,y⟩ e
      obtain ⟨e,f⟩ := (extend_iff b c (bits n x) (bits n y)).mp e
      exact Prod.ext e (ih.1 f)
    · intro y
      obtain ⟨x,r⟩ := ih.2 (fun i => y i.succ)
      refine ⟨(y 0,x), ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact congrFun r i
lemma labelsBij (n : ℕ) : Function.Bijective (@labels n) := by
  induction n with
  | zero =>
    constructor
    · intro x y _; cases x; cases y; rfl
    · exact fun y => ⟨.empty, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    constructor
    · intro u v
      cases u
      cases v
      rename_i a x b y
      intro e
      obtain ⟨e,f⟩ := (extend_iff (tag a) (tag b) (labels x) (labels y)).mp e
      have eq : a=b := by cases a <;> cases b <;> simp [tag] at e ⊢
      rw [eq,ih.1 f]
    · intro y
      obtain ⟨x,r⟩ := ih.2 (fun i => y i.succ)
      have all : ∀ i, ∃ a, tag a = i := by
        intro i
        fin_cases i
        · exact ⟨.identity,rfl⟩
        · exact ⟨.x,rfl⟩
        · exact ⟨.y,rfl⟩
        · exact ⟨.z,rfl⟩
      obtain ⟨a,s⟩ := all (y 0)
      refine ⟨.cons a x, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => exact s
      | succ i => exact congrFun r i
def val (z : C) : ℂ := ⟨z.re,z.im⟩
def of (z : ℂ) : C := ⟨z.re,z.im⟩
@[simp] lemma val_of (z : ℂ) : val (of z) = z := rfl
@[simp] lemma val_add (x y : C) : val (x+y) = val x+val y := rfl
@[simp] lemma val_mul (x y : C) : val (x*y) = val x*val y := rfl
@[simp] lemma val_star (x : C) : val (ComplexScalar.star x) = conj (val x) := rfl
@[simp] lemma val_real (x : ℝ) : val (ComplexScalar.ofReal x) = x := rfl
@[simp] lemma val_one : val 1 = 1 := rfl
@[simp] lemma val_zero : val 0 = 0 := rfl
lemma val_inj : Function.Injective val := fun a b e => congrArg of e
lemma val_norm (z : C) : ComplexScalar.normSq z = Complex.normSq (val z) := by
  simp [Complex.normSq_apply, ComplexScalar.normSq, val, sq]
lemma pushSum {α β : Type} [Fintype β] (l : List α) (nd : l.Nodup)
    (all : ∀ a, a ∈ l) (p : α → β) (bij : Function.Bijective p)
    (f : α → C) (g : β → ℂ) (eq : ∀ a, val (f a) = g (p a)) :
    val (sumOver l f) = ∑ b, g b := by
  classical
  have aux (s : List α) (h : s.Nodup) : val (sumOver s f) = ∑ a ∈ s.toFinset, g (p a) := by
    induction s with
    | nil => change val 0 = _; simp
    | cons a s ih =>
      obtain ⟨off,nd'⟩ := List.nodup_cons.mp h
      change val (f a + sumOver s f) = _
      simp [ih nd',off,eq]
  rw [aux l nd]
  exact Finset.sum_bij' (fun a _ => p a) (fun b _ => Function.surjInv bij.2 b)
    (by simp) (by simp [all]) (fun a _ => bij.1 (Function.surjInv_eq bij.2 (p a)))
    (fun b _ => Function.surjInv_eq bij.2 b) (by simp)
lemma sumBits (f : Basis n → C) (g : Q n → ℂ) (eq : ∀ a, val (f a) = g (bits n a)) :
    val (sumOver (qubitIndices n) f) = ∑ y, g y :=
  pushSum _ (HyperplaneIncidence.normalsNodup n) qubitIndicesComplete _ (bitsBij n) _ _ eq
def flip (p : P n) (x : Q n) : Q n := fun i => xor (x i) (pauliFlips (p i))
def phase (p : P n) (x : Q n) : ℂ := ∏ i, pauliPhase (p i) (flip p x i)
lemma elementary (a : Axis) (b c : Bool) :
    val (entry ComplexScalar.imaginaryUnit a b c) =
      if c = xor b (pauliFlips (tag a)) then
        pauliPhase (tag a) (xor b (pauliFlips (tag a))) else 0 := by
  cases a <;> cases b <;> cases c <;> rfl
lemma wordVal (w : Word n) (a b : Basis n) :
    val (wordEntry ComplexScalar.imaginaryUnit w a b) =
      if bits n b = flip (labels w) (bits n a) then phase (labels w) (bits n a) else 0 := by
  induction w with
  | empty =>
    rw [if_pos (funext fun i => Fin.elim0 i)]
    simp [phase,wordEntry]
  | @cons n d w ih =>
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    have ff : flip (labels (.cons d w)) (bits (n+1) (i,a)) =
        Fin.cons (xor i (pauliFlips (tag d))) (flip (labels w) (bits n a)) := by
      funext k; cases k using Fin.cases <;> rfl
    unfold phase
    rw [wordEntry, val_mul, elementary, ih, ff, Fin.prod_univ_succ]
    simp only [bits,extend_iff]
    simp only [labels,Fin.cons_zero,Fin.cons_succ,phase]
    split_ifs <;> simp_all
end
end Seven.Translate

open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
open scoped ComplexConjugate Matrix
namespace Seven.Translate
open RankSeven RankSeven.Pauli
noncomputable section
variable {n : ℕ}
def cols (U : Matrix (Q n) (Q n) ℂ) (b : Basis n) (j : Fin 7) :=
  of (U (bits n b) (binBasis n j))
lemma basis_injective (hn : 3 ≤ n) : Function.Injective (binBasis n) := by
  intro i j e
  have g : binBasis 3 i = binBasis 3 j := funext fun k =>
    congrFun e ⟨k.val, k.isLt.trans_le hn⟩
  exact (show Function.Injective (binBasis 3) by
    change ∀ i j : Fin 7, binBasis 3 i = binBasis 3 j → i = j
    decide) g
lemma colInner (hn : 3 ≤ n) (U : Matrix (Q n) (Q n) ℂ) (hu : IsUnitary U) (i j : Fin 7) :
    sumOver (qubitIndices n) (fun x => ComplexScalar.star (cols U x i) * cols U x j) =
      if i=j then (1:C) else 0 := by
  have m : U * Uᴴ = 1 := by
    ext x y
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply] using hu x y
  have t := congrArg (fun M : Matrix (Q n) (Q n) ℂ => M (binBasis n i) (binBasis n j))
    (mul_eq_one_comm.mp m)
  apply val_inj
  rw [sumBits _ (fun z => conj (U z (binBasis n i))*U z (binBasis n j)) (fun z => rfl)]
  rw [apply_ite val, val_one, val_zero]
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply,
    (basis_injective hn).eq_iff] using t
lemma sumWords (f : Word n → ℝ) (g : P n → ℝ) (nd : (words n).Nodup)
    (eq : ∀ a, f a = g (labels a)) : sumOver (words n) f = ∑ p, g p := by
  classical
  have all (a : Word n) : a ∈ words n := by
    clear f g nd eq
    induction a with
    | empty => exact List.mem_cons_self
    | cons a w ih =>
      apply List.mem_flatMap.mpr
      refine ⟨w,ih,?_⟩
      cases a <;> simp
  have aux (s : List (Word n)) (h : s.Nodup) : sumOver s f = ∑ a ∈ s.toFinset, g (labels a) := by
    induction s with
    | nil => change (0:ℝ) = _; simp
    | cons a s ih =>
      obtain ⟨off,nd'⟩ := List.nodup_cons.mp h
      change f a + sumOver s f = _
      simp [ih nd',off,eq]
  rw [aux _ nd]
  have bij := labelsBij n
  exact Finset.sum_bij' (fun a _ => labels a) (fun b _ => Function.surjInv bij.2 b)
    (by simp) (by simp [all]) (fun a _ => bij.1 (Function.surjInv_eq bij.2 (labels a)))
    (fun b _ => Function.surjInv_eq bij.2 b) (by simp)
end
end Seven.Translate

open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
open scoped ComplexConjugate
namespace Seven.Translate
open RankSeven RankSeven.Pauli
open RankSeven.MixedDefect (oddWord oddWords allWordsNodup)
open RankSeven.ExteriorCuts (Wedge7 wedges)
noncomputable section
variable {n : ℕ}
abbrev UMat (n : ℕ) := Matrix (Q n) (Q n) ℂ
abbrev Face := List (Fin 7)
def mat (U : UMat n) (p : P n) (i j : Fin 7) :=
  ∑ y : Q n, conj (U y (binBasis n i))*phase p y*conj (U (flip p y) (binBasis n j))
def sign (p : P n) := ∏ i, if (p i).val = 2 then (-1:ℝ) else 1
def av (f : P n → ℝ) := 2*(2:ℝ)⁻¹^n * ∑ p, if sign p = -1 then f p else 0
def pf (U : UMat n) (e : Face) (p : P n) : ℂ :=
  let i := e[0]?.getD 0
  let j := e[1]?.getD 0
  let k := e[2]?.getD 0
  let l := e[3]?.getD 0
  let m := mat U p
  m i j*m k l - m i k*m j l + m i l*m j k
def weight (U : UMat n) (e : Face) := av (fun p => Complex.normSq (pf U e p))/3
def face (w : Wedge7) : Face := [w.i,w.j,w.k,w.m]
lemma signEq (p : Word n) : sign (labels p) = if oddWord p then -1 else 1 := by
  induction p with
  | empty => simp [sign,oddWord]
  | cons a p ih =>
    unfold sign at *
    rw [Fin.prod_univ_succ]
    simp only [labels, Fin.cons_zero, Fin.cons_succ, ih, oddWord]
    have step (d : Axis) (b : Bool) :
        (if (tag d).val = 2 then (-1:ℝ) else 1)*(if b then -1 else 1) =
          if (d == Axis.y) ^^ b then -1 else 1 := by
      cases d <;> cases b <;> norm_num [tag,beq_iff_eq] <;> decide
    exact step a (oddWord p)
lemma oddSum (g : Word n → ℝ) (f : P n → ℝ)
    (h : ∀ p ∈ oddWords n, g p = f (labels p)) :
    sumOver (oddWords n) g = ∑ p, if sign p = -1 then f p else 0 := by
  have aux (l : List (Word n)) :
      sumOver (l.filter oddWord) g = sumOver l (fun p => if oddWord p then g p else 0) := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      change _ = (if oddWord p then g p else 0) + sumOver l (fun q => if oddWord q then g q else 0)
      rw [List.filter_cons]
      cases t : oddWord p
      · simpa only [t, Bool.false_eq_true, if_false, zero_add] using ih
      · change g p + sumOver (l.filter oddWord) g = _
        rw [ih, if_pos rfl]
  unfold oddWords
  rw [aux]
  refine sumWords _ _ (allWordsNodup n) ?_
  intro a
  rw [signEq]
  by_cases ha : oddWord a = true
  · have mem : a ∈ oddWords n := List.mem_filter.mpr ⟨AntiPairIncidence.wordsComplete a,ha⟩
    simpa only [ha,if_true] using h a mem
  · norm_num [ha]
lemma pairVal (U : UMat n) (p : Word n) (i j : Fin 7) :
    val (UpperPairPfaffian.pair (cols U) p i j) = mat U (labels p) i j := by
  rw [← UpperPairPfaffian.pairFromLeg]
  unfold UpperPairPfaffian.pauliLeg mat
  simp only [sumOverMulLeft]
  rw [sumOverSwap]
  refine sumBits _ _ fun a => ?_
  rw [sumBits _ (fun b => conj (U b (binBasis n j)) *
    (conj (U (bits n a) (binBasis n i)) *
      (if b = flip (labels p) (bits n a) then phase (labels p) (bits n a) else 0)))
    (fun b => by simp only [val_mul,val_star,cols,val_of,wordVal])]
  simp [mul_ite,mul_comm]
lemma columnVal (U : UMat n) (w : Wedge7) (p : Word n) (hp : p ∈ oddWords n) :
    val (PhysicalCutCapacities.columnCoef ((2:ℝ)⁻¹) (cols U) (FrameExteriorSector.sourceTuple w) p) =
      (↑(2*(2:ℝ)⁻¹^n) : ℂ) * pf U (face w) (labels p) := by
  rw [FrameExteriorSector.sourceTuple, UpperPairPfaffian.anchoredColumn _ (by norm_num) _ p hp]
  have sub (x y : C) : val (x-y) = val x - val y := rfl
  simp only [val_mul,val_real,val_add,sub,pairVal]
  change _ = (↑(2*(2:ℝ)⁻¹^n) : ℂ) * (mat U (labels p) w.i w.j * mat U (labels p) w.k w.m -
    mat U (labels p) w.i w.k * mat U (labels p) w.j w.m + mat U (labels p) w.i w.m * mat U (labels p) w.j w.k)
  ring
lemma weightEq (k : ℕ) (U : UMat (k+3)) (w : Wedge7) :
    weight U (face w) = PackingPolynomial.physicalWeights ((2:ℝ)⁻¹) (by norm_num) k (cols U) w := by
  let n := k+3
  let t := (2:ℝ)⁻¹^n
  let f : P n → ℝ := fun p => Complex.normSq (pf U (face w) p)
  let m := ∑ p, if sign p = -1 then f p else 0
  have h : PhysicalCutCapacities.rowMass ((2:ℝ)⁻¹) (cols U) (FrameExteriorSector.sourceTuple w) =
        (2*t)^2*m := by
    unfold PhysicalCutCapacities.rowMass
    dsimp only [m]
    rw [Finset.mul_sum]
    simp_rw [mul_ite,mul_zero]
    apply oddSum
    intro p hp
    rw [val_norm,columnVal U w p hp,map_mul,Complex.normSq_ofReal]
    dsimp only [t,f,n]
    ring
  have z := PhysicalCutCapacities.coordinateMass ((2:ℝ)⁻¹) (by norm_num) k (cols U) w
  rw [h] at z
  let x := PackingPolynomial.physicalWeights ((2:ℝ)⁻¹) (by norm_num) k (cols U) w
  change 2*((2*t)^2*m) = 3*(4*t)*x at z
  change 2*t*m/3 = x
  apply mul_left_cancel₀ (show t ≠ 0 by unfold t; positivity)
  linarith only [z]
end
end Seven.Translate

open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
open scoped ComplexConjugate
namespace Seven.Translate
open RankSeven RankSeven.Pauli RankSeven.JointProbePayment RankSeven.JointProbeGram
open RankSeven.PhysicalDefectAssembly
noncomputable section
variable {n : ℕ}
def mass (U : UMat n) (p : P n) (i j : Fin 7) := Complex.normSq (mat U p i j)
def both (U : UMat n) (p : P n) := mass U p 0 1 + mass U p 0 2
def single (U : UMat n) := av fun p => mass U p 0 1*(1-mass U p 0 1)
def joint (U : UMat n) := av fun p => both U p*(1-both U p)
def upper (U : UMat n) := av fun p => both U p*∑ i, ∑ j, if i< j ∧ j<6 then mass U p i j else 0
lemma massVal (U : UMat n) (p : Word n) (i j : Fin 7) :
    pairWeight (cols U) p i j = mass U (labels p) i j := by
  unfold pairWeight mass
  rw [val_norm, ← pairVal]
  simp [UpperPairPfaffian.pair]
lemma mom (k : ℕ) (U : UMat (k+3)) (μ : Fin 7 → ℝ) :
    let M := WeightedProbeShift.physicalPayment (2:ℝ)⁻¹ (by norm_num) k (cols U) μ
    M.kappaOne = single U ∧ M.kappa = joint U ∧ M.sixMass = upper U := by
  let A := cols U
  let p1 (p : Word (k+3)) := pairWeight A p 0 1
  let p2 (p : Word (k+3)) := p1 p+pairWeight A p 0 2
  have avg (g : Word (k+3) → ℝ) (f : P (k+3) → ℝ)
      (e : ∀ p, g p = f (labels p)) : oddAverage ((2:ℝ)⁻¹) g = av f := by
    unfold oddAverage av
    rw [oddSum g f (fun p _ => e p)]
  change oddAverage ((2:ℝ)⁻¹) (fun p => p1 p*(1-p1 p)) = single U ∧
    oddAverage ((2:ℝ)⁻¹) (fun p => p2 p*(1-p2 p)) = joint U ∧
    oddAverage ((2:ℝ)⁻¹) (fun p => p2 p*sixVertexMass A p) = upper U
  have six (f : Fin 7 → Fin 7 → ℝ) :
      sumOver (SectorDefectAccounting.wedgePairs ((List.finRange 7).filter (fun i => i.val<6)))
      (fun e => f e.1 e.2) = ∑ i, ∑ j, if i< j ∧ j<6 then f i j else 0 := by
    have e : SectorDefectAccounting.wedgePairs ((List.finRange 7).filter (fun i => i.val<6)) =
        [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] := by decide
    rw [e]
    simp +decide [sumOver,Fin.sum_univ_succ,add_assoc]
  refine ⟨avg _ _ ?_,avg _ _ ?_,avg _ _ ?_⟩
  · intro p
    simp only [p1,A,massVal]
  · intro p
    simp only [p1,p2,A,massVal,both]
  · intro p
    unfold sixVertexMass
    rw [six]
    simp only [p1,p2,A,massVal,both]
end
end Seven.Translate

open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
namespace Seven.Translate
open RankSeven Pauli PackingDual PackingPolynomial
open RankSeven.ExteriorCuts (Wedge7 wedges)
noncomputable section
def totalWeight {n} (U : UMat n) (j : Fin 7) : ℝ :=
  let L i k l := weight U [0,i,k,l]
  L 1 2 3+L 1 2 4+L 1 2 5+L 1 2 6+L j 3 4+L j 3 5+L j 3 6+L j 4 5+L j 4 6+L j 5 6
set_option maxHeartbeats 2600000 in
lemma linkEq (k : ℕ) (U : UMat (k+3)) (j : Fin 7) (hj : j=1 ∨ j=2) :
    link (physicalWeights ((2:ℝ)⁻¹) (by norm_num) k (cols U)) 0 j = totalWeight U j := by
  let ok (w : Wedge7) := occupied w 0 && occupied w j
  let choices : List Face :=
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,1,2,6],[0,j,3,4],[0,j,3,5],[0,j,3,6],[0,j,4,5],[0,j,4,6],[0,j,5,6]]
  have choice : (wedges.filter ok).map face = choices := by
    rcases hj with rfl|rfl <;> unfold choices ok <;> decide +kernel
  have aux (l : List Wedge7) :
      sumOver l (fun w => if ok w then physicalWeights (2:ℝ)⁻¹ (by norm_num) k (cols U) w else 0) =
        sumOver ((l.filter ok).map face) (weight U) := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      unfold sumOver at *
      cases h : ok w <;> simp only [List.filter_cons,h,Bool.false_eq_true,if_false,if_true,List.map_cons,
        List.sum_cons,zero_add,ih,weightEq]
  refine (aux wedges).trans ?_
  rw [choice]
  simp only [choices,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,totalWeight,add_zero,add_assoc]
end
end Seven.Translate

open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
namespace Seven.Translate
open RankSeven Pauli PackingDual PackingPolynomial
open RankSeven.ExteriorCuts (Wedge7 wedges)
noncomputable section
lemma oneOK (k : ℕ) (U : UMat (k+3)) (hu : IsUnitary U) :
    10*max (totalWeight U 1-2) 0 ≤ 21*single U := by
  let A := cols U
  let p := WeightedProbeShift.physicalPayment (2:ℝ)⁻¹ (by norm_num) k A (fun _ => 0)
  have h := HighestAnchorCoefficient.physicalHighest (2:ℝ)⁻¹ (by norm_num) k A (fun _ => 0)
    (colInner (by omega) U hu)
  have z := WeightedProbeShift.physicalMomentOrder (2:ℝ)⁻¹ (by norm_num) k A (fun _ => 0)
    (colInner (by omega) U hu)
  have hp : 0 ≤ p.kappaOne := z.1.trans z.2.2.1
  have m : p.kappaOne = single U := (mom k U (fun _ => 0)).1
  change 10*(link (physicalWeights (2:ℝ)⁻¹ (by norm_num) k (cols U)) 0 1-2) ≤ 21*p.kappaOne at h
  rw [linkEq k U 1 (Or.inl rfl)] at h
  simp only [← m, max_def]
  split <;> linarith only [h,hp]
end
end Seven.Translate
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Seven.Translate.oneOK k
