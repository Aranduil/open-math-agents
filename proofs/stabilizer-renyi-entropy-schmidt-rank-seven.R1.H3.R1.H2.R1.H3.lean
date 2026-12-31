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
@[simp] theorem normSq_one : normSq (1 : ComplexScalar R) = 1 := by
  unfold normSq
  simp only [re_one, im_one]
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
open RankSeven.Pauli Lean.Grind
abbrev Permutation := Four (Fin 4)
def distinct (p : Permutation) : Bool :=
  p.1.1 != p.1.2 && p.1.1 != p.2.1 && p.1.1 != p.2.2 &&
    p.1.2 != p.2.1 && p.1.2 != p.2.2 && p.2.1 != p.2.2
def permutations : List Permutation := (fourIndices (List.finRange 4)).filter distinct
def oddPermutation (p : Permutation) : Bool :=
  let inversions := [(p.1.1 > p.1.2 : Bool), (p.1.1 > p.2.1 : Bool),
    (p.1.1 > p.2.2 : Bool), (p.1.2 > p.2.1 : Bool),
    (p.1.2 > p.2.2 : Bool), (p.2.1 > p.2.2 : Bool)]
  inversions.count true % 2 == 1
end RankSeven.ExteriorPauliBase
end
section
namespace RankSeven.ExteriorPauliBase
open RankSeven.Pauli Lean.Grind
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
def dagger (A : α → β → ComplexScalar R) : β → α → ComplexScalar R :=
  transpose (conjugate A)
theorem daggerProduct (middle : List β) (A : α → β → ComplexScalar R)
    (B : β → γ → ComplexScalar R) :
    dagger (matMul middle A B) = matMul middle (dagger B) (dagger A) := by
  unfold dagger
  rw [conjugateMatMul, transposeMatMul]
theorem daggerInvolution (A : α → β → ComplexScalar R) : dagger (dagger A) = A := by
  funext a b
  exact ComplexScalar.star_star _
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
open PhysicalExteriorCompression (physicalKernel inverseWeight)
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
namespace RankSeven.FrameExteriorSector
open Lean.Grind Pauli HyperplaneInduction ExteriorCuts ExteriorPauliBase PhysicalWedges
open GenericExteriorKernel (position reorder signed wordMinor exteriorKernel)
open ComplexScalar (star ofReal imaginaryUnit)
open PhysicalExteriorCompression (wedgeRows inverseWeight)
open PhysicalCompressionEffect (physicalEntries)
variable {C R α β : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
section Ordered
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def framedWord {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) :
    Fin 7 → Fin 7 → ComplexScalar R :=
  matMul (qubitIndices n) (transpose (fun s j => ComplexScalar.star (A s j)))
    (matMul (qubitIndices n) (wordEntry imaginaryUnit p) A)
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
private theorem sumSelect {n : Nat} (p : Word n) (f : Word n → C) :
    sumOver (words n) (fun r => if p=r then f r else 0)=f p := by
  induction p with
  | empty => simp [words,sumOver]; grind
  | cons a p ih =>
    rw [words,sumOverFlatMap]
    calc
      _ = sumOver _ (fun r => if p=r then f (.cons a r) else 0) := by
        apply sumOverCongr; intro r
        cases a <;> by_cases h : p=r <;> simp [sumOver,h] <;> grind
      _ = _ := ih _
private theorem squareSum {α : Type} (xs : List α) (f : α → C) :
    (sumOver xs f)^2 = sumOver xs (fun x => sumOver xs (fun y => f x*f y)) := by
  calc
    _ = sumOver xs f*sumOver xs f := by grind
    _ = _ := by rw [sumOverMulRight]; apply sumOverCongr; intro i; exact sumOverMulLeft _ _ _
private theorem cycleSums {α β γ : Type} (xs : List α) (ys : List β) (zs : List γ) (f : α → β → γ → C) :
    sumOver xs (fun i => sumOver ys (fun j => sumOver zs (f i j))) =
    sumOver ys (fun j => sumOver zs (fun k => sumOver xs (fun i => f i j k))) := by
  rw [sumOverSwap xs ys]
  apply sumOverCongr; intro j; exact sumOverSwap xs zs _
theorem fourierParseval {n : Nat} (f : Word n → C) :
    sumOver (words n) (fun p => (sumOver (words n) (fun r => chi p r*f r))^2) =
      (4:C)^n * sumOver (words n) (fun r => (f r)^2) := by
  simp only [squareSum]
  rw [cycleSums,sumOverMulLeft]
  apply sumOverCongr; intro r
  calc
    _ = sumOver (words n) (fun s => (sumOver (words n) (fun p => (chi p r : C)*chi p s))* (f r*f s)) := by
      apply sumOverCongr; intro s; rw [sumOverMulRight]; apply sumOverCongr; intro p; grind
    _ = sumOver (words n) (fun s => if r=s then (4:C)^n*(f s)^2 else 0) := by
      apply sumOverCongr; intro s; rw [characterOrthogonality]
      by_cases e : r=s <;> simp [e] <;> grind
    _ = _ := sumSelect _ _
def unitWord : (n : Nat) → Word n
  | 0 => .empty
  | n+1 => .cons .identity (unitWord n)
open ExteriorPauliBase (permutations oddPermutation)
open GenericExteriorKernel (reorder position position_reorder)
end RankSeven.SymmetricDefect
end
section
namespace RankSeven.PhysicalDefectAssembly
open Lean.Grind Pauli PhysicalPairedReduction RectangularPairedReduction
open ExteriorCuts (Wedge7 wedges)
open ComplexScalar (ofReal imaginaryUnit)
open PhysicalCompressionEffect (OrthonormalFrame physicalEntries)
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
variable {R : Type} [Lean.Grind.CommRing R]
abbrev Pair (n : Nat) := Basis n × Basis n
def pairs (n : Nat) : List (Pair n) := productIndices (qubitIndices n) (qubitIndices n)
def form {n : Nat} (x : Pair n) (p : Word n) : ComplexScalar R := wordEntry imaginaryUnit p x.1 x.2
def dual {n : Nat} (p : Word n) (x : Pair n) : ComplexScalar R := wordEntry imaginaryUnit p x.2 x.1
def K {n : Nat} (half : R) (N : Basis n → Basis n → ComplexScalar R) (p q : Word n) : ComplexScalar R :=
  ofReal half ^ n * matMul (pairs n) (dual (R:=R)) (matMul (pairs n) (tensor N N) form) p q
private theorem minusFilter {C S : Type} [Lean.Grind.CommRing C] (xs : List S) (keep : S → Bool) (f : S → C) :
    2*sumOver (xs.filter keep) f = sumOver xs f - sumOver xs (fun x => SymmetricDefect.phase (keep x)*f x) := by
  induction xs with
  | nil => simp [sumOver]; grind only
  | cons a xs ih =>
    rw [List.filter_cons]
    cases h : keep a <;> simp [h,SymmetricDefect.phase,sumOver] at ih ⊢ <;> grind only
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
open ExteriorPauliBase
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
open PhysicalPairedReduction (dagger diagonal realEmbeddingPow diagonalAction)
open RectangularPairedReduction (coefficients rankSevenCoefficients_eq)
open PhysicalDefectAssembly (pairedState pairedDensity pairedState_mul)
open PhysicalCompressionEffect (OrthonormalFrame)
open ExteriorCuts (wedges)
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
local instance {C : Type} [Lean.Grind.CommRing C] : IntCast C := Lean.Grind.Ring.intCast
section Frame
open ComplexScalar
open PhysicalPairedReduction (dagger)
variable {R : Type} [Lean.Grind.CommRing R]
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
open ExteriorCuts (Wedge7 wedges)
end Frame
end RankSeven.PhysicalCutCapacities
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
open Lean.Grind Pauli ComplexScalar MixedDefect PhysicalMixedFrame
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
open Lean.Grind Pauli ComplexScalar ExteriorPauliBase GenericExteriorKernel
open PhysicalCutCapacities JointProbePayment
open PauliPairContraction (image normSum)
variable {R : Type} [Lean.Grind.CommRing R]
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
private def S6 := (List.finRange 7).filter (fun i => i.val<6)
def massSix (x : Edges (R:=R)) := mass x (wedgePairs S6)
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
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem massSplit (x : Fin 7 → Fin 7 → R) :
    mass x (SectorDefectAccounting.wedgePairs OddSet.allSeven.labels) =
      massSix x+(x 0 6+x 1 6+x 2 6+x 3 6+x 4 6+x 5 6) := by
  let a := (List.finRange 7).filter (fun i => i.val<6)
  have labels : a=[0,1,2,3,4,5] := by decide
  change mass x (SectorDefectAccounting.wedgePairs OddSet.allSeven.labels)=mass x (SectorDefectAccounting.wedgePairs a)+_
  rw [labels]
  simp only [OddSet.labels,SectorDefectAccounting.wedgePairs,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    mass,sumOver,List.sum_cons,List.sum_nil]; grind only
theorem sixMassLeThree {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (p : Word n) (hp : p∈oddWords n) : sixVertexMass A p≤3 := by
  let x := pairWeight A p
  have e := physicalOddRows A orth p hp .allSeven
  change mass x (SectorDefectAccounting.wedgePairs OddSet.allSeven.labels)≤3 at e
  rw [massSplit] at e
  have h (i : Fin 7) : 0≤ x i 6 := normSq_nonnegative _
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
  change massSix x ≤ 3; grind only
theorem weightedSixMassLeSix (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R)
    (mu : Fin 7 → R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    (physicalPayment half h2 k A mu).sixMass≤6 := by
  let P₁ p := pairWeight A p 0 1
  let P₂ p := pairWeight A p 0 2
  let P p := P₁ p+P₂ p
  have e := averageLe half h2 (fun p => P p*sixVertexMass A p) (fun p => P p*3) (fun p hp => by
    have n1 : 0≤ P₁ p := normSq_nonnegative _
    have n2 : 0≤ P₂ p := normSq_nonnegative _
    exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (sixMassLeThree A orth p hp) (by dsimp only [P]; grind only))
  have a : oddAverage half P₁=1 := pairWeightAverage half h2 A orth 0 1 (by decide)
  have b : oddAverage half P₂=1 := pairWeightAverage half h2 A orth 0 2 (by decide)
  have ab : oddAverage half (fun p => P p*3)=3*(oddAverage half P₁+oddAverage half P₂) := by
    unfold oddAverage P; rw [←sumOverMulRight,sumOverAdd]; grind only
  rw [ab,a,b] at e
  change oddAverage half (fun p => P p*sixVertexMass A p)≤6; grind only
end RankSeven.WeightedProbeShift
end
section
namespace RankSeven.PauliReserveSlots
open Lean.Grind Pauli ComplexScalar SymmetricDefect
open PhysicalDefectAssembly (pairedState pairedDensity)
open PhysicalPairedReduction (dagger diagonal)
open FrameExteriorSector (framedWord)
open PhysicalCompressionEffect (OrthonormalFrame)
variable {R : Type} [Lean.Grind.CommRing R]
abbrev labels := List.finRange 7
def crossLoss (M : Fin 7 → Fin 7 → R) (a b : Fin 7 → R) :=
  sumOver labels (fun i => a i*b i)-sumOver labels (fun i => sumOver labels (fun j => a i*b j*M i j))
private theorem wordHerm {n : Nat} (p : Word n) :
    dagger (wordEntry (imaginaryUnit (R:=R)) p)=wordEntry imaginaryUnit p := by
  funext i j; exact ComplexPauliMoment.wordHermitian p j i
theorem framedHerm {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) :
    dagger (framedWord A p)=framedWord A p := by
  change dagger (matMul _ (dagger A) (matMul _ (wordEntry imaginaryUnit p) A))=_
  rw [PhysicalPairedReduction.daggerProduct,PhysicalPairedReduction.daggerProduct,
    PhysicalPairedReduction.daggerInvolution,wordHerm,matMulAssoc]; rfl
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def cut (r i : Fin 7) : R := if i≤ r then 1 else 0
end Order
end RankSeven.PauliReserveSlots
end

section
namespace RankSeven.OddCutReserve
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliReserveSlots
open PhysicalCompressionEffect (OrthonormalFrame)
open FrameExteriorSector (framedWord)
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
def cutLeak {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (r : Fin 7) (p : Word n) : R :=
  crossLoss (fun i j => normSq (framedWord A p i j)) (cut r) (cut r)
def PairLeakage {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (r : Fin 7) : Prop :=
  ∀ p q : Word n,anti p q=true → 1≤ cutLeak A r p+cutLeak A r q
def realInner {α : Type} (xs : List α) (u v : α → ComplexScalar R) : R :=
  sumOver xs (fun i => (ComplexScalar.star (u i)*v i).re)
theorem realBesselTwo {α : Type} (xs : List α) (u v z : α → ComplexScalar R)
    (un : PauliPairContraction.normSum xs u=1) (vn : PauliPairContraction.normSum xs v=1)
    (zn : PauliPairContraction.normSum xs z=1) (uv : realInner xs u v=0) :
    (realInner xs z u)^2+(realInner xs z v)^2≤1 := by
  let a := realInner xs z u
  let b := realInner xs z v
  let e i := z i-ofReal a*u i-ofReal b*v i
  have sq (i : α) : normSq (e i)=normSq (z i)+a^2*normSq (u i)+b^2*normSq (v i)-
      (2*a)*(ComplexScalar.star (z i)*u i).re-(2*b)*(ComplexScalar.star (z i)*v i).re+(2*a*b)*(ComplexScalar.star (u i)*v i).re := by
    simp only [e,normSq,re_sub,im_sub,re_mul,im_mul,re_ofReal,im_ofReal,re_star,im_star]; grind only
  have p := Compression.sumOverNonnegative xs (fun i => normSq (e i)) (fun i _ => normSq_nonnegative _)
  rw [sumOverCongr xs sq] at p
  simp only [sumOverAdd,Compression.sumOverSub,←sumOverMulLeft] at p
  change 0≤ PauliPairContraction.normSum xs z+a^2*PauliPairContraction.normSum xs u+b^2*PauliPairContraction.normSum xs v-
    2*a*a-2*b*b+2*a*b*realInner xs u v at p
  change a^2+b^2≤1; rw [un,vn,zn,uv] at p; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem reSum {α : Type} (xs : List α) (f : α → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change (f a+sumOver xs f).re=(f a).re+_; rw [re_add,ih]; rfl
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem innerFlip {α : Type} (xs : List α) (u v : α → ComplexScalar R) :
    realInner xs u v=realInner xs v u := by
  apply sumOverCongr; intro i; simp only [re_mul,re_star,im_star]; grind only
theorem antiRealOrthogonal {n : Nat} (p q : Word n) (antiPair : anti p q=true) (v : Basis n → ComplexScalar R) :
    let xs := qubitIndices n
    realInner xs (PauliPairContraction.image xs (wordEntry imaginaryUnit p) v)
      (PauliPairContraction.image xs (wordEntry imaginaryUnit q) v)=0 := by
  let xs := qubitIndices n
  let M (a : Word n) := wordEntry (imaginaryUnit (R:=R)) a
  let Z (i : Basis n) (_ : Unit) := v i
  let V a := matMul xs (M a) Z
  let dot (a b : Word n) := matMul xs (PhysicalPairedReduction.dagger (V a)) (V b) () ()
  have diag (a b : Word n) : (dot a b).re=realInner xs (fun i => V a i ()) (fun i => V b i ()) := reSum xs _
  have h (a : Word n) : PhysicalPairedReduction.dagger (M a)=M a := by
    funext i j; exact ComplexPauliMoment.wordHermitian a j i
  have exp (a b : Word n) : dot a b=matMul xs (PhysicalPairedReduction.dagger Z) (matMul xs (matMul xs (M a) (M b)) Z) () () := by
    unfold dot V; rw [PhysicalPairedReduction.daggerProduct,h]; simp only [matMulAssoc]
  have swap (a b : Basis n) : matMul xs (M p) (M q) a b= -matMul xs (M q) (M p) a b := by
    have e := PhysicalAntiQuartic.wordCommutation (imaginaryUnit (R:=R)) imaginaryUnit_sq p q a b
    simpa only [chi,antiPair,phase,ite_true,Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] using e
  have opp : dot p q= -dot q p := by
    rw [exp,exp]; change sumOver xs (fun i => ComplexScalar.star (v i)*sumOver xs (fun j => matMul xs (M p) (M q) i j*v j))=_
    simp only [swap,Lean.Grind.Ring.neg_mul]
    have ns (f : Basis n → ComplexScalar R) : sumOver xs (fun i => -f i)= -sumOver xs f := by
      have g := sumOverMulLeft xs f (-1); simpa only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] using g.symm
    simp only [ns,Lean.Grind.Ring.mul_neg]
    rfl
  have e := congrArg ComplexScalar.re opp
  rw [re_neg,diag,diag,innerFlip xs (fun i => V q i ()) (fun i => V p i ())] at e
  change realInner xs (fun i => V p i ()) (fun i => V q i ())=0
  grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem firstCut (m : Fin 7 → Fin 7 → R) : crossLoss m (cut 0) (cut 0)=1-m 0 0 := by
  have fin : labels=[0,1,2,3,4,5,6] := by decide
  have finCut : ∀ i : Fin 7, i≤0 ↔ i=0 := by decide
  unfold crossLoss
  simp +decide only [fin,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    cut,finCut,ite_true,ite_false,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero] <;> grind only
theorem firstPairLeakage {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (orth : OrthonormalFrame A) :
    PairLeakage A 0 := by
  intro p q antiPair
  let xs := qubitIndices n
  let v i := A i 0
  let T (r : Word n) := PauliPairContraction.image xs (wordEntry imaginaryUnit r) v
  have unit : PauliPairContraction.normSum xs v=1 := by
    have a := congrArg ComplexScalar.re (orth 0 0)
    change sumOver (qubitIndices n) (fun i => normSq (A i 0))=1
    simpa only [ite_true,re_one,reSum,re_star_mul_self] using a
  have ui (r : Word n) : PauliPairContraction.normSum xs (T r)=1 := (PauliPairContraction.wordIsometry r v).trans unit
  have o : realInner xs (T p) (T q)=0 := antiRealOrthogonal p q antiPair v
  have b := realBesselTwo xs (T p) (T q) v (ui p) (ui q) unit o
  have entry' (r : Word n) : (framedWord A r 0 0).re=realInner xs v (T r) := reSum xs _
  have gram (r : Word n) : normSq (framedWord A r 0 0)=(realInner xs v (T r))^2 := by
    have e := congrFun (congrFun (framedHerm A r) 0) 0
    change ComplexScalar.star (framedWord A r 0 0)=framedWord A r 0 0 at e
    have h := congrArg ComplexScalar.im e; rw [im_star] at h
    have im : (framedWord A r 0 0).im=0 := by grind only
    unfold normSq; rw [im,entry']; grind only
  unfold cutLeak; rw [firstCut,firstCut,gram,gram]; grind only
end RankSeven.OddCutReserve
end
section
namespace RankSeven.OddTensorUncertainty
open Lean.Grind Pauli ComplexScalar
open PhysicalPairedReduction (dagger)
open PauliPairContraction (image normSum)
open OddCutReserve (realInner)
def Sites (α : Type) : Nat → Type
  | 0 => Unit
  | r+1 => α×Sites α r
def indices {α : Type} (xs : List α) : (r : Nat) → List (Sites α r)
  | 0 => [()]
  | r+1 => productIndices xs (indices xs r)
def matrix {C α β : Type} [Lean.Grind.CommRing C] (A : α → β → C) : (r : Nat) → Sites α r → Sites β r → C
  | 0,_,_ => 1
  | r+1,x,y => A x.1 y.1*matrix A r x.2 y.2
instance siteEq {α : Type} [DecidableEq α] : (r : Nat) → DecidableEq (Sites α r)
  | 0 => (inferInstance : DecidableEq Unit)
  | r+1 => @instDecidableEqProd α (Sites α r) _ (siteEq r)
theorem indicesNodup {α : Type} (xs : List α) (nd : xs.Nodup) (r : Nat) : (indices xs r).Nodup := by
  induction r with
  | zero => change ([()] : List Unit).Nodup; decide
  | succ r ih => exact HyperplaneInduction.pairsNodup xs (indices xs r) nd ih
theorem indicesFull {α : Type} (xs : List α) (full : ∀ a,a∈xs) (r : Nat) (x : Sites α r) : x∈indices xs r := by
  induction r with
  | zero => cases x; exact List.mem_cons_self
  | succ r ih =>
    obtain ⟨a,y⟩ := x
    exact List.mem_flatMap.mpr ⟨a,full a,List.mem_map.mpr ⟨y,ih y,rfl⟩⟩
theorem matrixComp {C α β γ : Type} [Lean.Grind.CommRing C] (xs : List β) (A : α → β → C) (B : β → γ → C) (r : Nat) :
    matMul (indices xs r) (matrix A r) (matrix B r)=matrix (matMul xs A B) r := by
  induction r with
  | zero => funext x y; change (1:C)*1+0=1; grind only
  | succ r ih =>
    change matMul (productIndices xs (indices xs r)) (tensor A (matrix A r)) (tensor B (matrix B r))=_
    rw [←tensorMatMul,ih]; rfl
theorem matrixDagger {R α β : Type} [Lean.Grind.CommRing R] (A : α → β → ComplexScalar R) (r : Nat) :
    dagger (matrix A r)=matrix (dagger A) r := by
  induction r with
  | zero => funext x y; change ComplexScalar.star (1:ComplexScalar R)=1; apply ComplexScalar.ext <;> simp <;> grind only
  | succ r ih =>
    funext x y
    change ComplexScalar.star (A y.1 x.1*matrix A r y.2 x.2)=ComplexScalar.star (A y.1 x.1)*matrix (dagger A) r x.2 y.2
    rw [ComplexScalar.star_mul,←ih]; rfl
theorem matrixScale {C α β : Type} [Lean.Grind.CommRing C] (A : α → β → C) (u : C) (r : Nat) (x : Sites α r) (y : Sites β r) :
    matrix (fun i j => u*A i j) r x y=u^r*matrix A r x y := by
  induction r with
  | zero => simp [matrix,Lean.Grind.Semiring.pow_zero]; grind only
  | succ r ih =>
    change (u*A x.1 y.1)*matrix _ r x.2 y.2 = u^(r+1)*(A x.1 y.1*matrix A r x.2 y.2)
    rw [ih,Lean.Grind.Semiring.pow_succ]; grind only
variable {R : Type} [Lean.Grind.CommRing R]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.OddTensorUncertainty
end
section
namespace RankSeven.SlaterAlternant
open Lean.Grind Pauli ComplexScalar OddTensorUncertainty
variable {C α β γ : Type} [Lean.Grind.CommRing C]
def Alternating (F : List α → C) : Prop :=
  ∀ (pre : List α) (a b : α) (post : List α), F (pre++a::b::post)= -F (pre++b::a::post)
theorem prefixAlt (F : List α → C) (alt : Alternating F) (a : α) :
    Alternating (fun xs => F (a::xs)) := fun pre u v post => alt (a::pre) u v post
theorem permZero (F : List α → C) (alt : Alternating F) {xs ys : List α} (p : xs.Perm ys) :
    ∀ pre : List α, F (pre++xs)=0 → F (pre++ys)=0 := by
  induction p with
  | nil => exact fun _ h => h
  | cons a p ih =>
    intro pre z
    have w := ih (pre++[a])
    simpa only [List.append_assoc,List.singleton_append] using w (by simpa only [List.append_assoc,List.singleton_append] using z)
  | swap a b xs =>
    intro pre z; have e := alt pre a b xs; rw [z] at e; grind only
  | trans p q ih ih' => exact fun pre z => ih' pre (ih pre z)
private theorem fill {xs ys : List α} [DecidableEq α] (nd : xs.Nodup) (length : xs.length=ys.length)
    (subset : xs⊆ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have z : ys=[] := List.length_eq_zero_iff.mp length.symm
    rw [z]
  | cons a xs ih =>
    have h := List.nodup_cons.mp nd
    have ays := subset (a:=a) List.mem_cons_self
    have p := List.perm_cons_erase ays
    have l := p.length_eq
    have sub : xs ⊆ ys.erase a := by
      intro b hb
      have raw := p.mem_iff.mp (subset (List.mem_cons_of_mem a hb))
      cases List.mem_cons.mp raw with
      | inl eq => exact False.elim (h.1 (eq ▸ hb))
      | inr yes => exact yes
    exact (List.Perm.cons a (ih h.2 (by simp only [List.length_cons] at l length; omega) sub)).trans p.symm
private theorem repeatedZero {F : List α → C} [DecidableEq α] (alt : Alternating F) (cancel : ∀ z : C,z= -z → z=0)
    (xs : List α) (repeated : ¬xs.Nodup) : ∀ pre, F (pre++xs)=0 := by
  induction xs with
  | nil => exact False.elim (repeated List.nodup_nil)
  | cons a xs ih =>
    intro pre
    by_cases h : a∈xs
    · have p := List.Perm.cons a (List.perm_cons_erase h)
      have e := alt pre a a (xs.erase a)
      exact permZero F alt p.symm pre (cancel _ e)
    · have j := ih (fun nd => repeated (List.nodup_cons.mpr ⟨h,nd⟩)) (pre++[a])
      simpa only [List.append_assoc,List.singleton_append] using j
theorem topLine [DecidableEq α] (labels xs : List α) (length : xs.length=labels.length) (sub : xs⊆labels)
    (F G : List α → C) (f : Alternating F) (g : Alternating G) (cancel : ∀ z : C,z= -z → z=0) :
    F xs*G labels=G xs*F labels := by
  let H ys := F ys*G labels-G ys*F labels
  have alt : Alternating H := by
    intro pre a b post
    have u := f pre a b post; have v := g pre a b post; dsimp only [H]; rw [u,v]; grind only
  have zero : H xs=0 := by
    by_cases nd : xs.Nodup
    · have perm := fill nd length sub
      exact permZero H alt perm.symm [] (show H labels=0 by unfold H; grind only)
    · exact repeatedZero alt cancel xs nd []
  dsimp only [H] at zero; grind only
def tupleList {α : Type} : (m : Nat) → Sites α m → List α
  | 0,_ => []
  | m+1,x => x.1::tupleList m x.2
theorem tupleLength (m : Nat) (x : Sites α m) : (tupleList m x).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ (ih x.2)
def tupleOfList {α : Type} : (xs : List α) → Sites α xs.length
  | [] => ()
  | a::xs => (a,tupleOfList xs)
theorem tupleOfList_spec (xs : List α) : tupleList xs.length (tupleOfList xs)=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons a) ih
def push (inputs : List β) (A : α → β → C) (F : List β → C) : List α → C
  | [] => F []
  | a::xs => sumOver inputs (fun b => A a b*push inputs A (fun ys => F (b::ys)) xs)
theorem pushCongr (inputs : List β) (A : α → β → C) (F G : List β → C)
    (q : ∀ y,F y=G y) (xs : List α) : push inputs A F xs=push inputs A G xs := by
  have e := funext q; rw [e]
theorem pushNeg (inputs : List β) (A : α → β → C) (F : List β → C) (xs : List α) :
    push inputs A (fun y => -F y) xs= -push inputs A F xs := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    simp only [push,ih,Lean.Grind.Ring.mul_neg]
    have s := sumOverMulLeft inputs (fun b => A a b*push inputs A (fun ys => F (b::ys)) xs) (-1)
    simpa only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] using s.symm
theorem pushAlt (inputs : List β) (A : α → β → C) (F : List β → C) (alt : Alternating F) :
    Alternating (push inputs A F) := by
  intro pre
  induction pre generalizing F with
  | nil =>
    intro a b post
    simp only [List.nil_append,push,sumOverMulLeft]
    rw [sumOverSwap inputs inputs (fun u v => A b u*(A a v*push inputs A (fun ys => F (u::v::ys)) post))]
    have entry' (u v : β) : push inputs A (fun ys => F (u::v::ys)) post= -push inputs A (fun ys => F (v::u::ys)) post := by
      rw [←pushNeg]; apply pushCongr; exact fun ys => alt [] u v ys
    have neg (f : β → C) : -sumOver inputs f=sumOver inputs (fun w => -f w) := by
      have s := sumOverMulLeft inputs f (-1); simpa only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] using s
    rw [neg]; apply sumOverCongr; intro u; rw [neg]; apply sumOverCongr; intro v
    rw [entry' u v]; grind only
  | cons k pre ih =>
    intro a b post
    simp only [List.cons_append,push]
    have e (u : β) := ih (fun ys => F (u::ys)) (prefixAlt F alt u) a b post
    have neg := sumOverMulLeft inputs (fun u => A k u*push inputs A (fun ys => F (u::ys)) (pre++b::a::post)) (-1)
    simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at neg; rw [neg]
    apply sumOverCongr; intro u; rw [e u]; grind only
theorem pushIsMatrix (inputs : List β) (A : α → β → C) (F : List β → C) (r : Nat) (x : Sites α r) :
    push inputs A F (tupleList r x)=sumOver (indices inputs r) (fun y => matrix A r x y*F (tupleList r y)) := by
  induction r generalizing F with
  | zero => change F []=1*F []+0; grind only
  | succ r ih =>
    change sumOver inputs (fun b => A x.1 b*push inputs A (fun ys => F (b::ys)) (tupleList r x.2))=_
    change _=sumOver (productIndices inputs (indices inputs r)) (fun y : β×Sites β r => (A x.1 y.1*matrix A r x.2 y.2)*F (y.1::tupleList r y.2))
    unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro u
    rw [ih,sumOverMulLeft]; simp only [sumOver,List.map_map,Function.comp_def]
    congr 1
    apply List.map_congr_left; intro y _
    change A x.1 u*(matrix A r x.2 y*F (u::tupleList r y))=(A x.1 u*matrix A r x.2 y)*F (u::tupleList r y)
    grind only
private def pairSign (a b : Fin m) : C := if a< b then 1 else if b< a then -1 else 0
private theorem signSwap (a b : Fin m) : pairSign (C:=C) a b= -pairSign b a := by
  unfold pairSign
  by_cases h : a< b <;> by_cases z : b< a <;> simp [h,z] <;> first | omega | grind only
private def signRow (a : Fin m) : List (Fin m) → C
  | [] => 1
  | b::xs => pairSign a b*signRow a xs
def orientation {C : Type} [Lean.Grind.CommRing C] {m : Nat} : List (Fin m) → C
  | [] => 1
  | a::xs => signRow a xs*orientation xs
private theorem rowSwap (h : Fin m) (pre : List (Fin m)) (a b : Fin m) (post : List (Fin m)) :
    signRow (C:=C) h (pre++a::b::post)=signRow h (pre++b::a::post) := by
  induction pre with
  | nil => simp only [List.nil_append,signRow]; grind only
  | cons y pre ih => simp only [List.cons_append,signRow,ih]
theorem orientationAlt (m : Nat) : Alternating (orientation (C:=C) (m:=m)) := by
  intro pre a b post
  induction pre with
  | nil =>
    simp only [List.nil_append,orientation,signRow]
    rw [signSwap a b]; grind only
  | cons h pre ih =>
    simp only [List.cons_append,orientation]
    rw [rowSwap,ih]; grind only
theorem orientationIncreasing (xs : List (Fin m)) (sorted : xs.Pairwise (·<·)) : orientation (C:=C) xs=1 := by
  have row (a : Fin m) (ys : List (Fin m)) (w : ∀ b∈ys,a< b) : signRow (C:=C) a ys=1 := by
    induction ys with
    | nil => rfl
    | cons b ys ih =>
      have first := w b List.mem_cons_self
      rw [signRow,ih (fun y hy => w y (List.mem_cons_of_mem b hy))]
      simp [pairSign,first,Lean.Grind.Semiring.one_mul]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨w,q⟩ := List.pairwise_cons.mp sorted
    rw [orientation,row a xs w,ih q,Lean.Grind.Semiring.one_mul]
def tupleFrom (xs : List α) (r : Nat) (length : xs.length=r) : Sites α r := length ▸ tupleOfList xs
theorem tupleFrom_spec (xs : List α) (r : Nat) (length : xs.length=r) : tupleList r (tupleFrom xs r length)=xs := by
  cases length; exact tupleOfList_spec xs
def canonical (m : Nat) : Sites (Fin m) m := tupleFrom (List.finRange m) m (List.length_finRange (n:=m))
def slater (m : Nat) (x : Sites (Fin m) m) : C := orientation (tupleList m x)
theorem canonicalValue (m : Nat) : slater (C:=C) m (canonical m)=1 := by
  unfold slater canonical; rw [tupleFrom_spec]; exact orientationIncreasing _ (List.pairwise_lt_finRange _)
def determinant (m : Nat) (A : Fin m → Fin m → C) :=
  push (List.finRange m) A orientation (List.finRange m)
section Complex
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem conjugateCancel (z : ComplexScalar R) (h : z= -z) : z=0 := by
  have re := congrArg ComplexScalar.re h; have im := congrArg ComplexScalar.im h
  simp only [re_neg,im_neg] at re im; apply ComplexScalar.ext <;> change _=0 <;> grind only
theorem topEigenvector (m : Nat) (A : Fin m → Fin m → ComplexScalar R) (x : Sites (Fin m) m) :
    PauliPairContraction.image (indices (List.finRange m) m) (matrix A m) (slater m) x=
    slater m x*determinant m A := by
  let F := push (List.finRange m) A orientation
  let labels := List.finRange m
  have t := topLine labels (tupleList m x) (by rw [tupleLength]; exact (List.length_finRange (n:=m)).symm)
    (fun _ _ => List.mem_finRange _) F orientation (pushAlt _ A _ (orientationAlt m)) (orientationAlt m) conjugateCancel
  have c : orientation (C:=ComplexScalar R) labels=1 := orientationIncreasing _ (List.pairwise_lt_finRange _)
  rw [c,Lean.Grind.Semiring.mul_one] at t
  change F (tupleList m x)=slater m x*determinant m A at t
  exact (pushIsMatrix labels A orientation m x).symm.trans t
theorem slaterMassPositive (m : Nat) :
    0< PauliPairContraction.normSum (indices (List.finRange m) m) (slater (C:=ComplexScalar R) m) := by
  let xs := indices (List.finRange m) m
  let u := canonical m
  let f i := normSq (slater (C:=ComplexScalar R) m i)
  have e := ExteriorPauliBase.sumOnIndex xs u f (indicesNodup _ (List.nodup_finRange _) _) (indicesFull _ (fun j => List.mem_finRange j) _ u)
  have h := Compression.sumOverNonnegative xs (fun i => f i-(if u=i then f i else 0))
    (fun i _ => by split <;> have p : 0≤ f i := normSq_nonnegative _ <;> grind only)
  rw [Compression.sumOverSub,e] at h
  have one : f u=1 := by unfold f u; rw [canonicalValue,normSq_one]
  change 0< sumOver xs f; grind only
end Complex
end RankSeven.SlaterAlternant
end
section
namespace RankSeven.SlaterUnionBound
open Lean.Grind Pauli ComplexScalar OddTensorUncertainty SlaterAlternant
open PhysicalPairedReduction (dagger)
open PauliPairContraction (image normSum)
variable {R α β γ : Type} [Lean.Grind.CommRing R]
abbrev Mx (α R : Type) := α → α → ComplexScalar R
def ident [DecidableEq α] (i j : α) : ComplexScalar R := if i=j then 1 else 0
def Gram (G : Mx α R) : Prop :=
  ∃ (ι : Type) (rows : List ι) (F : ι → α → ComplexScalar R),G=matMul rows (dagger F) F
private theorem sumAppend {C δ : Type} [Lean.Grind.CommRing C] (xs ys : List δ) (f : δ → C) :
    sumOver (xs++ys) f=sumOver xs f+sumOver ys f := by
  induction xs with
  | nil => simp [sumOver]; grind only
  | cons i xs ih => simp only [List.cons_append,sumOver,List.map_cons,List.sum_cons] at *; grind only
theorem gramAdd {G1 G2 : Mx α R} (g1 : Gram G1) (g2 : Gram G2) : Gram (fun i j => G1 i j+G2 i j) := by
  obtain ⟨a,xs,A,rfl⟩ := g1; obtain ⟨b,ys,B,rfl⟩ := g2
  let F : Sum a b → α → ComplexScalar R := Sum.elim A B
  refine ⟨Sum a b,xs.map Sum.inl++ys.map Sum.inr,F,?_⟩
  funext i j
  change _=sumOver _ (fun k => ComplexScalar.star (F k i)*F k j)
  rw [sumAppend]; simp only [sumOver,List.map_map,Function.comp_def]; rfl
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
open Lean.Grind Pauli ComplexScalar OddTensorUncertainty SlaterAlternant SlaterUnionBound
open PhysicalPairedReduction (dagger)
open PauliPairContraction (image normSum)
open PhysicalCompressionEffect (OrthonormalFrame)
open OddCutReserve (PairLeakage cutLeak)
variable {R α β γ : Type} [Lean.Grind.CommRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
def word {n : Nat} (p : Word n) := wordEntry (imaginaryUnit (R:=R)) p
def compression {n m : Nat} (A : Basis n → Fin m → ComplexScalar R) (p : Word n) :=
  let xs := qubitIndices n
  matMul xs (dagger A) (matMul xs (word p) A)
private theorem unitEntry (n : Nat) (u v : Basis n) : word (R:=R) (SymmetricDefect.unitWord n) u v=ident u v := by
  unfold word ident
  induction n with
  | zero => cases u; cases v; simp [wordEntry,SymmetricDefect.unitWord]; grind only
  | succ n ih => obtain ⟨a,u⟩ := u; obtain ⟨b,v⟩ := v; cases a <;> cases b <;> by_cases h : u=v <;> simp [wordEntry,entry,SymmetricDefect.unitWord,ih,h] <;> grind only
private theorem wordHerm {n : Nat} (p : Word n) : dagger (word (R:=R) p)=word p := by
  funext i j; exact ComplexPauliMoment.wordHermitian p j i
private theorem wordGram {n : Nat} (p : Word n) : matMul (qubitIndices n) (dagger (word (R:=R) p)) (word p)=ident := by
  rw [wordHerm]; funext i j; unfold word
  rw [PhysicalAntiQuartic.physicalWordProduct imaginaryUnit imaginaryUnit_sq,PhysicalAntiQuartic.cocycleSelf,
    PhysicalAntiQuartic.labelSelf,Lean.Grind.Semiring.one_mul]; exact unitEntry n i j
private theorem identityAction [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀ i,i∈xs) (A : α→β→ ComplexScalar R) :
    matMul xs ident A=A := by
  funext i j; change sumOver xs (fun k => ident i k*A k j)=A i j
  rw [←ExteriorPauliBase.sumOnIndex xs i (fun k => A k j) nd (full i)]
  apply sumOverCongr; intro k; by_cases h : i=k <;> simp only [ident,h,ite_true,ite_false,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul]
private theorem negLeft (xs : List β) (A B : α→β→ ComplexScalar R) (M : β→γ→ ComplexScalar R) :
    matMul xs (fun i j => A i j-B i j) M = fun i j => matMul xs A M i j-matMul xs B M i j := by
  funext i j; unfold matMul; rw [←Compression.sumOverSub]; apply sumOverCongr; intro k; grind only
private theorem negRight (xs : List β) (M : α→β→ ComplexScalar R) (A B : β→γ→ ComplexScalar R) :
    matMul xs M (fun i j => A i j-B i j) = fun i j => matMul xs M A i j-matMul xs M B i j := by
  funext i j; unfold matMul; rw [←Compression.sumOverSub]; apply sumOverCongr; intro k; grind only
theorem compressionHerm {n m : Nat} (A : Basis n → Fin m → ComplexScalar R) (p : Word n) :
    dagger (compression A p)=compression A p := by
  unfold compression; rw [PhysicalPairedReduction.daggerProduct,PhysicalPairedReduction.daggerProduct,
    PhysicalPairedReduction.daggerInvolution,wordHerm,matMulAssoc]
theorem compressionComplement {n m : Nat} (A : Basis n → Fin m → ComplexScalar R) (p : Word n)
    (orth : matMul (qubitIndices n) (dagger A) A=ident) :
    Gram (fun i j => ident i j-matMul (List.finRange m) (dagger (compression A p)) (compression A p) i j) := by
  let xs := qubitIndices n
  let ys := List.finRange m
  let W := word (R:=R) p
  let X := matMul xs W A
  let H := compression A p
  let Y := matMul ys A H
  let G := matMul ys (dagger H) H
  have x : matMul xs (dagger X) X=ident := by
    unfold X; rw [PhysicalPairedReduction.daggerProduct,matMulAssoc,←matMulAssoc xs xs (dagger W) W A,wordGram,
      identityAction xs (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n)]
    exact orth
  have raw : matMul xs (dagger A) X=H := rfl
  have rev : matMul xs (dagger X) A=dagger H := by
    rw [←raw]; conv => rhs; rw [PhysicalPairedReduction.daggerProduct,PhysicalPairedReduction.daggerInvolution]
  have xy : matMul xs (dagger X) Y=G := by unfold Y G; rw [←matMulAssoc,rev]
  have yx : matMul xs (dagger Y) X=G := by unfold Y G; rw [PhysicalPairedReduction.daggerProduct,matMulAssoc,raw]
  have yy : matMul xs (dagger Y) Y=G := by
    unfold Y G; rw [PhysicalPairedReduction.daggerProduct,matMulAssoc,←matMulAssoc xs ys (dagger A) A H,orth,
      identityAction ys (List.nodup_finRange _) (fun i => List.mem_finRange i)]
  let L i j := X i j-Y i j
  have starL : dagger L=fun i j => dagger X i j-dagger Y i j := by
    funext i j; change ComplexScalar.star (X j i-Y j i)=ComplexScalar.star (X j i)-ComplexScalar.star (Y j i)
    apply ComplexScalar.ext <;> simp <;> grind only
  refine ⟨Basis n,xs,L,?_⟩
  change (fun i j => ident i j-G i j)=matMul xs (dagger L) L
  rw [starL]; unfold L; rw [negLeft,negRight,negRight,x,xy,yx,yy]
  funext i j; grind only
private theorem reSum {ι : Type} (xs : List ι) (a : ι → ComplexScalar R) :
    (sumOver xs a).re=sumOver xs (fun i => (a i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (a i+sumOver xs a).re=_; rw [re_add,ih]; rfl
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def traceLoss {n m : Nat} (A : Basis n → Fin m → ComplexScalar R) (p : Word n) :=
  let H := compression A p
  (trace (List.finRange m) (fun i j => ident i j-matMul (List.finRange m) (dagger H) H i j)).re
def sublabel (r : Fin 7) (i : Fin (r.val+1)) : Fin 7 := ⟨i.val,by have := i.isLt; have := r.isLt; omega⟩
def restrictFrame {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (r : Fin 7) (x : Basis n) (i : Fin (r.val+1)) := A x (sublabel r i)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem cutSum (r : Fin 7) (f : Fin 7 → R) :
    sumOver (List.finRange (r.val+1)) (fun i => f (sublabel r i))=
      sumOver PauliReserveSlots.labels (fun i => PauliReserveSlots.cut r i*f i) := by
  have table : ∀ r : Fin 7, (List.finRange (r.val+1)).map (sublabel r)=PauliReserveSlots.labels.filter (fun i => decide (i≤ r)) := by decide
  have mapped : sumOver ((List.finRange (r.val+1)).map (sublabel r)) f=sumOver (List.finRange (r.val+1)) (fun i => f (sublabel r i)) := by
    simp only [sumOver,List.map_map,Function.comp_def]
  rw [←mapped,table]
  have filter (xs : List (Fin 7)) : sumOver (xs.filter (fun i => decide (i≤ r))) f=sumOver xs (fun i => PauliReserveSlots.cut r i*f i) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.filter_cons]
      by_cases h : a≤ r <;> simp [h,PauliReserveSlots.cut,sumOver] at ih ⊢ <;> grind only
  exact filter _
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem traceLossEqCut {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (r : Fin 7) (p : Word n) :
    traceLoss (restrictFrame A r) p=cutLeak A r p := by
  let xs := List.finRange (r.val+1)
  let M i j := normSq (FrameExteriorSector.framedWord A p i j)
  let m (i j : Fin (r.val+1)) := M (sublabel r i) (sublabel r j)
  let c := PauliReserveSlots.cut (R:=R) r
  let L := PauliReserveSlots.labels
  have eq (i j) : compression (restrictFrame A r) p i j=FrameExteriorSector.framedWord A p (sublabel r i) (sublabel r j) := rfl
  have left : traceLoss (restrictFrame A r) p=sumOver xs (fun _ => (1:R))-sumOver xs (fun i => sumOver xs (m i)) := by
    unfold traceLoss trace
    change (sumOver xs (fun i => ident i i-sumOver xs (fun j =>
      ComplexScalar.star (compression (restrictFrame A r) p j i)*compression (restrictFrame A r) p j i))).re=_
    simp only [reSum,re_sub,ident,ite_true,re_one,re_star_mul_self,eq,Compression.sumOverSub]
    rw [sumOverSwap xs xs (fun i j => M (sublabel r j) (sublabel r i))]
  have mask (i) : c i*1=c i*c i := by unfold c PauliReserveSlots.cut; split <;> grind only
  have size : sumOver xs (fun _ => (1:R))=sumOver L (fun i => c i*c i) := by
    have h := cutSum r (fun _ => (1:R)); exact h.trans (sumOverCongr L mask)
  have row (i : Fin 7) : sumOver xs (fun j => M i (sublabel r j))=sumOver L (fun j => c j*M i j) := cutSum r (M i)
  have block : sumOver xs (fun i => sumOver xs (m i))=sumOver L (fun i => sumOver L (fun j => c i*c j*M i j)) := by
    dsimp only [m]; simp only [row]
    rw [cutSum r (fun i => sumOver L (fun j => c j*M i j))]
    apply sumOverCongr; intro i; rw [sumOverMulLeft]; apply sumOverCongr; intro j; grind only
  rw [left,size,block]; rfl
end Order
end RankSeven.PhysicalOddLeakage
end
section
namespace RankSeven.ThreeLegFourier
open Lean.Grind Pauli ComplexScalar OddTensorUncertainty SlaterAlternant SlaterUnionBound
open PhysicalPairedReduction (dagger)
open PhysicalOddLeakage (word compression)
open PauliPairContraction (image normSum)
variable {R α β γ : Type} [Lean.Grind.CommRing R]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem determinantGramNonnegative {m : Nat} {H : Mx (Fin m) R} (gram : Gram H) :
    0≤(determinant m H).re := by
  let xs := indices (List.finRange m) m
  let z := slater (C:=ComplexScalar R) m
  let M := matrix H m
  let d := determinant m H
  have lifted : Gram M := by
    obtain ⟨a,rows,F,eq⟩ := gram
    refine ⟨Sites a m,indices rows m,matrix F m,?_⟩
    unfold M; rw [matrixDagger,matrixComp,eq]
  have n := energyNonnegative xs lifted z
  have v : energy xs M z=normSum xs z*d.re :=
    energyEigen xs M z d (fun i _ _ => topEigenvector m H i)
  rw [v] at n
  have pos : 0< normSum xs z := slaterMassPositive m
  apply Classical.byContradiction; intro bad
  have a := Lean.Grind.OrderedRing.mul_pos pos (show 0< -d.re by change ¬0≤ d.re at bad; grind only); grind only
theorem determinantScale {m : Nat} (c : ComplexScalar R) (H : Mx (Fin m) R) :
    determinant m (fun i j => c*H i j)=c^m*determinant m H := by
  let xs := indices (List.finRange m) m
  let z := slater (C:=ComplexScalar R) m
  let a := canonical m
  have k := topEigenvector m (fun i j => c*H i j) a
  have h := topEigenvector m H a
  have ca : z a=1 := canonicalValue m
  change sumOver xs (fun j => matrix (fun i j => c*H i j) m a j*z j)=z a*_ at k
  change sumOver xs (fun j => matrix H m a j*z j)=z a*determinant m H at h
  rw [ca,Lean.Grind.Semiring.one_mul] at k h
  rw [←k,←h,sumOverMulLeft]; apply sumOverCongr; intro j; rw [matrixScale]; grind only
end Order
variable {C : Type} [Lean.Grind.CommRing C]
def detThree (A : Fin 3 → Fin 3 → C) := A 0 0*(A 1 1*A 2 2-A 1 2*A 2 1)-
  A 0 1*(A 1 0*A 2 2-A 1 2*A 2 0)+A 0 2*(A 1 0*A 2 1-A 1 1*A 2 0)
theorem determinantThree (A : Fin 3 → Fin 3 → C) : determinant 3 A=detThree A := by
  have L : List.finRange 3=[0,1,2] := by decide
  unfold determinant; rw [L]; simp only [push,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  let sign (i j : Fin 3) : C := if i< j then 1 else if j< i then -1 else 0
  have three (i j k : Fin 3) : orientation (C:=C) [i,j,k]=(sign i j*(sign i k*1))*((sign j k*1)*(1*1)) := rfl
  simp +decide only [three,sign,ite_true,ite_false]
  unfold detThree; grind only
def shift (H : Mx (Fin m) R) (s : Bool) (i j : Fin m) : ComplexScalar R :=
  ident i j+(if s then 1 else -1)*H i j
private theorem identityLeft {m : Nat} (H : Mx (Fin m) R) :
    matMul (List.finRange m) ident H=H := by
  funext i j; change sumOver _ (fun k => ident i k*H k j)=_
  rw [←ExteriorPauliBase.sumOnIndex (List.finRange m) i (fun k => H k j) (List.nodup_finRange m) (List.mem_finRange i)]
  apply sumOverCongr; intro k; by_cases h : i=k <;> simp only [ident,h,ite_true,ite_false,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.one_mul]
private theorem identityRight {m : Nat} (H : Mx (Fin m) R) :
    matMul (List.finRange m) H ident=H := by
  funext i j; change sumOver _ (fun k => H i k*ident k j)=_
  rw [←ExteriorPauliBase.sumOnIndex (List.finRange m) j (H i) (List.nodup_finRange m) (List.mem_finRange j)]
  apply sumOverCongr; intro k; by_cases h : j=k
  · subst k; simp only [ident,ite_true,Lean.Grind.Semiring.mul_one]
  · have ne : k≠j := fun e => h e.symm
    simp only [ident,h,ne,ite_false,Lean.Grind.Semiring.mul_zero]
private theorem hermitianIdentity {m : Nat} : dagger (ident (R:=R) (α:=Fin m))=ident := by
  funext i j; change ComplexScalar.star (ident j i)=ident i j
  by_cases h : i=j
  · subst j; simp only [ident,ite_true]; apply ComplexScalar.ext <;> simp <;> grind only
  · have z : j≠i := fun e => h e.symm
    simp only [ident,h,z,ite_false]; apply ComplexScalar.ext <;> simp <;> grind only
theorem shiftGram {m : Nat} (H : Mx (Fin m) R) (herm : dagger H=H)
    (comp : Gram (fun i j => ident i j-matMul (List.finRange m) (dagger H) H i j)) (b : Bool) :
    Gram (fun i j => (2:ComplexScalar R)*shift H b i j) := by
  let xs := List.finRange m
  let S := shift H b
  let k : ComplexScalar R := if b then 1 else -1
  have realK : ComplexScalar.star k=k := by cases b <;> dsimp only [k] <;> apply ComplexScalar.ext <;> simp <;> grind only
  have ksq : k*k=1 := by cases b <;> dsimp only [k] <;> grind only
  have sh : dagger S=S := by
    funext i j
    have e := congrFun (congrFun herm i) j
    have id := congrFun (congrFun (hermitianIdentity (R:=R) (m:=m)) i) j
    change ComplexScalar.star (H j i)=H i j at e; change ComplexScalar.star (ident j i)=ident i j at id
    change ComplexScalar.star (ident j i+k*H j i)=ident i j+k*H i j
    rw [ComplexScalar.star_add,ComplexScalar.star_mul,realK,e,id]
  have sq : Gram (matMul xs (dagger S) S) := ⟨Fin m,xs,S,rfl⟩
  have add := gramAdd sq comp
  change Gram (fun i j => 2*S i j)
  apply Eq.mp (congrArg Gram (show (fun i j => matMul xs (dagger S) S i j+(ident i j-matMul xs (dagger H) H i j))=(fun i j => 2*S i j) from ?_)) add
  funext i j; rw [sh,herm]
  have expand (a) : S i a*S a j=ident i a*ident a j+k*(ident i a*H a j)+k*(H i a*ident a j)+H i a*H a j := by
    change (ident i a+k*H i a)*(ident a j+k*H a j)=_
    have v := congrArg (fun z => z*(H i a*H a j)) ksq; grind only
  change sumOver xs (fun a => S i a*S a j)+_=_
  rw [sumOverCongr xs expand]; simp only [sumOverAdd,←sumOverMulLeft]
  change matMul xs ident ident i j+k*matMul xs ident H i j+k*matMul xs H ident i j+matMul xs H H i j+(ident i j-matMul xs H H i j)=2*(ident i j+k*H i j)
  rw [identityLeft,identityLeft,identityRight]; grind only
section Physical
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem rankThreeTraceLoss (H : Mx (Fin 3) R) (herm : dagger H=H)
    (comp : Gram (fun i j => ident i j-matMul (List.finRange 3) (dagger H) H i j)) :
    1-(trace (List.finRange 3) H).re^2≤3-
      sumOver (List.finRange 3) (fun i => sumOver (List.finRange 3) (fun j => normSq (H i j))) := by
  let xs := List.finRange 3
  have non (b : Bool) : 0≤(determinant 3 (shift H b)).re := by
    have h := determinantGramNonnegative (shiftGram H herm comp b)
    rw [determinantScale] at h
    have e : (2:ComplexScalar R)^3=ofReal (8:R) := by
      have pure : (2:ComplexScalar R)=ofReal (2:R) := rfl
      rw [pure,←PhysicalPairedReduction.realEmbeddingPow]; apply congrArg ofReal; grind only
    rw [e] at h; simp only [re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul] at h; grind only
  let T := trace xs H
  let F := trace xs (matMul xs H H)
  have L : xs=[0,1,2] := by decide
  have traceId : determinant 3 (shift H true)+determinant 3 (shift H false)=2+T^2-F := by
    rw [determinantThree,determinantThree]
    unfold detThree T F trace matMul
    simp +decide only [shift,ident,ite_true,ite_false,L,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind only
  have trHerm : ComplexScalar.star T=T := by
    unfold T trace; rw [ComplexExterior.starSumOver]
    apply sumOverCongr; intro i; exact congrFun (congrFun herm i) i
  have ti := congrArg ComplexScalar.im trHerm; rw [im_star] at ti
  have im : T.im=0 := by grind only
  have tSq : (T^2).re=T.re^2 := by rw [Lean.Grind.Semiring.pow_two,re_mul,im]; grind only
  have fr : F.re=sumOver xs (fun i => sumOver xs (fun j => normSq (H i j))) := by
    unfold F trace matMul
    have reSum (f : Fin 3 → ComplexScalar R) : (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
      rw [L]; simp [sumOver]
    rw [reSum]; apply sumOverCongr; intro i; rw [reSum]; apply sumOverCongr; intro j
    have e := congrFun (congrFun herm j) i
    change ComplexScalar.star (H i j)=H j i at e
    rw [←e,show H i j*ComplexScalar.star (H i j)=ComplexScalar.star (H i j)*H i j by grind only,re_star_mul_self]
  have id := congrArg ComplexScalar.re traceId
  simp only [re_add,re_sub,tSq,fr] at id
  have c : (2:ComplexScalar R).re=(2:R) := rfl
  rw [c] at id
  have hp := non true; have hm := non false
  change 1-T.re^2≤3-sumOver xs (fun i => sumOver xs (fun j => normSq (H i j))); grind only
theorem negativeCrossBound (x y b a l : R) (xn : 0≤ x) (yn : 0≤ y) (bn : 0≤ b) (an : 0≤ a) (ln : 0≤ l)
    (residual : a=1-x^2-b) (oddLoss : 1-(y-x)^2≤ a+l) :
    let D := y^2*(b+a)+x^2*(b+l)
    10*x*y*b≤4*D ∧ (2*x^2≤1 → 30*x*y*b≤11*D) := by
  let D := y^2*(b+a)+x^2*(b+l)
  have x2 := squareNonnegative x; have y2 := squareNonnegative y
  have u := Lean.Grind.OrderedRing.mul_nonneg y2 an
  have v := Lean.Grind.OrderedRing.mul_nonneg x2 ln
  have base : (x^2+y^2)*b≤ D := by unfold D; grind only
  by_cases low : y≤2*x
  · have q := Lean.Grind.OrderedRing.mul_nonneg yn (show 0≤2*x-y by grind only)
    have floor : b≤ l := by grind only
    have extra := Lean.Grind.OrderedRing.mul_nonneg x2 (show 0≤ l-b by grind only)
    have cost : (2*x^2+y^2)*b≤ D := by unfold D; grind only
    have f := squareNonnegative (11*y-15*x)
    have m := Lean.Grind.OrderedRing.mul_nonneg (show 0≤11*(2*x^2+y^2)-30*x*y by grind only) bn
    have d0 := Lean.Grind.OrderedRing.mul_nonneg (show 0≤2*x^2+y^2 by grind only) bn
    change 10*x*y*b≤4*D ∧ (_ → 30*x*y*b≤11*D)
    exact ⟨by grind only,fun _ => by grind only⟩
  · have high : 2*x≤ y := by grind only
    have q := Lean.Grind.OrderedRing.mul_nonneg (show 0≤2*y-x by grind only) (show 0≤2*y-4*x by grind only)
    have m := Lean.Grind.OrderedRing.mul_nonneg (show 0≤4*(x^2+y^2)-10*x*y by grind only) bn
    change 10*x*y*b≤4*D ∧ (2*x^2≤1 → 30*x*y*b≤11*D)
    refine ⟨by grind only,?_⟩; intro hx
    by_cases overCase : 7*x≤3*y
    · have f := Lean.Grind.OrderedRing.mul_nonneg (show 0≤3*y-7*x by grind only) (show 0≤33*y-13*x by grind only)
      have g := Lean.Grind.OrderedRing.mul_nonneg (show 0≤11*(x^2+y^2)-30*x*y by grind only) bn
      grind only
    · have yy := Lean.Grind.OrderedRing.mul_nonneg (show 0≤7*x-3*y by grind only) (show 0≤3*(y-x)+4*x by grind only)
      have order := Lean.Grind.OrderedRing.mul_nonneg yn (show 0≤ y-2*x by grind only)
      have mod := Lean.Grind.OrderedRing.mul_nonneg (show 0≤1-2*x^2 by grind only) (show 0≤(y-x)^2-x^2 by grind only)
      have slack := Lean.Grind.OrderedRing.mul_nonneg (show 0≤2*x^2-(y-x)^2 by grind only) (show 0≤1-x^2-b by grind only)
      have odd := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left oddLoss x2
      have monotone := Lean.Grind.OrderedRing.mul_nonneg (show 0≤ y^2-x^2 by
        have m := Lean.Grind.OrderedRing.mul_nonneg (show 0≤ y-x by grind only) (show 0≤ y+x by grind only); grind only) an
      have strong : (2*x^2+2*x*y)*b≤ D := by unfold D; grind only
      have ratio := Lean.Grind.OrderedRing.mul_nonneg xn (show 0≤22*x-8*y by grind only)
      have p := Lean.Grind.OrderedRing.mul_nonneg (show 0≤11*(2*x^2+2*x*y)-30*x*y by grind only) bn
      grind only
def head (H : Mx (Fin 3) R) := (H 0 0).re
def middle (H : Mx (Fin 3) R) := (H 1 1).re+(H 2 2).re
def crossWeight (H : Mx (Fin 3) R) := normSq (H 1 0)+normSq (H 2 0)
def middleLoss (H : Mx (Fin 3) R) :=
  2-(normSq (H 1 1)+normSq (H 1 2)+normSq (H 2 1)+normSq (H 2 2))
def localDefect (H : Mx (Fin 3) R) :=
  (middle H)^2*(1-(head H)^2)+(head H)^2*middleLoss H
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem reSum (xs : List α) (f : α → ComplexScalar R) : (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=_; rw [re_add,ih]; rfl
theorem columnContraction {m : Nat} (H : Mx (Fin m) R)
    (comp : Gram (fun i j => ident i j-matMul (List.finRange m) (dagger H) H i j)) (i : Fin m) :
    sumOver (List.finRange m) (fun j => normSq (H j i))≤1 := by
  obtain ⟨a,xs,F,e⟩ := comp
  have q := congrArg ComplexScalar.re (congrFun (congrFun e i) i)
  change (ident i i-sumOver (List.finRange m) (fun j => ComplexScalar.star (H j i)*H j i)).re=
    (sumOver xs (fun j => ComplexScalar.star (F j i)*F j i)).re at q
  simp only [ident,ite_true,re_sub,re_one,reSum,re_star_mul_self] at q
  have nn := Compression.sumOverNonnegative xs (fun j => normSq (F j i)) (fun _ _ => normSq_nonnegative _)
  grind only
theorem physicalLocalPrices {n : Nat} (A : Basis n → Fin 3 → ComplexScalar R)
    (orth : matMul (qubitIndices n) (dagger A) A=ident) (p : Word n) :
    let H := compression A p
    let C := head H*middle H*crossWeight H
    0≤ localDefect H ∧ -4*localDefect H≤10*C ∧ (2*(head H)^2≤1 → -11*localDefect H≤30*C) := by
  let H := compression A p
  let r := head H
  let u := middle H
  let b := crossWeight H
  let a := 1-r^2-b
  let l := middleLoss H-b
  let D := localDefect H
  have herm := PhysicalOddLeakage.compressionHerm A p
  change dagger H=H at herm
  have comp := PhysicalOddLeakage.compressionComplement A p orth
  have d (i : Fin 3) := columnContraction H comp i
  have N : List.finRange 3=[0,1,2] := by decide
  have sy (i j : Fin 3) : normSq (H i j)=normSq (H j i) := by
    have z := congrFun (congrFun herm j) i; change ComplexScalar.star (H i j)=H j i at z; rw [←z,normSq_star]
  have re (i : Fin 3) : (H i i).im=0 := by
    have z := congrArg ComplexScalar.im (congrFun (congrFun herm i) i)
    change (ComplexScalar.star (H i i)).im=(H i i).im at z; rw [im_star] at z; grind only
  have sq : normSq (H 0 0)=r^2 := by unfold normSq r head; rw [re]; grind only
  have d0 := d 0; have d1 := d 1; have d2 := d 2
  simp only [N,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sq] at d0 d1 d2
  rw [sy 0 1] at d1; rw [sy 0 2] at d2
  have bn : 0≤ b := by have := normSq_nonnegative (H 1 0); have := normSq_nonnegative (H 2 0); unfold b crossWeight; grind only
  have an : 0≤ a := by unfold a b crossWeight; grind only
  have ln : 0≤ l := by unfold l b crossWeight middleLoss; grind only
  have ht := rankThreeTraceLoss H herm comp
  simp only [trace,N,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,re_add,re_zero,sq] at ht
  rw [sy 0 1,sy 0 2] at ht
  have q : 1-(u+r)^2≤ a+l := by dsimp only [a,l,b,r,u,head,middle,middleLoss,crossWeight,H] at ht ⊢; grind only
  have cost : D=u^2*(b+a)+r^2*(b+l) := by dsimp only [D,localDefect,r,u,l,a]; grind only
  have dx := Lean.Grind.OrderedRing.mul_nonneg (squareNonnegative u) (show 0≤ b+a by grind only)
  have dy := Lean.Grind.OrderedRing.mul_nonneg (squareNonnegative r) (show 0≤ b+l by grind only)
  have dn : 0≤ D := by grind only
  have z (x y : R) (xn : 0≤ x) (yn : 0≤ y) (xx : x^2=r^2) (yy : y^2=u^2)
      (prod : x*y= -(r*u)) (loss : (y-x)^2=(u+r)^2) :
      -4*D≤10*(r*u*b) ∧ (2*r^2≤1 → -11*D≤30*(r*u*b)) := by
    have h := negativeCrossBound x y b a l xn yn bn an ln (by unfold a; grind only) (by grind only)
    have w := congrArg (fun k => k*b) prod
    simp only [xx,yy] at h; grind only
  change 0≤ D ∧ -4*D≤10*(r*u*b) ∧ (2*r^2≤1 → -11*D≤30*(r*u*b))
  refine ⟨dn,?_⟩
  by_cases pos : 0≤ r*u
  · have nn := Lean.Grind.OrderedRing.mul_nonneg pos bn; exact ⟨by grind only,fun _ => by grind only⟩
  · by_cases first : 0≤ r
    · have t : 0≤ -u := by by_cases h : 0≤ u; have := Lean.Grind.OrderedRing.mul_nonneg first h; grind only; grind only
      exact z r (-u) first t rfl (by grind only) (by grind only) (by grind only)
    · have xn : 0≤ -r := by grind only
      have yn : 0≤ u := by
        by_cases h : 0≤ u; exact h
        have := Lean.Grind.OrderedRing.mul_nonneg xn (show 0≤ -u by grind only); grind only
      exact z (-r) u xn yn (by grind only) rfl (by grind only) (by grind only)
end Physical
end RankSeven.ThreeLegFourier
end
section
namespace RankSeven.SixPointRounding
open Lean.Grind Pauli ComplexScalar JointProbeGram JointProbePayment WeightedProbeShift
open MixedDefect (oddWords)
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
private theorem sumLe {α : Type} (xs : List α) (f g : α → R) (h : ∀ a∈xs,f a≤ g a) :
    sumOver xs f≤ sumOver xs g := by
  have e := Compression.sumOverNonnegative xs (fun a => g a-f a) (fun a ha => by have := h a ha; grind only)
  rw [Compression.sumOverSub] at e; grind only
private theorem squareSum {α : Type} (xs : List α) (f : α → R) (h : ∀ a∈xs,0≤ f a) :
    sumOver xs (fun a => (f a)^2)≤(sumOver xs f)^2 := by
  induction xs with
  | nil => change (0:R)≤0^2; grind only
  | cons a xs ih =>
    have nn y hy := h y (List.mem_cons_of_mem a hy)
    have s := Compression.sumOverNonnegative xs f nn
    have m := Lean.Grind.OrderedRing.mul_nonneg (h a List.mem_cons_self) s
    have r := ih nn
    change (f a)^2+sumOver xs _≤(f a+sumOver xs f)^2; grind only
private theorem singleOut {α : Type} (xs : List α) (f : α → R) (nn : ∀ a∈xs,0≤ f a)
    (x : α) (hx : x∈xs) :
    0≤ sumOver xs f-f x ∧ sumOver xs (fun a => (f a)^2)≤(f x)^2+(sumOver xs f-f x)^2 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have non y hy := nn y (List.mem_cons_of_mem a hy)
    change 0≤ f a+sumOver xs f-f x ∧ (f a)^2+sumOver xs _≤(f x)^2+(f a+sumOver xs f-f x)^2
    cases List.mem_cons.mp hx with
    | inl r =>
      subst x; have p := Compression.sumOverNonnegative xs f non
      have q := squareSum xs f non; grind only
    | inr r =>
      have v := ih non r
      have m := Lean.Grind.OrderedRing.mul_nonneg (nn a List.mem_cons_self) v.1
      have n := nn a List.mem_cons_self; grind only
theorem sixMassSquares {α : Type} (xs : List α) (h : α → R) (bounds : ∀ a∈xs,0≤ h a ∧ h a≤4)
    (total : sumOver xs h≤6) : sumOver xs (fun a => (h a)^2)≤20 := by
  classical
  by_cases small : ∀ a∈xs,h a≤3
  · have e := sumLe xs (fun a => (h a)^2) (fun a => 3*h a) (fun a ha => by
      have m := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (small a ha) (bounds a ha).1; grind only)
    rw [←sumOverMulLeft] at e; grind only
  · have ex : ∃ a∈xs,3≤ h a := by
      apply Classical.byContradiction; intro no; apply small; intro a ha
      have h' : ¬3≤ h a := fun r => no ⟨a,ha,r⟩; grind only
    obtain ⟨a,ha,lo⟩ := ex
    have r := singleOut xs h (fun y hy => (bounds y hy).1) a ha
    have s := Lean.Grind.OrderedRing.mul_nonneg (show 0≤6-sumOver xs h by grind only)
      (show 0≤6-h a+(sumOver xs h-h a) by have := (bounds a ha).2; grind only)
    have b := Lean.Grind.OrderedRing.mul_nonneg (show 0≤4-h a by have := (bounds a ha).2; grind only) (show 0≤ h a-2 by grind only)
    grind only
theorem sectorFive {α : Type} (xs : List α) (a b tr : α → R)
    (bounds : ∀ j∈xs,0≤ a j+b j ∧ a j+b j≤4)
    (total : sumOver xs (fun j => a j+b j)≤6)
    (crossBlock : ∀ j∈xs,tr j≤ a j*b j) : sumOver xs tr≤5 := by
  have e := sixMassSquares xs (fun j => a j+b j) bounds total
  have s := sumLe xs (fun j => 4*tr j) (fun j => (a j+b j)^2) (fun j hj => by
    have sq : 0≤(a j-b j)^2 := squareNonnegative _
    have w := crossBlock j hj; grind only)
  rw [←sumOverMulLeft] at s; grind only
def headWeight {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) :=
  pairWeight A p 0 1+pairWeight A p 0 2
theorem headWeightLeSix {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) :
    headWeight A p≤ sixVertexMass A p := by
  let es := SectorDefectAccounting.wedgePairs ((List.finRange 7).filter (fun i => i.val<6))
  have pairs : es=(0,1)::(0,2)::(es.drop 2) := by decide
  have pos := Compression.sumOverNonnegative (es.drop 2) (fun e => pairWeight A p e.1 e.2)
    (fun e _ => normSq_nonnegative _)
  change pairWeight A p 0 1+pairWeight A p 0 2≤ sumOver es _
  conv => rhs; rw [pairs]
  change _≤ pairWeight A p 0 1+(pairWeight A p 0 2+sumOver (es.drop 2) (fun e => pairWeight A p e.1 e.2)); grind only
private theorem avgLe (half : R) (h2 : 2*half=1) {n : Nat} (f g : Word n → R)
    (point : ∀ p∈oddWords n,f p≤ g p) : oddAverage half f≤ oddAverage half g := by
  have pos (m : Nat) : 0≤ half^m := by
    induction m with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_le_one
    | succ m ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by grind only)
  exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (sumLe _ _ _ point) (show 0≤2*half^n by have := pos n; grind only)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem avgAdd (half : R) {n : Nat} (f g : Word n → R) :
    oddAverage half (fun p => f p+g p)=oddAverage half f+oddAverage half g := by
  unfold oddAverage; rw [sumOverAdd]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem avgSub (half : R) {n : Nat} (f g : Word n → R) :
    oddAverage half (fun p => f p-g p)=oddAverage half f-oddAverage half g := by
  unfold oddAverage; rw [Compression.sumOverSub]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem avgScale (half c : R) {n : Nat} (f : Word n → R) :
    oddAverage half (fun p => c*f p)=c*oddAverage half f := by
  unfold oddAverage; rw [←sumOverMulLeft]; grind only
structure RoundedSector (half : R) {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (delta : R) where
  member : Word n → Bool
  mass : oddAverage half (fun p => if member p then (1:R) else 0)=2
  trace : oddAverage half (fun p => if member p then sixVertexMass A p else 0)≤5
  inner : ∀ p∈oddWords n, member p=true → 1-delta≤ headWeight A p
  outer : ∀ p∈oddWords n, member p=false → headWeight A p≤ delta
theorem physicalLeakage (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R)
    (mu : Fin 7 → R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) (delta : R)
    (C : RoundedSector half A delta) :
    let M := physicalPayment half h2 k A mu
    let leak := oddAverage half (fun p => if C.member p then 0 else headWeight A p)
    oddAverage half (fun p => if C.member p then 1-headWeight A p else 0)=leak ∧
    0≤ leak ∧ 2*(1-delta)*leak≤ M.kappa ∧ M.sixMass≤5+(2+delta)*leak := by
  let P := headWeight A
  let S := sixVertexMass A
  let ind (p : Word (k+3)) : R := if C.member p then 1 else 0
  let cap (p : Word (k+3)) := if C.member p then S p else 0
  let lin (p : Word (k+3)) := if C.member p then 1-P p else 0
  let out (p : Word (k+3)) := if C.member p then 0 else P p
  have wt : oddAverage half P=2 := by
    have e1 := pairWeightAverage half h2 A orth 0 1 (by decide)
    have e2 := pairWeightAverage half h2 A orth 0 2 (by decide)
    unfold P headWeight; rw [avgAdd,e1,e2]; grind only
  have mass : oddAverage half ind=2 := C.mass
  have trace : oddAverage half cap≤5 := C.trace
  have decomp : P=fun p => ind p-lin p+out p := by
    funext p; cases eq : C.member p <;> simp [ind,lin,out,eq] <;> grind only
  have eq : oddAverage half lin=oddAverage half out := by
    conv at wt => lhs; rw [decomp,avgAdd,avgSub]
    grind only
  have pp (p : Word (k+3)) : 0≤ P p := by
    have n1 : 0≤ pairWeight A p 0 1 := normSq_nonnegative _
    have n2 : 0≤ pairWeight A p 0 2 := normSq_nonnegative _
    dsimp only [P,headWeight]; grind only
  have ub (p : Word (k+3)) (hp : p∈oddWords (k+3)) : P p≤1 := by
    have t := leadingTriangle A orth p hp
    have n : 0≤ pairWeight A p 1 2 := normSq_nonnegative _
    dsimp only [P,headWeight]; grind only
  have non := avgLe half h2 (fun _ => 0) out (fun p _ => by
    cases e : C.member p <;> simp only [out,e,Bool.false_eq_true,ite_false,ite_true]; exact pp p; exact Std.le_refl _)
  have zero : oddAverage half (fun _ : Word (k+3) => 0)=0 := by
    simpa only [Lean.Grind.Semiring.zero_mul] using avgScale half (0:R) P
  rw [zero] at non
  have gram := avgLe half h2 (fun p => (1-delta)*(lin p+out p)) (fun p => P p*(1-P p)) (fun p hp => by
    have l := pp p; have u := ub p hp
    cases e : C.member p with
    | false =>
      have o : P p≤ delta := C.outer p hp e
      have m := Lean.Grind.OrderedRing.mul_nonneg l (show 0≤ delta-P p by grind only)
      simp only [lin,out,e,Bool.false_eq_true,ite_false]; grind only
    | true =>
      have i : 1-delta≤ P p := C.inner p hp e
      have m := Lean.Grind.OrderedRing.mul_nonneg (show 0≤ P p-(1-delta) by grind only) (show 0≤1-P p by grind only)
      simp only [lin,out,e,ite_true]; grind only)
  rw [avgScale,avgAdd,eq] at gram
  have bound := avgLe half h2 (fun p => P p*S p) (fun p => cap p-(1-delta)*lin p+3*out p) (fun p hp => by
    cases e : C.member p with
    | false =>
      have u : S p≤3 := sixMassLeThree A orth p hp
      have m := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left u (pp p)
      simp only [cap,lin,out,e,Bool.false_eq_true,ite_false]; grind only
    | true =>
      have i : 1-delta≤ P p := C.inner p hp e
      have u := ub p hp
      have s : P p≤ S p := headWeightLeSix A p
      have m := Lean.Grind.OrderedRing.mul_nonneg (show 0≤ S p-(1-delta) by grind only) (show 0≤1-P p by grind only)
      simp only [cap,lin,out,e,ite_true]; grind only)
  rw [avgAdd,avgSub,avgScale,avgScale,eq] at bound
  change oddAverage half lin=oddAverage half out ∧ 0≤ oddAverage half out ∧
    2*(1-delta)*oddAverage half out≤ oddAverage half (fun p => P p*(1-P p)) ∧
    oddAverage half (fun p => P p*S p)≤5+(2+delta)*oddAverage half out
  exact ⟨eq,non,by grind only,by grind only⟩
end RankSeven.SixPointRounding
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
private theorem cycle {n : Nat} (xs : List (Pair n)) (F : Word n → Pair n → Pair n → C) :
    sumOver (words n) (fun p => sumOver xs (fun e => sumOver xs (F p e)))=
      sumOver xs (fun e => sumOver xs (fun f => sumOver (words n) (fun p => F p e f))) := by
  rw [sumOverSwap]; apply sumOverCongr; intro e; rw [sumOverSwap]
private theorem crossed (xs : List α) (G H : α → α → C) :
    let ps := productIndices xs xs
    sumOver ps (fun e => sumOver ps (fun f => G e.1 f.2*H f.1 e.2))=
      sumOver ps (fun e => G e.1 e.2)*sumOver ps (fun e => H e.1 e.2) := by
  dsimp only; simp only [sumPairs]
  simp only [←sumOverMulRight]
  have h (a b) : sumOver xs (fun c => sumOver xs (G a)*H c b)=sumOver xs (G a)*sumOver xs (fun c => H c b) :=
    (sumOverMulLeft _ _ _).symm
  simp only [h,←sumOverMulLeft,←sumOverMulRight]
  rw [sumOverSwap xs xs (fun b c => H c b)]
theorem elementHermitian {n : Nat} (x y : Basis n → ComplexScalar R) (p : Word n) : ComplexScalar.star (element x y p)=element y x p := by
  unfold element; rw [ComplexExterior.starSumOver]
  unfold pairs; simp only [sumPairs]; rw [sumOverSwap]
  apply sumOverCongr; intro a; apply sumOverCongr; intro b
  simp only [ComplexScalar.star_mul,ComplexScalar.star_star,ComplexPauliMoment.wordHermitian]; grind only
theorem elementFrame {n m : Nat} (A : Basis n → Fin m → ComplexScalar R) (p : Word n) (i j : Fin m) :
    element (fun x => A x i) (fun x => A x j) p=PhysicalOddLeakage.compression A p i j := by
  unfold element pairs; rw [sumPairs]; apply sumOverCongr; intro a
  change _=ComplexScalar.star (A a i)*sumOver (qubitIndices n) (fun b => wordEntry imaginaryUnit p a b*A b j)
  rw [sumOverMulLeft]; apply sumOverCongr; intro b
  change ComplexScalar.star (A a i)*A b j*wordEntry imaginaryUnit p a b=ComplexScalar.star (A a i)*(wordEntry imaginaryUnit p a b*A b j)
  grind only
theorem mixedResolution {n : Nat} (x y : Basis n → ComplexScalar R) (p : Word n) :
    sumOver (words n) (fun v => chi p v*element x x v*element y y v)=
      (2:ComplexScalar R)^n*(element x y p*element y x p) := by
  let P (q : Word n) := wordEntry (imaginaryUnit (R:=R)) q
  let ps := pairs n
  let cx (e : Pair n) := ComplexScalar.star (x e.1)*x e.2
  let cy (e : Pair n) := ComplexScalar.star (y e.1)*y e.2
  let g a b := ComplexScalar.star (x a)*y b*P p a b
  let h a b := ComplexScalar.star (y a)*x b*P p a b
  let d := (2:ComplexScalar R)^n
  have expand (v : Word n) : chi p v*element x x v*element y y v =
      sumOver ps (fun e => sumOver ps (fun f => cx e*cy f*(chi p v*P v e.1 e.2*P v f.1 f.2))) := by
    unfold element
    change (chi p v*sumOver ps (fun e => cx e*P v e.1 e.2))*sumOver ps (fun f => cy f*P v f.1 f.2)=_
    rw [sumOverMulLeft ps (fun e => cx e*P v e.1 e.2) (chi p v),sumOverMulRight]; apply sumOverCongr; intro e; rw [sumOverMulLeft]; apply sumOverCongr; intro f; grind only
  have ft (e f : Pair n) := signedResolution (imaginaryUnit (R:=R)) imaginaryUnit_sq p e.1 e.2 f.1 f.2
  change sumOver _ _=d*(sumOver ps (fun e => g e.1 e.2)*sumOver ps (fun e => h e.1 e.2))
  have cr := crossed (qubitIndices n) g h
  change sumOver ps (fun e => sumOver ps (fun f => g e.1 f.2*h f.1 e.2))=sumOver ps (fun e => g e.1 e.2)*sumOver ps (fun e => h e.1 e.2) at cr
  rw [sumOverCongr _ expand,cycle,←cr]
  change _=d*sumOver ps (fun e => sumOver ps (fun f => g e.1 f.2*h f.1 e.2))
  rw [sumOverMulLeft]; apply sumOverCongr; intro e; rw [sumOverMulLeft]; apply sumOverCongr; intro f
  rw [←sumOverMulLeft]; have k := ft e f
  change sumOver _ (fun v => chi p v*P v e.1 e.2*P v f.1 f.2)=d*P p e.1 f.2*P p f.1 e.2 at k
  rw [k]; dsimp only [cx,cy,g,h]; grind only
theorem transposeExpectation {n : Nat} (x : Basis n → ComplexScalar R) (p : Word n) :
    element (fun i => ComplexScalar.star (x i)) (fun i => ComplexScalar.star (x i)) p=wordSign p*element x x p := by
  unfold element pairs; simp only [sumPairs,ComplexScalar.star_star]
  rw [sumOverSwap,sumOverMulLeft]; apply sumOverCongr; intro a; rw [sumOverMulLeft]; apply sumOverCongr; intro b
  rw [wordEntryTranspose imaginaryUnit p a b]; grind only
theorem physicalAntiAmplitude {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) (i j : Fin 7) :
    element (fun a => ComplexScalar.star (A a j)) (fun a => A a i) p=pairAmplitude A p i j := by
  unfold element pairAmplitude pairs; simp only [sumPairs,ComplexScalar.star_star,PhysicalMixedFrame.dual]
  rw [sumOverSwap]; apply sumOverCongr; intro a; apply sumOverCongr; intro b; grind only
def expectation {n : Nat} (x : Basis n → ComplexScalar R) (p : Word n) := (element x x p).re
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem realExpect {n : Nat} (x : Basis n → ComplexScalar R) (p : Word n) : element x x p=ofReal (expectation x p) := by
  have h := congrArg ComplexScalar.im (elementHermitian x x p)
  rw [im_star] at h; apply ComplexScalar.ext
  · rfl
  · change (element x x p).im=0; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem reSum {a : Type} (xs : List a) (f : a → ComplexScalar R) : (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change (f a+sumOver xs f).re=_; rw [re_add,ih]; rfl
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem realChi {n : Nat} (p q : Word n) : (chi p q : ComplexScalar R)=ofReal (chi p q : R) := by
  unfold chi phase; cases anti p q <;> simp <;> apply ComplexScalar.ext <;> simp <;> grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem castSign {n : Nat} (p : Word n) : (wordSign p : ComplexScalar R)=ofReal (wordSign p : R) := by
  induction p with
  | empty => rfl
  | cons a p ih =>
    cases a <;> simp only [wordSign,axisSign,ih]
    all_goals apply ComplexScalar.ext <;> simp <;> grind only
theorem realResolution {n : Nat} (x y : Basis n → ComplexScalar R) (p : Word n) :
    sumOver (words n) (fun v => chi p v*expectation x v*expectation y v)=(2:R)^n*normSq (element x y p) := by
  have e := congrArg ComplexScalar.re (mixedResolution x y p)
  rw [reSum] at e
  have each (v : Word n) : ((chi p v:ComplexScalar R)*element x x v*element y y v).re=chi p v*expectation x v*expectation y v := by
    rw [realChi,realExpect x,realExpect y]
    simp only [re_mul,im_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]; grind only
  rw [sumOverCongr _ each] at e
  have eq (z : ComplexScalar R) : z*ComplexScalar.star z=ofReal (normSq z) := by rw [←ComplexScalar.star_mul_self]; grind only
  rw [←elementHermitian x y p,eq] at e
  change _=((ofReal (2:R))^n*ofReal (normSq (element x y p))).re at e
  rw [←PhysicalPairedReduction.realEmbeddingPow] at e; simp only [re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul] at e; grind only
theorem signedResolutionOfFrame {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (i j : Fin 7) (p : Word n) :
    sumOver (words n) (fun v => chi p v*wordSign v*expectation (fun a => A a i) v*expectation (fun a => A a j) v)=
      (2:R)^n*pairWeight A p i j := by
  let x a := A a i
  let y a := A a j
  have e := realResolution (fun a => ComplexScalar.star (y a)) x p
  have each (v : Word n) : chi p v*expectation (fun a => ComplexScalar.star (y a)) v*expectation x v=
      chi p v*wordSign v*expectation x v*expectation y v := by
    unfold expectation; rw [transposeExpectation,castSign]; simp only [re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul]; grind only
  rw [sumOverCongr _ each] at e
  change _=(2:R)^n*normSq (element (fun a => ComplexScalar.star (A a j)) (fun a => A a i) p) at e
  rw [physicalAntiAmplitude] at e; exact e
def fourier {n : Nat} (f : Word n → R) (p : Word n) := sumOver (words n) (fun v => chi p v*f v)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem oddIndicator {a : Type} (xs : List a) (flag : a → Bool) (f : a → R) :
    2*sumOver (xs.filter flag) f=sumOver xs f-sumOver xs (fun v => phase (flag v)*f v) := by
  induction xs with
  | nil => simp [sumOver]; grind only
  | cons q xs ih => rw [List.filter_cons]; cases e : flag q <;> simp [e,phase,sumOver] at ih ⊢ <;> grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem sqSum {a : Type} (xs : List a) (f : a → R) :
    (sumOver xs f)^2=sumOver xs (fun u => sumOver xs (fun v => f u*f v)) := by
  rw [Lean.Grind.Semiring.pow_two,sumOverMulRight]; apply sumOverCongr; intro u; exact sumOverMulLeft _ _ _
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem oddTwistedParseval {n : Nat} (F : Word n → R) :
    2*sumOver (MixedDefect.oddWords n) (fun p => (fourier (fun v => wordSign v*F v) p)^2)=
      (4:R)^n*sumOver (words n) (fun v => (F v)^2)-(2:R)^n*sumOver (words n) (fun v => F v*fourier F v) := by
  let ws := words n
  let G v := wordSign v*F v
  have gs (v : Word n) : (G v)^2=(F v)^2 := by have e := wordSignSquare (C:=R) v; unfold G; grind only
  have full := fourierParseval G
  change sumOver ws (fun p => (fourier G p)^2)=(4:R)^n*sumOver ws (fun p => (G p)^2) at full
  change 2*sumOver (ws.filter MixedDefect.oddWord) (fun p => (fourier G p)^2)=_
  rw [oddIndicator,full,sumOverCongr _ gs]
  congr 1
  have factor (p : Word n) : phase (MixedDefect.oddWord p)*(fourier G p)^2=
      sumOver ws (fun a => sumOver ws (fun b => (wordSign p : R)*chi p a*chi p b*(G a*G b))) := by
    rw [←MixedDefect.oddWordTransposeSign]; unfold fourier; rw [sqSum,sumOverMulLeft]
    apply sumOverCongr; intro a; rw [sumOverMulLeft]; apply sumOverCongr; intro b; grind only
  rw [sumOverCongr _ factor,sumOverSwap ws ws]; unfold fourier; rw [sumOverMulLeft]; apply sumOverCongr; intro a
  rw [sumOverSwap,sumOverMulLeft,sumOverMulLeft]; apply sumOverCongr; intro b
  rw [←sumOverMulRight]
  have e := MixedDefect.transposeGauss (C:=R) a b
  rw [e]; have sa := wordSignSquare (C:=R) a; have sb := wordSignSquare (C:=R) b
  dsimp only [G]; grind only
def firstThree {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (x : Basis n) (i : Fin 3) := A x (PhysicalOddLeakage.sublabel 2 i)
def localH {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) := PhysicalOddLeakage.compression (firstThree A) p
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem diag (A : Basis n → Fin m → ComplexScalar R) (i : Fin m) (v : Word n) :
    (PhysicalOddLeakage.compression A v i i).re=expectation (fun a => A a i) v := congrArg ComplexScalar.re (elementFrame A v i i).symm
theorem ordinaryTransforms {n : Nat} (A : Basis n → Fin 3 → ComplexScalar R) (p : Word n) :
    let H v := PhysicalOddLeakage.compression A v
    let d := (2:R)^n
    fourier (fun v => ThreeLegFourier.head (H v)*ThreeLegFourier.middle (H v)) p=d*ThreeLegFourier.crossWeight (H p) ∧
    fourier (fun v => (ThreeLegFourier.head (H v))^2) p=d*(ThreeLegFourier.head (H p))^2 ∧
    fourier (fun v => (ThreeLegFourier.middle (H v))^2) p=d*(2-ThreeLegFourier.middleLoss (H p)) := by
  let H := PhysicalOddLeakage.compression A
  let a (i : Fin 3) v := expectation (fun x => A x i) v
  let d := (2:R)^n
  have f (i j : Fin 3) : fourier (fun v => a i v*a j v) p=d*normSq (H p i j) := by
    have e := realResolution (fun x => A x i) (fun x => A x j) p
    rw [elementFrame] at e
    unfold fourier; exact (sumOverCongr _ (fun v => by dsimp only [a]; grind only)).trans e
  have add (u v : Word n → R) : fourier (fun i => u i+v i) p=fourier u p+fourier v p := by
    unfold fourier; simp only [Lean.Grind.Semiring.left_distrib,sumOverAdd]
  have row (i : Fin 3) (p : Word n) : (H p i i).re=a i p := diag A i p
  have q (v : Word n) : a 0 v*(a 1 v+a 2 v)=a 1 v*a 0 v+a 2 v*a 0 v := by grind only
  have sq (v : Word n) : (a 1 v+a 2 v)^2=a 1 v*a 1 v+a 1 v*a 2 v+(a 2 v*a 1 v+a 2 v*a 2 v) := by grind only
  have real : normSq (H p 0 0)=(a 0 p)^2 := by
    have c := realExpect (fun x => A x 0) p; rw [elementFrame] at c
    change H p 0 0=ofReal (a 0 p) at c; rw [c,normSq_ofReal]
  dsimp only
  change fourier (fun v => (H v 0 0).re*((H v 1 1).re+(H v 2 2).re)) p=d*ThreeLegFourier.crossWeight (H p) ∧
    fourier (fun v => (H v 0 0).re^2) p=d*(H p 0 0).re^2 ∧
    fourier (fun v => ((H v 1 1).re+(H v 2 2).re)^2) p=d*(2-ThreeLegFourier.middleLoss (H p))
  simp only [row,q,sq,add,f,ThreeLegFourier.crossWeight,ThreeLegFourier.middleLoss,Lean.Grind.Semiring.pow_two]
  have h := f 0 0; rw [real] at h; grind only
theorem twistedHead {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) :
    fourier (fun v => wordSign v*(ThreeLegFourier.head (localH A v)*ThreeLegFourier.middle (localH A v))) p=
      (2:R)^n*SixPointRounding.headWeight A p := by
  let a (i : Fin 7) v := expectation (fun x => A x i) v
  let H := localH A
  have f (v : Word n) : ThreeLegFourier.head (H v)=a 0 v ∧ ThreeLegFourier.middle (H v)=a 1 v+a 2 v := by
    have r (i : Fin 3) := diag (firstThree A) i v
    exact ⟨r 0,by change (PhysicalOddLeakage.compression (firstThree A) v 1 1).re+(PhysicalOddLeakage.compression (firstThree A) v 2 2).re=_; rw [r 1,r 2]; rfl⟩
  have s (i : Fin 7) := signedResolutionOfFrame A 0 i p
  let flag (i : Fin 7) v := (chi p v : R)*wordSign v*a 0 v*a i v
  have e (v : Word n) : chi p v*(wordSign v*(ThreeLegFourier.head (H v)*ThreeLegFourier.middle (H v)))=flag 1 v+flag 2 v := by
    rw [(f v).1,(f v).2]; dsimp only [flag]; grind only
  change sumOver (words n) _=_; rw [sumOverCongr _ e,sumOverAdd]
  change sumOver (words n) (flag 1)+sumOver (words n) (flag 2)=(2:R)^n*(pairWeight A p 0 1+pairWeight A p 0 2)
  have t (i : Fin 7) : sumOver (words n) (flag i)=(2:R)^n*pairWeight A p 0 i := s i
  rw [t,t]; grind only
end Order
end RankSeven.HeadPauliFourier
end
section
namespace RankSeven.PhysicalFourierDefect
open Lean.Grind Pauli ComplexScalar SymmetricDefect HeadPauliFourier ThreeLegFourier
open PhysicalPairedReduction (dagger)
open PhysicalCompressionEffect (OrthonormalFrame)
open WeightedProbeShift (physicalPayment)
open JointProbeGram (oddAverage)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
def diagonalDefect {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) :=
  half^n*sumOver (words n) (fun v => (middle (localH A v))^2*(1-(head (localH A v))^2))
def signedCross {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) :=
  half^n*sumOver (words n) (fun v => head (localH A v)*middle (localH A v)*crossWeight (localH A v))
def outsideDefect {n : Nat} [LE R] [DecidableRel ((·≤·) : R→ R→ Prop)] (half : R)
    (A : Basis n → Fin 7 → ComplexScalar R) :=
  half^n*sumOver (words n) (fun v => if 2*(head (localH A v))^2≤1 then localDefect (localH A v) else 0)
private theorem unitEntry (n : Nat) (i j : Basis n) :
    wordEntry (imaginaryUnit (R:=R)) (unitWord n) i j=SlaterUnionBound.ident i j := by
  unfold SlaterUnionBound.ident
  induction n with
  | zero => cases i; cases j; simp [unitWord,wordEntry]; grind only
  | succ n ih =>
    obtain ⟨a,i⟩ := i; obtain ⟨b,j⟩ := j
    cases a <;> cases b <;> by_cases h : i=j <;> simp [unitWord,wordEntry,entry,ih,h] <;> grind only
theorem topThreeOrth {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (orth : OrthonormalFrame A) :
    matMul (qubitIndices n) (dagger (firstThree A)) (firstThree A)=SlaterUnionBound.ident := by
  funext i j; change sumOver _ (fun x => ComplexScalar.star (A x (PhysicalOddLeakage.sublabel 2 i))*A x (PhysicalOddLeakage.sublabel 2 j))=_
  rw [orth]; unfold SlaterUnionBound.ident
  have eq : PhysicalOddLeakage.sublabel 2 i=PhysicalOddLeakage.sublabel 2 j ↔ i=j :=
    ⟨fun h => Fin.ext (congrArg (fun x : Fin 7 => x.val) h),fun e => e ▸ rfl⟩
  simp only [eq]
private theorem wordUnitCompressed {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (orth : OrthonormalFrame A) :
    localH A (unitWord n)=SlaterUnionBound.ident := by
  let xs := qubitIndices n
  let F := firstThree A
  have eq : matMul xs (wordEntry (imaginaryUnit (R:=R)) (unitWord n)) F=F := by
    funext i j
    change sumOver xs (fun l => wordEntry imaginaryUnit (unitWord n) i l*F l j)=F i j
    rw [←ExteriorPauliBase.sumOnIndex xs i (fun l => F l j) (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n i)]
    apply sumOverCongr; intro l; rw [unitEntry]; by_cases h : i=l <;> simp [SlaterUnionBound.ident,h] <;> grind only
  change matMul xs (dagger F) (matMul xs (wordEntry imaginaryUnit (unitWord n)) F)=_
  rw [eq]; exact topThreeOrth A orth
private theorem chiId {n : Nat} (p : Word n) : (chi (unitWord n) p:R)=1 := by
  induction p with
  | empty => rfl
  | cons a p ih => rw [unitWord,chiCons,ih]; simp [axisAnti,phase]; grind only
private theorem chiZero {n : Nat} (f : Word n→ R) : fourier f (unitWord n)=sumOver (words n) f := by
  unfold HeadPauliFourier.fourier; simp only [chiId,Lean.Grind.Semiring.one_mul]
private theorem symmetricFourier {n : Nat} (f g : Word n → R) :
    sumOver (words n) (fun a => f a*fourier g a)=sumOver (words n) (fun b => g b*fourier f b) := by
  unfold HeadPauliFourier.fourier; simp only [sumOverMulLeft]; rw [sumOverSwap]; apply sumOverCongr; intro b; apply sumOverCongr; intro a
  rw [chiSymm a b]; grind only
private theorem powerSquare (n : Nat) : (4:R)^n=((2:R)^n)^2 := by
  induction n with
  | zero => simp [Lean.Grind.Semiring.pow_zero]; grind only
  | succ n ih => simp only [Lean.Grind.Semiring.pow_succ,ih]; grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem totalMoments {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (orth : OrthonormalFrame A) :
    sumOver (words n) (fun v => (head (localH A v))^2)=(2:R)^n ∧
    sumOver (words n) (fun v => (middle (localH A v))^2)=2*(2:R)^n := by
  have o := (ordinaryTransforms (firstThree A) (unitWord n)).2
  change fourier (fun v => (head (localH A v))^2) (unitWord n)=(2:R)^n*(head (localH A (unitWord n)))^2 ∧
    fourier (fun v => (middle (localH A v))^2) (unitWord n)=(2:R)^n*(2-middleLoss (localH A (unitWord n))) at o
  rw [wordUnitCompressed A orth,chiZero,chiZero] at o
  simp +decide only [head,middleLoss,SlaterUnionBound.ident,ite_true,ite_false,re_one,normSq_zero,normSq_one] at o
  unfold head; grind only
theorem fourthBalance {n : Nat} (half : R) (h2 : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R) :
    let H := localH A
    sumOver (words n) (fun v => (head (H v))^2*(2-middleLoss (H v)))=
      sumOver (words n) (fun v => (head (H v))^2*(middle (H v))^2) := by
  let H := localH A
  let r v := (head (H v))^2
  let u v := (middle (H v))^2
  let d := (2:R)^n
  let di := half^n
  have t (v : Word n) := (ordinaryTransforms (firstThree A) v).2
  change ∀v,fourier r v=d*r v ∧ fourier u v=d*(2-middleLoss (H v)) at t
  have e := symmetricFourier r u
  have a (v : Word n) : r v*fourier u v=d*(r v*(2-middleLoss (H v))) := by rw [(t v).2]; grind only
  have b (v : Word n) : u v*fourier r v=d*(r v*u v) := by rw [(t v).1]; grind only
  rw [sumOverCongr _ a,sumOverCongr _ b,←sumOverMulLeft,←sumOverMulLeft] at e
  have inv : d*di=1 := SectorDefectAccounting.dimensionInverse half h2 n
  have q := congrArg (fun z => di*z) e
  change sumOver _ (fun v => r v*(2-middleLoss (H v)))=sumOver _ (fun v => r v*u v)
  grind only
theorem localDefectSum {n : Nat} (half : R) (h2 : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R) (orth : OrthonormalFrame A) :
    half^n*sumOver (words n) (fun v => localDefect (localH A v))=2*diagonalDefect half A := by
  let H := localH A
  let ws := words n
  let r v := (head (H v))^2
  let u v := (middle (H v))^2
  let d := (2:R)^n
  have total := totalMoments A orth
  change sumOver ws r=d ∧ sumOver ws u=2*d at total
  have fourth := fourthBalance half h2 A
  change sumOver ws (fun v => r v*(2-middleLoss (H v)))=sumOver ws (fun v => r v*u v) at fourth
  have sub (v : Word n) : r v*(2-middleLoss (H v))=2*r v-r v*middleLoss (H v) := by grind only
  rw [sumOverCongr _ sub,Compression.sumOverSub,←sumOverMulLeft,total.1] at fourth
  have ds (v : Word n) : u v*(1-r v)=u v-r v*u v := by grind only
  change half^n*sumOver ws (fun v => u v*(1-r v)+r v*middleLoss (H v))=2*(half^n*sumOver ws (fun v => u v*(1-r v)))
  rw [sumOverAdd,sumOverCongr _ ds,Compression.sumOverSub,total.2]; grind only
theorem oddSquares {n : Nat} (half : R) (h2 : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R) :
    let H := localH A
    let F v := head (H v)*middle (H v)
    2*sumOver (MixedDefect.oddWords n) (fun p => (SixPointRounding.headWeight A p)^2)=
      sumOver (words n) (fun v => (F v)^2)-sumOver (words n) (fun v => F v*crossWeight (H v)) := by
  let H := localH A
  let F v := head (H v)*middle (H v)
  let P := SixPointRounding.headWeight A
  let b v := crossWeight (H v)
  let d := (2:R)^n
  let ws := words n
  let odd := MixedDefect.oddWords n
  have p (v : Word n) : fourier (fun i => wordSign i*F i) v=d*P v := twistedHead A v
  have q (v : Word n) : fourier F v=d*b v := (ordinaryTransforms (firstThree A) v).1
  have s := oddTwistedParseval F
  simp only [p,q,powerSquare] at s
  have pt (v : Word n) : (d*P v)^2=d^2*(P v)^2 := by grind only
  have qt (v : Word n) : F v*(d*b v)=d*(F v*b v) := by grind only
  rw [sumOverCongr _ pt,sumOverCongr _ qt,←sumOverMulLeft,←sumOverMulLeft] at s
  have inv : d*half^n=1 := SectorDefectAccounting.dimensionInverse half h2 n
  have e := congrArg (fun z => (half^n)^2*z) s
  change 2*sumOver odd (fun v => (P v)^2)=sumOver ws (fun v => (F v)^2)-sumOver ws (fun v => F v*b v)
  grind only
theorem physicalFourierIdentity (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R)
    (mu : Fin 7 → R) (orth : OrthonormalFrame A) :
    (physicalPayment half h2 k A mu).kappa=diagonalDefect half A+signedCross half A := by
  let n := k+3
  let H := localH A
  let r v := head (H v)
  let u v := middle (H v)
  let b v := crossWeight (H v)
  let F v := r v*u v
  let P := SixPointRounding.headWeight A
  let odd := MixedDefect.oddWords n
  let ws := words n
  let di := half^n
  let d := (2:R)^n
  have pq := JointProbeGram.pairWeightAverage half h2 A orth 0 1 (by decide)
  have pr := JointProbeGram.pairWeightAverage half h2 A orth 0 2 (by decide)
  have total : 2*di*sumOver odd P=2 := by
    change 2*di*sumOver odd (fun p => JointProbePayment.pairWeight A p 0 1+JointProbePayment.pairWeight A p 0 2)=2
    rw [sumOverAdd]
    change 2*di*sumOver odd (fun p => JointProbePayment.pairWeight A p 0 1)=1 at pq
    change 2*di*sumOver odd (fun p => JointProbePayment.pairWeight A p 0 2)=1 at pr
    grind only
  have squares := oddSquares half h2 A
  change 2*sumOver odd (fun p => (P p)^2)=sumOver ws (fun v => (F v)^2)-sumOver ws (fun v => F v*b v) at squares
  have us := (totalMoments A orth).2
  change sumOver ws (fun v => (u v)^2)=2*d at us
  have sub (v : Word n) : (u v)^2*(1-(r v)^2)=(u v)^2-(F v)^2 := by unfold F; grind only
  have pp (v : Word n) : P v*(1-P v)=P v-(P v)^2 := by grind only
  change 2*di*sumOver odd (fun p => P p*(1-P p))=di*sumOver ws (fun v => (u v)^2*(1-(r v)^2))+di*sumOver ws (fun v => F v*b v)
  rw [sumOverCongr _ pp,sumOverCongr _ sub,Compression.sumOverSub,Compression.sumOverSub,us]
  have inv : d*di=1 := SectorDefectAccounting.dimensionInverse half h2 n
  have e := congrArg (fun z => di*z) squares; grind only
private theorem sumLe (xs : List α) (f g : α → R) (h : ∀ i,f i≤ g i) : sumOver xs f≤ sumOver xs g := by
  have s := Compression.sumOverNonnegative xs (fun i => g i-f i) (fun i _ => by have := h i; grind only)
  rw [Compression.sumOverSub] at s; grind only
private theorem halfNonnegative (half : R) (h2 : 2*half=1) (n : Nat) : 0≤ half^n := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_le_one
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by grind only)
variable [DecidableRel ((·≤·) : R→ R→ Prop)]
def outsideMass {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) :=
  half^n*sumOver (words n) (fun v => if 2*(head (localH A v))^2≤1 then (middle (localH A v))^2 else 0)
theorem physicalFourierBounds (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R)
    (mu : Fin 7 → R) (orth : OrthonormalFrame A) :
    let K := (physicalPayment half h2 k A mu).kappa
    let D := diagonalDefect half A
    0≤ D ∧ D≤5*K ∧ 6*D+outsideDefect half A≤30*K := by
  let n := k+3
  let H := localH A
  let K := (physicalPayment half h2 k A mu).kappa
  let D := diagonalDefect half A
  let C := signedCross half A
  let O := outsideDefect half A
  let di := half^n
  let w v := localDefect (H v)
  let t v := head (H v)*middle (H v)*crossWeight (H v)
  let sel v := 2*(head (H v))^2≤1
  let ws := words n
  have points (v : Word n) := physicalLocalPrices (firstThree A) (topThreeOrth A orth) v
  change ∀ v,0≤ w v ∧ -4*w v≤10*t v ∧ (sel v → -11*w v≤30*t v) at points
  have raw (v : Word n) : -12*w v+(if sel v then w v else 0)≤30*t v := by
    have h := points v; by_cases p : sel v
    · rw [if_pos p]; have q := h.2.2 p; grind only
    · rw [if_neg p]; grind only
  have s := sumLe ws _ _ raw
  rw [sumOverAdd,←sumOverMulLeft,←sumOverMulLeft] at s
  have s0 := sumLe ws _ _ (fun i => (points i).2.1)
  rw [←sumOverMulLeft,←sumOverMulLeft] at s0
  have dn : 0≤ di := halfNonnegative half h2 n
  have z := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left s dn
  have z0 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left s0 dn
  have id : K=D+C := physicalFourierIdentity half h2 k A mu orth
  have comb : di*sumOver ws w=2*D := localDefectSum half h2 A orth
  have nn := Lean.Grind.OrderedRing.mul_nonneg dn (Compression.sumOverNonnegative ws w (fun i _ => (points i).1))
  change 0≤ D ∧ D≤5*K ∧ 6*D+O≤30*K
  have oe : O=di*sumOver ws (fun v => if sel v then w v else 0) := rfl
  have ce : C=di*sumOver ws t := rfl
  grind only
omit [DecidableRel ((·≤·) : R→ R→ Prop)] in
private theorem lossPos {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (orth : OrthonormalFrame A) (p : Word n) :
    0≤1-(head (localH A p))^2 ∧ 0≤ middleLoss (localH A p) := by
  let H := localH A p
  have orth3 := topThreeOrth A orth
  have gn := PhysicalOddLeakage.compressionComplement (firstThree A) p orth3
  have c (i : Fin 3) := ThreeLegFourier.columnContraction H gn i
  have L : List.finRange 3=[0,1,2] := by decide
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  simp only [L,sumOver,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons] at c0 c1 c2
  have n (i j : Fin 3) : 0≤ normSq (H i j) := normSq_nonnegative _
  have := n 0 1; have := n 0 2; have := n 1 0; have := n 2 0
  have sq : (head H)^2≤ normSq (H 0 0) := by unfold head normSq; have := squareNonnegative (H 0 0).im; grind only
  change 0≤1-(head H)^2 ∧ 0≤2-(normSq (H 1 1)+normSq (H 1 2)+normSq (H 2 1)+normSq (H 2 2))
  grind only
theorem weakMassLocalization (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R)
    (mu : Fin 7 → R) (orth : OrthonormalFrame A) :
    let D := diagonalDefect half A
    let mass := outsideMass half A
    mass≤2*D ∧ mass≤2*outsideDefect half A ∧ 7*mass≤60*(physicalPayment half h2 k A mu).kappa := by
  let n := k+3
  let H := localH A
  let D := diagonalDefect half A
  let O := outsideDefect half A
  let M := outsideMass half A
  let K := (physicalPayment half h2 k A mu).kappa
  let w v := (middle (H v))^2*(1-(head (H v))^2)
  let u v := (middle (H v))^2
  let f v := 2*(head (H v))^2≤1
  let ws := words n
  let di := half^n
  have e (v : Word n) : 0≤ w v ∧ w v≤ localDefect (H v) ∧ (f v → u v≤2*w v) := by
    have r := lossPos A orth v
    have a := squareNonnegative (middle (H v)); have b := squareNonnegative (head (H v))
    have pos := Lean.Grind.OrderedRing.mul_nonneg a r.1
    have ext := Lean.Grind.OrderedRing.mul_nonneg b r.2
    change 0≤ w v ∧ w v≤ w v+(head (H v))^2*middleLoss (H v) ∧ _
    refine ⟨pos,by grind only,?_⟩
    intro z; change 2*(head (H v))^2≤1 at z
    have t := Lean.Grind.OrderedRing.mul_nonneg a (show 0≤1-2*(head (H v))^2 by grind only)
    dsimp only [u,w]; grind only
  have a := sumLe ws (fun v => if f v then u v else 0) (fun v => 2*w v) (fun v => by
    have h := e v; split <;> grind only)
  have b := sumLe ws (fun v => if f v then u v else 0) (fun v => 2*(if f v then localDefect (H v) else 0)) (fun v => by
    have h := e v; by_cases p : f v <;> simp only [p,ite_true,ite_false] <;> grind only)
  rw [←sumOverMulLeft] at a b
  have pos : 0≤ di := halfNonnegative half h2 n
  have a' := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left a pos
  have b' := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left b pos
  have bounds := (physicalFourierBounds half h2 k A mu orth).2.2
  change 6*D+O≤30*K at bounds
  have me : M=di*sumOver ws (fun v => if f v then u v else 0) := rfl
  have de : D=di*sumOver ws w := rfl
  have oe : O=di*sumOver ws (fun v => if f v then localDefect (H v) else 0) := rfl
  change M≤2*D ∧ M≤2*O ∧ 7*M≤60*K; grind only
omit [DecidableRel ((·≤·) : R→ R→ Prop)] in
theorem heavyCommute {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (orth : OrthonormalFrame A) (p q : Word n)
    (hp : 1<2*(head (localH A p))^2) (hq : 1<2*(head (localH A q))^2) : anti p q=false := by
  have eq (a : Word n) : OddCutReserve.cutLeak A 0 a=1-(head (localH A a))^2 := by
    rw [←PhysicalOddLeakage.traceLossEqCut]
    let F := PhysicalOddLeakage.restrictFrame A 0
    let H := PhysicalOddLeakage.compression F a
    have L : List.finRange 1=[0] := by decide
    change (trace (List.finRange 1) (fun i j => SlaterUnionBound.ident i j-matMul (List.finRange 1) (dagger H) H i j)).re=_
    simp only [trace,matMul,L,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SlaterUnionBound.ident,ite_true,Lean.Grind.Semiring.add_zero,
      re_sub,re_one,dagger]
    have real := congrArg ComplexScalar.im (congrFun (congrFun (PhysicalOddLeakage.compressionHerm F a) 0) 0)
    change (ComplexScalar.star (H 0 0)).im=(H 0 0).im at real; rw [im_star] at real
    have zero : (H 0 0).im=0 := by grind only
    change 1-(ComplexScalar.star (H 0 0)*H 0 0).re=1-(H 0 0).re^2
    rw [re_star_mul_self]; unfold normSq
    rw [zero]; grind only
  cases h : anti p q with
  | false => rfl
  | true =>
    have l := OddCutReserve.firstPairLeakage A orth p q h
    rw [eq,eq] at l; grind only
end Order
end RankSeven.PhysicalFourierDefect
end
section
namespace RankSeven.HeavyPauliGroup
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeadPauliFourier ThreeLegFourier PhysicalFourierDefect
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
theorem physicalFamily (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R)
    (mu : Fin 7 → R) (orth : OrthonormalFrame A) :
    ∃ G : MaximalFamily (k+3),
      (∀ p,1<2*(head (localH A p))^2 → p∈G.labels) ∧
      7*(half^(k+3)*sumOver (words (k+3)) (fun p => if p∈G.labels then 0 else (middle (localH A p))^2))≤
        60*(WeightedProbeShift.physicalPayment half h2 k A mu).kappa := by
  classical
  let n := k+3
  let seed := (words n).filter (fun p => decide (1<2*(head (localH A p))^2))
  have mem (p : Word n) : p∈seed ↔ 1<2*(head (localH A p))^2 := by
    simp [seed,AntiPairIncidence.wordsComplete]
  have nd : seed.Nodup := (MixedDefect.allWordsNodup n).filter _
  obtain ⟨G,inc⟩ := maximalExtension seed nd (fun p hp q hq => heavyCommute A orth p q ((mem p).mp hp) ((mem q).mp hq))
  have inside (p : Word n) (h : 1<2*(head (localH A p))^2) : p∈G.labels := inc ((mem p).mpr h)
  refine ⟨G,inside,?_⟩
  let f p := if p∈G.labels then 0 else (middle (localH A p))^2
  let g p := if 2*(head (localH A p))^2≤1 then (middle (localH A p))^2 else 0
  have bound (p : Word n) : f p≤ g p := by
    have sq := squareNonnegative (middle (localH A p))
    by_cases hp : p∈G.labels
    · unfold f g; simp only [hp,ite_true]; split <;> grind only
    · have small : 2*(head (localH A p))^2≤1 := by apply Classical.byContradiction; intro no; exact hp (inside p (by grind only))
      simp [f,g,hp,small]
  have le := Compression.sumOverNonnegative (words n) (fun i => g i-f i) (fun i _ => by have := bound i; grind only)
  rw [Compression.sumOverSub] at le
  have pos (m : Nat) : 0≤ half^m := by
    induction m with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_le_one
    | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by grind only)
  have up := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (show sumOver (words n) f≤ sumOver (words n) g by grind only) (pos n)
  have hm := (weakMassLocalization half h2 k A mu orth).2.2
  change 7*(half^n*sumOver (words n) g)≤_ at hm
  change 7*(half^n*sumOver (words n) f)≤_
  grind only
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
open HeadPauliFourier (expectation element firstThree localH)
open PhysicalPairedReduction (dagger)
open PhysicalCompressionEffect (OrthonormalFrame)
open PauliPairContraction (normSum image)
variable {R : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
def pop {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (a : Word n) (x : Basis n→ ComplexScalar R) :=
  energy (qubitIndices n) (block half L a) x
def middlePop {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (a : Word n)
    (A : Basis n→ Fin 7→ ComplexScalar R) :=
  pop half L a (fun t => A t 1)+pop half L a (fun t => A t 2)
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
theorem populationBessel {n m : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (a : Word n)
    (A : Basis n→ Fin m→ ComplexScalar R) (orth : ∀ i j,sumOver (qubitIndices n) (fun x => ComplexScalar.star (A x i)*A x j)=if i=j then 1 else 0) :
    sumOver (List.finRange m) (fun j => pop half L a (fun x => A x j))≤1 := by
  let xs := qubitIndices n
  let B := block half L a
  let fs := List.finRange m
  have gram : matMul xs (dagger B) B=B := blockIsometry half h2 L a
  have herm (i j : Basis n) : ComplexScalar.star (B i j)=B j i := congrFun (congrFun (blockHerm (R:=R) half L a) j) i
  have pr (j : Fin m) : pop half L a (fun x => A x j)=sumOver xs (fun i => normSq (sumOver xs (fun t => B i t*A t j))) := by
    change energy xs B _=_
    conv => lhs; rw [←gram,SlaterUnionBound.energyGram]
    rfl
  have row (i : Basis n) :
      sumOver fs (fun j => normSq (sumOver xs (fun t => B i t*A t j)))≤ sumOver xs (fun t => normSq (B t i)) := by
    have bb := PhysicalCutCapacities.frameBessel fs xs (List.nodup_finRange m) (fun j => List.mem_finRange j) A orth (fun t => B t i)
    have e (j : Fin m) : ComplexScalar.star (sumOver xs (fun t => ComplexScalar.star (A t j)*B t i))=sumOver xs (fun t => B i t*A t j) := by
      rw [ComplexExterior.starSumOver]; simp only [ComplexScalar.star_mul,ComplexScalar.star_star,herm]; apply sumOverCongr; intro t; grind only
    simp only [←e,normSq_star]; exact bb
  have col (i : Basis n) : sumOver xs (fun t => normSq (B t i))=(B i i).re := by
    have e := congrArg ComplexScalar.re (congrFun (congrFun gram i) i)
    change (sumOver xs (fun t => ComplexScalar.star (B t i)*B t i)).re=_ at e; simpa only [reSum,re_star_mul_self] using e
  rw [sumOverCongr _ pr,sumOverSwap]
  have b := Compression.sumOverNonnegative xs
    (fun i => sumOver xs (fun t => normSq (B t i))-sumOver fs (fun j => normSq (sumOver xs (fun t => B i t*A t j))))
    (fun i _ => by have := row i; grind only)
  rw [Compression.sumOverSub,sumOverCongr _ col,←reSum] at b
  have tr := blockTrace half h2 L a
  change sumOver xs (fun t => B t t)=1 at tr; rw [tr,re_one] at b; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem unitColumn {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (j : Fin 7) :
    normSum (qubitIndices n) (fun x => A x j)=1 := by
  have e := congrArg ComplexScalar.re (orth j j); simp only [ite_true,re_one,reSum,re_star_mul_self] at e; exact e
theorem middleTotal {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) : sumOver T.reps (fun a => middlePop half L a A)=2 := by
  unfold middlePop; rw [sumOverAdd,popTotal half h2 L T,popTotal half h2 L T,unitColumn A orth,unitColumn A orth]; grind only
theorem middleBounds {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (a : Word n)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) : 0≤ middlePop half L a A ∧
      pop half L a (fun t => A t 0)+middlePop half L a A≤1 := by
  have fr (i j : Fin 3) := congrFun (congrFun (PhysicalFourierDefect.topThreeOrth A orth) i) j
  have b := populationBessel half h2 L a (firstThree A) fr
  have l : List.finRange 3=[0,1,2] := by decide
  rw [l] at b
  let v (j : Fin 7) := pop half L a (fun t => A t j)
  change v 0+(v 1+(v 2+0))≤1 at b
  have one : 0≤ v 1 := popNonnegative half h2 L a _
  have two : 0≤ v 2 := popNonnegative half h2 L a _
  change 0≤ v 1+v 2 ∧ v 0+(v 1+v 2)≤1; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem middleFourier {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (a : Word n)
    (A : Basis n→ Fin 7→ ComplexScalar R) :
    middlePop half L a A=half^n*sumOver G.labels (fun g => chi a g*(phase (L.sign g)*ThreeLegFourier.middle (localH A g))) := by
  unfold middlePop; rw [popFourier,popFourier]
  let v (j : Fin 7) g := expectation (fun t => A t j) g
  have e (g : Word n) (i : Fin 3) := congrArg ComplexScalar.re (HeadPauliFourier.elementFrame (firstThree A) g i i)
  have m (g : Word n) : ThreeLegFourier.middle (localH A g)=v 1 g+v 2 g := by
    have one : (localH A g 1 1).re=v 1 g := (e g 1).symm
    have two : (localH A g 2 2).re=v 2 g := (e g 2).symm
    exact congrArg (fun z => z+_) one |>.trans (congrArg (fun z => _+z) two)
  rw [←Lean.Grind.Semiring.left_distrib,←sumOverAdd]; congr 1; apply sumOverCongr; intro g; rw [m]; dsimp only [v]; grind only
theorem middleParseval {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (A : Basis n→ Fin 7→ ComplexScalar R) :
    sumOver T.reps (fun a => (middlePop half L a A)^2)=
    half^n*sumOver G.labels (fun g => (ThreeLegFourier.middle (localH A g))^2) := by
  simp only [middleFourier]; rw [parseval half h2 T]
  congr 1; apply sumOverCongr; intro g; cases L.sign g <;> simp [phase] <;> grind only
private theorem maxOn {α : Type} (xs : List α) (f : α→ R) (h : xs≠[]) : ∃x∈xs,∀y∈xs,f y≤ f x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs=[]
    · subst xs; exact ⟨x,List.mem_cons_self,by simp⟩
    · obtain ⟨y,hy,large⟩ := ih empty
      by_cases le : f y≤ f x
      · refine ⟨x,List.mem_cons_self,?_⟩; intro z hz
        cases List.mem_cons.mp hz with
        | inl e => rw [e]; exact Std.le_refl _
        | inr e => exact Std.le_trans (large z e) le
      · refine ⟨y,List.mem_cons_of_mem x hy,?_⟩; intro z hz
        cases List.mem_cons.mp hz with
        | inl e => rw [e]; grind only
        | inr e => exact large z e
theorem topPair {α : Type} (xs : List α) (nd : xs.Nodup) (f : α→ R) (bounds : ∀i∈xs,0≤ f i ∧ f i≤1)
    (total : sumOver xs f=2) : ∃a∈xs,∃b∈xs,a≠b ∧ sumOver xs (fun i => (f i)^2)≤ f a+f b := by
  classical
  have xn : xs≠[] := by intro eq; rw [eq] at total; change (0:R)=2 at total; grind only
  obtain ⟨a,ha,hmax⟩ := maxOn xs f xn
  let rest := xs.filter (fun i => decide (i≠a))
  have rem (i : α) : i∈rest ↔ i∈xs ∧ i≠a := by simp [rest]
  have rn : rest≠[] := by
    intro empty
    have onlyA (i : α) (hi : i∈xs) : i=a := by
      apply Classical.byContradiction; intro ne
      have bad := (rem i).mpr ⟨hi,ne⟩; rw [empty] at bad; contradiction
    have e (i : α) (hi : i∈xs) : f i=if a=i then f i else 0 := by rw [onlyA i hi]; simp
    rw [AnticommutingDefect.sumCongrMem xs _ _ e,ExteriorPauliBase.sumOnIndex xs a f nd ha] at total
    have h := (bounds a ha).2; grind only
  obtain ⟨b,hb,second⟩ := maxOn rest f rn
  obtain ⟨hb0,ne⟩ := (rem b).mp hb
  refine ⟨a,ha,b,hb0,Ne.symm ne,?_⟩
  let extra i := if a=i then (f a)^2-f b*f a else 0
  have elt (i : α) (hi : i∈xs) : (f i)^2≤ f b*f i+extra i := by
    by_cases eq : a=i
    · subst i; simp only [extra,ite_true]; grind only
    · have h := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (second i ((rem i).mpr ⟨hi,Ne.symm eq⟩)) (bounds i hi).1
      simp only [extra,eq,ite_false]; grind only
  have e := Compression.sumOverNonnegative xs (fun i => (f b*f i+extra i)-(f i)^2) (fun i hi => by have := elt i hi; grind only)
  have ex : sumOver xs extra=(f a)^2-f b*f a :=
    ExteriorPauliBase.sumOnIndex xs a (fun _ => (f a)^2-f b*f a) nd ha
  rw [Compression.sumOverSub,sumOverAdd,←sumOverMulLeft,total,ex] at e
  have g := Lean.Grind.OrderedRing.mul_nonneg (show 0≤1-f a by have := (bounds a ha).2; grind only)
    (show 0≤ f a-f b by have := hmax b hb0; grind only)
  grind only
theorem twoLineLocalization {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) :
    ∃a∈T.reps,∃b∈T.reps,a≠b ∧
      2-middlePop half L a A-middlePop half L b A≤
        half^n*sumOver (words n) (fun g => if g∈G.labels then 0 else (ThreeLegFourier.middle (localH A g))^2) := by
  let m a := middlePop half L a A
  let u g := (ThreeLegFourier.middle (localH A g))^2
  have bds (a : Word n) : 0≤ m a ∧ m a≤1 := by
    have e := middleBounds half h2 L a A orth; have p := popNonnegative half h2 L a (fun t => A t 0)
    change 0≤ m a ∧ pop half L a (fun t => A t 0)+m a≤1 at e
    grind only
  obtain ⟨a,ha,b,hb,ne,cap⟩ := topPair T.reps T.nodup m (fun i _ => bds i) (middleTotal half h2 L T A orth)
  refine ⟨a,ha,b,hb,ne,?_⟩
  have par := middleParseval half h2 L T A
  have tot := (PhysicalFourierDefect.totalMoments A orth).2
  have split (g : Word n) : u g=(if g∈G.labels then u g else 0)+(if g∈G.labels then 0 else u g) := by
    by_cases e : g∈G.labels <;> simp [e] <;> grind only
  change sumOver (words n) u=2*(2:R)^n at tot
  rw [sumOverCongr _ split,sumOverAdd,sumMembership G u] at tot
  change sumOver T.reps (fun a => (m a)^2)=half^n*sumOver G.labels u at par
  have inv := SectorDefectAccounting.dimensionInverse half h2 n
  have eq := congrArg (fun t : R => half^n*t) tot
  change 2-m a-m b≤ half^n*sumOver (words n) (fun g => if g∈G.labels then 0 else u g)
  grind only
end Order
end RankSeven.StabilizerPopulationRounding
end
section
namespace RankSeven.StabilizerPairedCharacters
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform StabilizerPopulationRounding
open PhysicalCompressionEffect (OrthonormalFrame)
open HeadPauliFourier (localH)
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
theorem pairedSquare {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G)
    (t : Word n) (f : Word n→ R) :
    sumOver T.reps (fun a => transform half G f a*(transform half G f a+transform half G f (representative T (wordAdd a t))))=
      2*half^n*sumOver G.labels (fun g => if anti t g then 0 else (f g)^2) := by
  let u g := chi t g*f g
  let F := transform half G f
  let U := transform half G u
  have entry (a : Word n) : F a*(F a+transform half G f (representative T (wordAdd a t)))=(F a)^2+F a*U a := by
    rw [shifted half T]; change F a*(F a+U a)=(F a)^2+F a*U a; grind only
  change sumOver T.reps (fun a => F a*(F a+transform half G f (representative T (wordAdd a t))))=_
  rw [sumOverCongr _ entry,sumOverAdd]
  have p : sumOver T.reps (fun a => (F a)^2)=half^n*sumOver G.labels (fun g => (f g)^2) := parseval half h2 T f
  have q : sumOver T.reps (fun a => F a*U a)=half^n*sumOver G.labels (fun g => f g*u g) := transformProduct half h2 T f u
  rw [p,q,←Lean.Grind.Semiring.left_distrib,←sumOverAdd]
  have e (g : Word n) : (f g)^2+f g*u g=2*(if anti t g then 0 else (f g)^2) := by
    cases h : anti t g <;> simp [u,chi,phase,h] <;> grind only
  rw [sumOverCongr _ e,←sumOverMulLeft]; grind only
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
theorem coarseErrors (kappa D e f delta : R) (small : 17*kappa≤1) (fn : 0≤ f)
    (off : 12*D+e≤60*kappa) (regions : e+4*(1-e)^2*f≤2*D) (angle : 2*delta≤3*(e+2*f)) :
    5*(e+2*f)<3 ∧ 411*delta<378 := by
  have m := Lean.Grind.OrderedRing.mul_nonneg (squareNonnegative (1-e)) fn
  have pos : 0≤108-60*e := by grind only
  have cubic := Lean.Grind.OrderedRing.mul_nonneg (squareNonnegative (5*e-2)) pos
  have eq : (5*e-2)^2*(108-60*e)=
      125*(7*e-12*(1-e)^2*e)+900*(1-e)^2+25*e-468 := by grind only
  rw [eq] at cubic
  have cap : 5*(e+2*f)<3 := by
    apply Classical.byContradiction; intro no
    have excess := Lean.Grind.OrderedRing.mul_nonneg (squareNonnegative (1-e)) (show 0≤5*(e+2*f)-3 by grind only)
    grind only
  exact ⟨cap,by grind only⟩
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem headFourier {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (A : Basis n→ Fin 7→ ComplexScalar R)
    (a : Word n) : pop half L a (fun i => A i 0)=transform half G (fun g => phase (L.sign g)*ThreeLegFourier.head (localH A g)) a := by
  rw [popFourier]; unfold transform; congr 1; apply sumOverCongr; intro g
  have e := congrArg ComplexScalar.re (HeadPauliFourier.elementFrame (HeadPauliFourier.firstThree A) g 0 0)
  change HeadPauliFourier.expectation (fun i => A i 0) g=ThreeLegFourier.head (localH A g) at e; rw [e]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem columnNorm {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (i : Fin 7) :
    PauliPairContraction.normSum (qubitIndices n) (fun x => A x i)=1 := by
  have eq := congrArg ComplexScalar.re (orth i i)
  have reSum {α : Type} (xs : List α) (f : α→ ComplexScalar R) : (sumOver xs f).re=sumOver xs (fun a => (f a).re) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => change (f a+sumOver xs f).re=_; rw [re_add,ih]; rfl
  unfold PauliPairContraction.normSum; simpa only [reSum,ite_true,re_one,re_star_mul_self] using eq
def headPop {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (A : Basis n→ Fin 7→ ComplexScalar R) (a : Word n) :=
  pop half L a (fun i => A i 0)
noncomputable def pairedHead {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (T : Transversal G) (A : Basis n→ Fin 7→ ComplexScalar R)
    (t a : Word n) := headPop half L A a+headPop half L A (representative T (wordAdd a t))
private theorem maxOn {α : Type} (xs : List α) (f : α→ R) (h : xs≠[]) : ∃x∈xs,∀y∈xs,f y≤ f x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs=[]
    · subst xs; exact ⟨x,List.mem_cons_self,by simp⟩
    · obtain ⟨y,hy,large⟩ := ih empty
      by_cases le : f y≤ f x
      · refine ⟨x,List.mem_cons_self,?_⟩; intro z hz
        cases List.mem_cons.mp hz with
        | inl e => rw [e]; exact Std.le_refl _
        | inr e => exact Std.le_trans (large z e) le
      · refine ⟨y,List.mem_cons_of_mem x hy,?_⟩; intro z hz
        cases List.mem_cons.mp hz with
        | inl e => rw [e]; grind only
        | inr e => exact large z e
private theorem sumLe {α : Type} (xs : List α) (f h : α→ R) (e : ∀i∈xs,f i≤ h i) : sumOver xs f≤ sumOver xs h := by
  have q := Compression.sumOverNonnegative xs (fun i => h i-f i) (fun i hi => by have := e i hi; grind only)
  rw [Compression.sumOverSub] at q; grind only
theorem firstCharacterRegion {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (t : Word n) (ht : t∉G.labels) :
    ∃c∈T.reps,(∀a∈T.reps,pairedHead half L T A t a≤ pairedHead half L T A t c) ∧
      1-pairedHead half L T A t c≤2*half^n*sumOver G.labels (fun g => if anti t g then 0 else 1-(ThreeLegFourier.head (localH A g))^2) := by
  let H := headPop half L A
  let V := pairedHead half L T A t
  let r g := ThreeLegFourier.head (localH A g)
  let f g := phase (L.sign g)*r g
  have tf : ∀a,H a=transform half G f a := headFourier half L A
  have one : sumOver T.reps H=1 := (popTotal half h2 L T _).trans (columnNorm A orth 0)
  have arg := (represents T t).1
  obtain ⟨c,hc,cap⟩ := maxOn T.reps V (by intro e; rw [e] at arg; contradiction)
  refine ⟨c,hc,cap,?_⟩
  have b := sumLe T.reps (fun a => H a*V a) (fun a => H a*V c) (fun a ha =>
    Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (cap a ha) (popNonnegative half h2 L a _))
  rw [←sumOverMulRight,one,Lean.Grind.Semiring.one_mul] at b
  have p := pairedSquare half h2 T t f
  have fe (g : Word n) : (f g)^2=(r g)^2 := by cases e : L.sign g <;> simp [f,e,phase] <;> grind only
  rw [show transform half G f=H from (funext tf).symm] at p
  simp only [fe] at p
  change sumOver T.reps (fun a => H a*V a)=_ at p
  have s (g : Word n) : (if anti t g then 0 else 1-(r g)^2)=(if anti t g then 0 else 1)-(if anti t g then 0 else (r g)^2) := by
    cases anti t g <;> simp <;> grind only
  have oneH := halfGroup (R:=R) half h2 (G:=G) t ht
  change 1-V c≤2*half^n*sumOver G.labels (fun g => if anti t g then 0 else 1-(r g)^2)
  rw [sumOverCongr _ s,Compression.sumOverSub]; grind only
theorem mateDifferent {n : Nat} {G : MaximalFamily n} (T : Transversal G) (t : Word n) (ht : t∉G.labels) (a : Word n) :
    a≠representative T (wordAdd a t) := by
  intro e; have q := (represents T (wordAdd a t)).2; rw [←e] at q
  change wordAdd (wordAdd a t) a∈G.labels at q; rw [wordAddComm a t,wordAddCancel] at q; exact ht q
private theorem sumPairLe {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup) (a b : α)
    (ha : a∈xs) (hb : b∈xs) (ne : a≠b) (m : α→ R) (nn : ∀i∈xs,0≤ m i) : m a+m b≤ sumOver xs m := by
  have p := sumLe xs (fun j => (if a=j then m j else 0)+(if b=j then m j else 0)) m (fun j hj => by
    have n := nn j hj; by_cases e : a=j <;> by_cases h : b=j <;> simp only [e,h,ite_true,ite_false] <;> grind only)
  rw [sumOverAdd,ExteriorPauliBase.sumOnIndex xs a m nd ha,ExteriorPauliBase.sumOnIndex xs b m nd hb] at p; exact p
theorem pairedHeadBounds {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (t a : Word n) (ht : t∉G.labels) (ha : a∈T.reps) :
    0≤ pairedHead half L T A t a ∧ pairedHead half L T A t a≤1 := by
  let H := headPop half L A
  let b := representative T (wordAdd a t)
  have nn (p : Word n) : 0≤ H p := popNonnegative half h2 L p _
  have bds := sumPairLe T.reps T.nodup a b ha (represents T _).1 (mateDifferent T t ht a) H (fun i _ => nn i)
  have total : sumOver T.reps H=1 := (popTotal half h2 L T _).trans (columnNorm A orth 0)
  have h := nn a; have j := nn b
  change 0≤ H a+H b ∧ H a+H b≤1; grind only
theorem middleStable {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (a b : Word n) (ha : a∈T.reps) (hb : b∈T.reps)
    (ne : a≠b) (g : Word n) (hg : g∈G.labels) (ag : anti (wordAdd a b) g=false)
    (close : 1≤ middlePop half L a A+middlePop half L b A) :
    4*(middlePop half L a A+middlePop half L b A-1)^2≤(ThreeLegFourier.middle (localH A g))^2 := by
  let m i := middlePop half L i A
  let u g := ThreeLegFourier.middle (localH A g)
  let tau (i : Word n) : R := chi i g
  let wt (i : Word n) := (if a=i then m i else 0)+(if b=i then m i else 0)
  have same : tau a=tau b := by
    rw [antiAddLeft] at ag; unfold tau chi; cases x : anti a g <;> cases y : anti b g <;> simp [x,y] at ag ⊢
  have val (i : Word n) : tau i=1 ∨ tau i= -1 := by cases h : anti i g <;> simp [tau,chi,phase,h]
  have point (i : Word n) : 2*wt i-m i≤ tau a*(tau i*m i) := by
    have nn : 0≤ m i := (middleBounds half h2 L i A orth).1
    by_cases eq : a=i
    · subst i; simp only [wt,ite_true,Ne.symm ne,ite_false]; rcases val a with h|h <;> rw [h] <;> grind only
    · by_cases eb : b=i
      · subst i; simp only [wt,ne,ite_false,ite_true]; rw [same]; rcases val b with h|h <;> rw [h] <;> grind only
      · simp only [wt,eq,eb,ite_false]; rcases val a with h|h <;> rcases val i with j|j <;> rw [h,j] <;> grind only
  have s := sumLe T.reps _ _ (fun i _ => point i)
  have v : sumOver T.reps wt=m a+m b := by
    unfold wt; rw [sumOverAdd,ExteriorPauliBase.sumOnIndex _ _ _ T.nodup ha,ExteriorPauliBase.sumOnIndex _ _ _ T.nodup hb]
  have total : sumOver T.reps m=2 := middleTotal half h2 L T A orth
  rw [Compression.sumOverSub,←sumOverMulLeft,←sumOverMulLeft,v,total] at s
  have inv := inversion half h2 T (fun p => phase (L.sign p)*u p) g hg
  have ft (p : Word n) : transform half G (fun p => phase (L.sign p)*u p) p=m p := (middleFourier half L p A).symm
  simp only [ft] at inv
  change sumOver T.reps (fun p => tau p*m p)=phase (L.sign g)*u g at inv; rw [inv] at s
  have ph : (phase (L.sign g):R)=1 ∨ (phase (L.sign g):R)= -1 := by cases L.sign g <;> simp [phase]
  have lo : 0≤2*(m a+m b-1) := by change 1≤ m a+m b at close; grind only
  let z := tau a*(phase (L.sign g)*u g)
  have low : 2*(m a+m b-1)≤ z := by dsimp only [z]; grind only
  have prod := Lean.Grind.OrderedRing.mul_nonneg (show 0≤ z-2*(m a+m b-1) by grind only) (show 0≤ z+2*(m a+m b-1) by grind only)
  have zz : z^2=(u g)^2 := by dsimp only [z]; rcases val a with h|h <;> rcases ph with q|q <;> rw [h,q] <;> grind only
  have finish (x y v : R) (p : 0≤(y-2*x)*(y+2*x)) (q : y^2=v^2) : 4*x^2≤ v^2 := by grind only
  exact finish (m a+m b-1) z (u g) prod zz
end Order
end RankSeven.StabilizerPairedCharacters
end
section
namespace RankSeven.StabilizerSmallCodes
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPopulationRounding StabilizerPairedCharacters ThreeLegFourier HeadPauliFourier PhysicalFourierDefect
open PhysicalCompressionEffect (OrthonormalFrame)
open WeightedProbeShift (physicalPayment)
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
private theorem sumLe {α : Type} (xs : List α) (f h : α→ R) (e : ∀i∈xs,f i≤ h i) : sumOver xs f≤ sumOver xs h := by
  have q := Compression.sumOverNonnegative xs (fun i => h i-f i) (fun i hi => by have := e i hi; grind only)
  rw [Compression.sumOverSub] at q; grind only
private theorem halfPositive (half : R) (h2 : 2*half=1) (n : Nat) : 0≤ half^n := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_le_one
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by grind only)
private theorem headLoss {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (orth : OrthonormalFrame A) (p : Word n) :
    0≤1-(head (localH A p))^2 := by
  let H := localH A p
  have gn := PhysicalOddLeakage.compressionComplement (firstThree A) p (topThreeOrth A orth)
  have c := ThreeLegFourier.columnContraction H gn 0
  have L : List.finRange 3=[0,1,2] := by decide
  simp only [L,sumOver,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons] at c
  have a := normSq_nonnegative (H 1 0); have b := normSq_nonnegative (H 2 0)
  have sq : (head H)^2≤ normSq (H 0 0) := by unfold head normSq; have := squareNonnegative (H 0 0).im; grind only
  change 0≤1-(head H)^2; grind only
noncomputable def outside {n : Nat} (half : R) (G : MaximalFamily n) (A : Basis n→ Fin 7→ ComplexScalar R) :=
  half^n*sumOver (words n) (fun g => if g∈G.labels then 0 else (middle (localH A g))^2)
theorem outsidePrice [DecidableRel ((·≤·) : R→ R→ Prop)] (half : R) (h2 : 2*half=1) (k : Nat)
    (A : Basis (k+3)→ Fin 7→ ComplexScalar R) (mu : Fin 7→ R) (orth : OrthonormalFrame A)
    (G : MaximalFamily (k+3)) (contains : ∀g,1<2*(head (localH A g))^2 → g∈G.labels) :
    12*diagonalDefect half A+outside half G A≤60*(physicalPayment half h2 k A mu).kappa := by
  let n := k+3
  let r g := head (localH A g)
  let u g := (middle (localH A g))^2
  have bound (g : Word n) : (if g∈G.labels then 0 else u g)≤(if 2*(r g)^2≤1 then u g else 0) := by
    have nn : 0≤ u g := squareNonnegative _
    by_cases mem : g∈G.labels
    · simp only [mem,ite_true]; split <;> grind only
    · have sm : 2*(r g)^2≤1 := by apply Classical.byContradiction; intro no; exact mem (contains g (by change 1<2*(r g)^2; grind only))
      simp [mem,sm]
  have s := sumLe (words n) _ _ (fun g _ => bound g)
  have m := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left s (halfPositive half h2 n)
  change outside half G A≤ outsideMass half A at m
  have a := (weakMassLocalization half h2 k A mu orth).2.1
  have b := (physicalFourierBounds half h2 k A mu orth).2.2; grind only
theorem firstPlusOutside {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n}
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A)
    (contains : ∀g,1<2*(head (localH A g))^2 → g∈G.labels) (t : Word n) (e f : R)
    (off : e≤ outside half G A)
    (stable : ∀g∈G.labels,anti t g=false → 4*(1-e)^2≤(middle (localH A g))^2)
    (first : f≤2*half^n*sumOver G.labels (fun g => if anti t g then 0 else 1-(head (localH A g))^2)) :
    e+4*(1-e)^2*f≤2*diagonalDefect half A := by
  let r g := (head (localH A g))^2
  let u g := (middle (localH A g))^2
  let out g := if g∈G.labels then 0 else u g
  let inside g := if g∈G.labels then (if anti t g then 0 else 1-r g) else 0
  let c := 4*(1-e)^2
  have cn : 0≤ c := by have := squareNonnegative (1-e); dsimp only [c]; grind only
  have point (g : Word n) : out g+2*c*inside g≤2*(u g*(1-r g)) := by
    have u0 : 0≤ u g := squareNonnegative _
    have r0 : 0≤1-r g := headLoss A orth g
    have positive := Lean.Grind.OrderedRing.mul_nonneg u0 r0
    by_cases mem : g∈G.labels
    · unfold out inside; simp only [mem,ite_true]
      cases a : anti t g with
      | true => simp only [ite_true]; grind only
      | false =>
        have st : c≤ u g := stable g mem a
        have m := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right st r0; simp only [Bool.false_eq_true,ite_false]; grind only
    · have small : 2*r g≤1 := by apply Classical.byContradiction; intro no; exact mem (contains g (by change 1<2*r g; grind only))
      have m := Lean.Grind.OrderedRing.mul_nonneg u0 (show 0≤1-2*r g by grind only)
      simp only [out,inside,mem,ite_false]; grind only
  have s := sumLe (words n) _ _ (fun g _ => point g)
  rw [sumOverAdd,←sumOverMulLeft,←sumOverMulLeft] at s
  have ins : sumOver (words n) inside=sumOver G.labels (fun g => if anti t g then 0 else 1-r g) :=
    sumMembership G _
  rw [ins] at s
  have m := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left s (halfPositive half h2 n)
  have p := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left first cn
  change e≤ half^n*sumOver (words n) out at off
  change e+c*f≤2*(half^n*sumOver (words n) (fun g => u g*(1-r g)))
  change c*f≤ c*(2*half^n*sumOver G.labels (fun g => if anti t g then 0 else 1-r g)) at p
  grind only
omit [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem repClass {n : Nat} {G : MaximalFamily n} (T : Transversal G) (p q : Word n) (hq : q∈T.reps) (eq : equiv G p q) :
    representative T p=q := T.separated _ (represents T p).1 q hq (StabilizerCosetTransform.trans (StabilizerCosetTransform.symm (represents T p).2) eq)
omit [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem mateSwaps {n : Nat} {G : MaximalFamily n} (T : Transversal G) (a b : Word n) (ha : a∈T.reps) (hb : b∈T.reps) :
    representative T (wordAdd a (wordAdd a b))=b ∧ representative T (wordAdd b (wordAdd a b))=a := by
  constructor
  · rw [←wordAddAssoc,wordAddSelf,wordAddComm,wordAddZero]; exact repClass T b b hb (StabilizerCosetTransform.refl G b)
  · rw [wordAddComm a b,←wordAddAssoc,wordAddSelf,wordAddComm,wordAddZero]; exact repClass T a a ha (StabilizerCosetTransform.refl G a)
omit [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem mateInvol {n : Nat} {G : MaximalFamily n} (T : Transversal G) (t c : Word n) (hc : c∈T.reps) :
    representative T (wordAdd (representative T (wordAdd c t)) t)=c := by
  let d := representative T (wordAdd c t)
  have h := (represents T (wordAdd c t)).2
  have e : wordAdd (wordAdd d t) c=wordAdd (wordAdd c t) d := by
    rw [wordAddComm (wordAdd c t) d,wordAddAssoc,wordAddComm t c]
  exact repClass T _ _ hc (show wordAdd (wordAdd d t) c∈G.labels by rw [e]; exact h)
structure SmallCodes (half : R) {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) where
  G : MaximalFamily n
  L : Lift G
  T : Transversal G
  a : Word n
  b : Word n
  c : Word n
  ha : a∈T.reps
  hb : b∈T.reps
  hc : c∈T.reps
  distinct : a≠b ∧ c≠a ∧ c≠b
  secondDistinct : ∀v, v=representative T (wordAdd c (wordAdd a b)) → v≠a ∧ v≠b ∧ v≠c
  error : 5*((2-middlePop half L a A-middlePop half L b A)+
      2*(1-pairedHead half L T A (wordAdd a b) c))<3
  errorNonnegative : 0≤2-middlePop half L a A-middlePop half L b A ∧
      0≤1-pairedHead half L T A (wordAdd a b) c
theorem physicalSmallCodes [DecidableRel ((·≤·) : R→ R→ Prop)] (half : R) (h2 : 2*half=1) (k : Nat)
    (A : Basis (k+3)→ Fin 7→ ComplexScalar R) (mu : Fin 7→ R) (orth : OrthonormalFrame A)
    (small : 17*(physicalPayment half h2 k A mu).kappa≤1) : Nonempty (SmallCodes half A) := by
  obtain ⟨G,contains,out⟩ := physicalFamily half h2 k A mu orth
  obtain ⟨L⟩ := liftExists G; obtain ⟨T⟩ := transversalExists G
  obtain ⟨a,ha,b,hb,ne,hOff⟩ := twoLineLocalization half h2 L T A orth
  let t := wordAdd a b
  have ht : t∉G.labels := fun mem => ne (T.separated a ha b hb mem)
  obtain ⟨c,hc,_,first⟩ := firstCharacterRegion half h2 L T A orth t ht
  let m p := middlePop half L p A
  let H := headPop half L A
  let e := 2-m a-m b
  let f := 1-pairedHead half L T A t c
  let D := diagonalDefect half A
  let K := (physicalPayment half h2 k A mu).kappa
  have ba (p : Word (k+3)) : H p+m p≤1 := (middleBounds half h2 L p A orth).2
  have nn (p : Word (k+3)) : 0≤ H p := popNonnegative half h2 L p _
  have en : 0≤ e := by have := ba a; have := ba b; have := nn a; have := nn b; unfold e; grind only
  have fn : 0≤ f := by have v := (pairedHeadBounds half h2 L T A orth t c ht hc).2; unfold f; grind only
  have off : e≤ outside half G A := hOff
  have joined := outsidePrice half h2 k A mu orth G contains
  change 12*D+outside half G A≤60*K at joined
  change 7*outside half G A≤60*K at out; change 17*K≤1 at small
  have close : 1≤ m a+m b := by dsimp only [e] at off; grind only
  have stable (g : Word (k+3)) (hg : g∈G.labels) (ag : anti t g=false) : 4*(1-e)^2≤(middle (localH A g))^2 := by
    have s := middleStable half h2 L T A orth a b ha hb ne g hg ag close
    change 4*(m a+m b-1)^2≤_ at s
    have eq : 1-e=m a+m b-1 := by unfold e; grind only
    rw [eq]; exact s
  have regions := firstPlusOutside half h2 A orth contains t e f off stable first
  change e+4*(1-e)^2*f≤2*D at regions
  have cap : 5*(e+2*f)<3 := (coarseErrors K D e f 0 small fn (by grind only) regions (by grind only)).1
  have swaps := mateSwaps T a b ha hb
  have ab : representative T (wordAdd a t)=b := swaps.1
  have bb : representative T (wordAdd b t)=a := swaps.2
  have dist : c≠a ∧ c≠b := by
    have ca : f=1-(H c+H (representative T (wordAdd c t))) := rfl
    have x := ba a; have y := ba b
    dsimp only [e] at cap
    constructor
    · intro he; rw [he,ab] at ca; grind only
    · intro he; rw [he,bb] at ca; grind only
  refine ⟨⟨G,L,T,a,b,c,ha,hb,hc,⟨ne,dist⟩,?_,cap,⟨en,fn⟩⟩⟩
  intro v eq; subst v
  have inv := mateInvol T t c hc
  change representative T (wordAdd c t)≠a ∧ representative T (wordAdd c t)≠b ∧ representative T (wordAdd c t)≠c
  refine ⟨?_,?_,Ne.symm (mateDifferent T t ht c)⟩
  · intro h; rw [h,ab] at inv; exact dist.2 inv.symm
  · intro h; rw [h,bb] at inv; exact dist.1 inv.symm
end RankSeven.StabilizerSmallCodes
end
section
namespace RankSeven.StabilizerOddSector
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPopulationRounding StabilizerPairedCharacters StabilizerSmallCodes
open MixedDefect (oddWord oddWords)
variable {R C : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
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
private theorem cosetSum {n : Nat} (G : MaximalFamily n) (c : Word n) (f : Word n→ C) :
    sumOver (words n) (fun p => if wordAdd p c∈G.labels then f p else 0)=sumOver G.labels (fun g => f (wordAdd g c)) := by
  let F p := if wordAdd p c∈G.labels then f p else 0
  change sumOver (words n) F=_
  rw [←AntiPairIncidence.sumShift c F]; simp only [F,wordAddCancel]; exact sumMembership G _
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
theorem cosetOddCount {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (z : TransposeOffset G) (c : Word n)
    (different : wordAdd z.offset c∉G.labels) :
    JointProbeGram.oddAverage half (fun p => if wordAdd p c∈G.labels then (1:R) else 0)=1 := by
  have filter (xs : List (Word n)) (f : Word n→ R) : sumOver (xs.filter oddWord) f=
      sumOver xs (fun p => if oddWord p then f p else 0) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.filter_cons]; cases e : oddWord a <;> simp [e,sumOver] at ih ⊢ <;> grind only
  let count (p : Word n) : R := if oddWord p then 1 else 0
  have swap (p : Word n) : (if oddWord p then if wordAdd p c∈G.labels then (1:R) else 0 else 0)=
      (if wordAdd p c∈G.labels then count p else 0) := by cases o : oddWord p <;> by_cases h : wordAdd p c∈G.labels <;> simp [count,h,o]
  have s := HeavyPauliGroup.characterSum (R:=R) G (wordAdd z.offset c); rw [if_neg different] at s
  have eq (g : Word n) (hg : g∈G.labels) : (wordSign (wordAdd g c):R)=wordSign c*chi (wordAdd z.offset c) g := by
    rw [signAdd,charAddLeft,chiSymm g c,MixedDefect.oddWordTransposeSign g,z.agrees g hg]; unfold chi; grind only
  have eta : sumOver G.labels (fun g => (wordSign (wordAdd g c):R))=0 := by
    rw [AnticommutingDefect.sumCongrMem G.labels _ _ eq,←sumOverMulLeft,s]; grind only
  have ce (g : Word n) : 2*count (wordAdd g c)=1-(wordSign (wordAdd g c):R) := by
    rw [MixedDefect.oddWordTransposeSign]; unfold count; cases oddWord (wordAdd g c) <;> simp [phase] <;> grind only
  have twice := sumOverCongr G.labels ce
  have ones (xs : List (Word n)) : sumOver xs (fun _ => (1:R))=Nat.cast xs.length := by
    induction xs with
    | nil => change 0=Nat.cast 0; rw [Lean.Grind.Semiring.natCast_zero]
    | cons a xs ih => change 1+sumOver xs _=Nat.cast (xs.length+1); rw [ih,Lean.Grind.Semiring.natCast_succ]; grind only
  rw [←sumOverMulLeft,Compression.sumOverSub,ones,cardinalCast,eta] at twice
  unfold JointProbeGram.oddAverage oddWords; rw [filter,sumOverCongr _ swap,cosetSum]
  have inv := SectorDefectAccounting.dimensionInverse half h2 n
  have m := congrArg (fun u : R => half^n*u) twice; grind only
private theorem cancelLeft {n : Nat} (z a : Word n) : wordAdd z (wordAdd z a)=a := by rw [wordAddComm z (wordAdd z a),wordAddComm z a,wordAddCancel]
private theorem cancelPair {n : Nat} (c a b : Word n) : wordAdd (wordAdd c a) (wordAdd c b)=wordAdd a b := by
  rw [wordAddComm c a,←wordAddAssoc,wordAddCancel]
def center {n : Nat} {G : MaximalFamily n} (z : TransposeOffset G) (c a : Word n) := wordAdd z.offset (wordAdd c a)
noncomputable def member {n : Nat} {G : MaximalFamily n} (z : TransposeOffset G) (c a b p : Word n) : Bool :=
  decide (wordAdd p (center z c a)∈G.labels) || decide (wordAdd p (center z c b)∈G.labels)
theorem selectorMass {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G) (z : TransposeOffset G)
    (c a b : Word n) (hc : c∈T.reps) (ha : a∈T.reps) (hb : b∈T.reps) (ca : c≠a) (cb : c≠b) (ab : a≠b) :
    JointProbeGram.oddAverage half (fun p => if member z c a b p then (1:R) else 0)=2 := by
  let v := center z c a
  let w := center z c b
  have d1 : wordAdd z.offset v∉G.labels := by unfold v center; rw [cancelLeft]; exact fun h => ca (T.separated c hc a ha h)
  have d2 : wordAdd z.offset w∉G.labels := by unfold w center; rw [cancelLeft]; exact fun h => cb (T.separated c hc b hb h)
  have dis : ¬equiv G v w := by
    change wordAdd (wordAdd z.offset (wordAdd c a)) (wordAdd z.offset (wordAdd c b))∉G.labels
    rw [cancelPair,cancelPair]; exact fun h => ab (T.separated a ha b hb h)
  have e (p : Word n) : (if member z c a b p then (1:R) else 0)=
      (if wordAdd p v∈G.labels then 1 else 0)+(if wordAdd p w∈G.labels then 1 else 0) := by
    change (if decide (wordAdd p v∈G.labels) || decide (wordAdd p w∈G.labels) then (1:R) else 0)=_
    by_cases h : wordAdd p v∈G.labels <;> by_cases j : wordAdd p w∈G.labels
    · exact False.elim (dis (StabilizerCosetTransform.trans (StabilizerCosetTransform.symm h) j))
    all_goals simp [h,j] <;> grind only
  have one := cosetOddCount half h2 z v d1; have two := cosetOddCount half h2 z w d2
  unfold JointProbeGram.oddAverage at one two ⊢; rw [sumOverCongr _ e,sumOverAdd]; grind only
private theorem equivCenter {n : Nat} {G : MaximalFamily n} (z : TransposeOffset G) (x p a : Word n) :
    equiv G (wordAdd (wordAdd x z.offset) p) a ↔ equiv G p (center z x a) := by
  unfold equiv center
  rw [wordAddComm (wordAdd x z.offset) p,wordAddAssoc,wordAddComm x z.offset,wordAddAssoc]
theorem selectorAction {n : Nat} {G : MaximalFamily n} (z : TransposeOffset G) (c a b p : Word n) :
    member z c a b p=true ↔ equiv G (wordAdd (wordAdd c z.offset) p) a ∨ equiv G (wordAdd (wordAdd c z.offset) p) b := by
  rw [equivCenter,equivCenter]; unfold member equiv; simp
end Order
end RankSeven.StabilizerOddSector
end

section
namespace RankSeven.StabilizerSectorKernel
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPairedCharacters StabilizerOddSector
variable {R C : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
private theorem embedding {α : Type} (xs : List α) (f : α→ R) : ofReal (sumOver xs f)=sumOver xs (fun i => ofReal (f i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change ofReal (f i+sumOver xs f)=ofReal (f i)+sumOver xs _
    rw [←ih]; apply ComplexScalar.ext <;> simp <;> grind only
private theorem realPhase (b : Bool) : ofReal (phase b:R)=(phase b:ComplexScalar R) := by
  cases b <;> apply ComplexScalar.ext <;> simp [phase] <;> grind only
private theorem cDim (m : Nat) : ofReal ((2:R)^m)=(2:ComplexScalar R)^m := by
  rw [PhysicalPairedReduction.realEmbeddingPow]; rfl
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem invDimension (half : R) (h2 : 2*half=1) (n : Nat) : (ofReal half)^n*(2:ComplexScalar R)^n=1 := by
  have e := SectorDefectAccounting.dimensionInverse half h2 n
  have m : ofReal ((2:R)^n*half^n)=ofReal ((2:R)^n)*ofReal (half^n) := by apply ComplexScalar.ext <;> simp <;> grind only
  rw [e,cDim,PhysicalPairedReduction.realEmbeddingPow] at m; change 1=(2:ComplexScalar R)^n*(ofReal half)^n at m; grind only
theorem quotientComplex {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G)
    (g : Word n) (hg : g∈G.labels) :
    sumOver T.reps (fun a => (chi a g:ComplexScalar R))=if g=unitWord n then (2:ComplexScalar R)^n else 0 := by
  have h := congrArg (fun u : R => ofReal u) (quotientSum half h2 T g hg)
  rw [embedding] at h; simp only [chi,realPhase] at h ⊢
  rw [h]; by_cases e : g=unitWord n <;> simp only [e,ite_true,ite_false,cDim] <;> rfl
def complexTransform {n : Nat} (half : R) (G : MaximalFamily n) (f : Word n→ ComplexScalar R) (a : Word n) :=
  (ofReal half)^n*sumOver G.labels (fun g => chi a g*f g)
theorem complexPairing {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (T : Transversal G)
    (f u : Word n→ ComplexScalar R) :
    sumOver T.reps (fun a => complexTransform half G f a*complexTransform half G u a)=
    (ofReal half)^n*sumOver G.labels (fun g => f g*u g) := by
  let h := (ofReal half)^n
  have expand (a : Word n) : complexTransform half G f a*complexTransform half G u a=
      h^2*sumOver G.labels (fun p => sumOver G.labels (fun q => chi a (wordAdd p q)*(f p*u q))) := by
    let L := sumOver G.labels (fun p => chi a p*f p)
    let M := sumOver G.labels (fun q => chi a q*u q)
    have eq : L*M=sumOver G.labels (fun p => sumOver G.labels (fun q => chi a (wordAdd p q)*(f p*u q))) := by
      unfold L M; rw [sumOverMulRight]; apply sumOverCongr; intro p; rw [sumOverMulLeft]; apply sumOverCongr; intro q
      rw [characterAddRight]; grind only
    change h*L*(h*M)=_; grind only
  rw [sumOverCongr _ expand,←sumOverMulLeft,sumOverSwap T.reps G.labels]
  have sum (p : Word n) (hp : p∈G.labels) :
      sumOver T.reps (fun a => sumOver G.labels (fun q => chi a (wordAdd p q)*(f p*u q)))=(2:ComplexScalar R)^n*(f p*u p) := by
    rw [sumOverSwap]
    have ineq (q : Word n) (hq : q∈G.labels) : sumOver T.reps (fun a => chi a (wordAdd p q)*(f p*u q))=
        if p=q then (2:ComplexScalar R)^n*(f p*u q) else 0 := by
      rw [←sumOverMulRight,quotientComplex half h2 T _ (addMem G _ _ hp hq)]; simp only [wordAddEqZero]
      by_cases e : p=q <;> simp [e] <;> grind only
    rw [AnticommutingDefect.sumCongrMem _ _ _ ineq,ExteriorPauliBase.sumOnIndex _ p _ G.nodup hp]
  rw [AnticommutingDefect.sumCongrMem _ _ _ sum,←sumOverMulLeft]
  have iv : h*(2:ComplexScalar R)^n=1 := invDimension half h2 n
  change h^2*((2:ComplexScalar R)^n*_)=h*_; grind only
theorem cosetWordKernel {n : Nat} (half : R) (h2 : 2*half=1) (G : MaximalFamily n) (v : Word n) (i j l k : Basis n) :
    sumOver (words n) (fun p => if wordAdd p v∈G.labels then wordEntry (imaginaryUnit (R:=R)) p i j*wordEntry imaginaryUnit p l k else 0)=
    sumOver G.labels (fun g => chi v g*(wordEntry imaginaryUnit g i k*wordEntry imaginaryUnit g l j)) := by
  let W (p : Word n) := wordEntry (imaginaryUnit (R:=R)) p
  let F p := W p i j*W p l k
  let h := (ofReal half)^n
  let d := (2:ComplexScalar R)^n
  have iv : h*d=1 := invDimension half h2 n
  have expand (p : Word n) : (if wordAdd p v∈G.labels then F p else 0)=
      h*sumOver G.labels (fun g => chi v g*(chi g p*F p)) := by
    have eq (g : Word n) : chi v g*(chi g p*F p)=chi (wordAdd p v) g*F p := by rw [charAddLeft,chiSymm g p]; grind only
    rw [sumOverCongr _ eq,←sumOverMulRight,chiSum]
    by_cases mem : wordAdd p v∈G.labels <;> simp only [mem,ite_false,ite_true] <;> change _=h*_ <;> grind only
  change sumOver (words n) (fun p => if wordAdd p v∈G.labels then F p else 0)=_
  rw [sumOverCongr _ expand,←sumOverMulLeft,sumOverSwap]
  have each (g : Word n) : sumOver (words n) (fun p => chi v g*(chi g p*F p))=
      d*(chi v g*(W g i k*W g l j)) := by
    rw [←sumOverMulLeft]
    have eq (p : Word n) : chi g p*F p=chi g p*W p i j*W p l k := by unfold F; grind only
    rw [sumOverCongr _ eq]; have res := signedResolution (imaginaryUnit (R:=R)) imaginaryUnit_sq g i j l k
    change sumOver (words n) (fun p => chi g p*W p i j*W p l k)=d*W g i k*W g l j at res
    rw [res]; grind only
  rw [sumOverCongr _ each,←sumOverMulLeft]
  change h*(d*_)=_; grind only
theorem kernelAsBlocks {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (v : Word n) (i j l k : Basis n) :
    (ofReal half)^n*sumOver (words n) (fun p => if wordAdd p v∈G.labels then wordEntry imaginaryUnit p i j*wordEntry imaginaryUnit p l k else 0)=
    sumOver T.reps (fun a => block half L a i k*block half L (wordAdd a v) l j) := by
  rw [cosetWordKernel half h2]
  let f g := lifted (R:=R) L g i k
  let u g := chi v g*lifted (R:=R) L g l j
  have first (a : Word n) : block half L a i k=complexTransform half G f a := rfl
  have second (a : Word n) : block half L (wordAdd a v) l j=complexTransform half G u a := by
    unfold block raw complexTransform; congr 1; apply sumOverCongr; intro p; unfold u; rw [charAddLeft]; grind only
  simp only [first,second]; rw [complexPairing half h2 T f u]
  congr 1; apply sumOverCongr; intro p; unfold f u lifted
  cases b : L.sign p <;> simp [phase] <;> grind only
end RankSeven.StabilizerSectorKernel
end
section
namespace RankSeven.StabilizerExteriorTrace
open Lean.Grind Pauli ComplexScalar SymmetricDefect PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform
open StabilizerPopulationRounding StabilizerSmallCodes StabilizerPairedCharacters StabilizerOddSector StabilizerSectorKernel
open PhysicalMixedFrame (pairs Pair)
open JointProbePayment (pairAmplitude pairWeight)
variable {R C : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
private theorem prodSum {α β : Type} (xs : List α) (ys : List β) (F : α×β→ C) :
    sumOver (productIndices xs ys) F=sumOver xs (fun i => sumOver ys (fun j => F (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
def amplitude {n : Nat} (x y : Basis n→ ComplexScalar R) (p : Word n) :=
  sumOver (pairs n) (fun e => (x e.1*y e.2)*wordEntry imaginaryUnit p e.2 e.1)
def coordinate {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (a : Word n) (x y : Basis n→ ComplexScalar R) :=
  sumOver (pairs n) (fun e => (ComplexScalar.star (x e.1)*y e.2)*block half L a e.1 e.2)
theorem frameAmplitude {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (p : Word n) (i j : Fin 7) :
    amplitude (fun t => A t i) (fun t => A t j) p=pairAmplitude A p i j := by
  unfold amplitude pairAmplitude PhysicalMixedFrame.dual; apply sumOverCongr; intro e; grind only
theorem coordinatePop {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (a : Word n) (x : Basis n→ ComplexScalar R) :
    (coordinate half L a x x).re=pop half L a x := by
  unfold coordinate pop SlaterUnionBound.energy pairs; rw [prodSum]
  congr 1; apply sumOverCongr; intro i
  change sumOver _ (fun j => (ComplexScalar.star (x i)*x j)*block half L a i j)=ComplexScalar.star (x i)*sumOver _ (fun j => block half L a i j*x j)
  rw [sumOverMulLeft]; apply sumOverCongr; intro j; grind only
private theorem factorCross {α : Type} (xs : List α) (u v : α→α→ C) :
    sumOver (productIndices xs xs) (fun e => sumOver (productIndices xs xs) (fun f => u f.1 e.1*v f.2 e.2))=
      sumOver (productIndices xs xs) (fun e => u e.1 e.2)*sumOver (productIndices xs xs) (fun f => v f.1 f.2) := by
  simp only [prodSum]
  rw [sumOverSwap xs xs u,sumOverSwap xs xs v]
  simp only [←sumOverMulLeft,←sumOverMulRight]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem amplitudeCoset {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (z : TransposeOffset G) (w : Word n) (x y u v : Basis n→ ComplexScalar R) :
    (ofReal half)^n*sumOver (words n) (fun p => if wordAdd p w∈G.labels then amplitude x y p*ComplexScalar.star (amplitude u v p) else 0)=
      sumOver T.reps (fun a => coordinate half L (wordAdd a w) u x*coordinate half L (wordAdd a z.offset) v y) := by
  let ps := pairs n
  let W (p : Word n) := wordEntry (imaginaryUnit (R:=R)) p
  let B a := block half L a
  let F (e f : Pair n) := (x e.1*y e.2)*(ComplexScalar.star (u f.1)*ComplexScalar.star (v f.2))
  let K (p : Word n) (e f : Pair n) := if wordAdd p w∈G.labels then W p e.2 e.1*W p f.1 f.2 else 0
  let h := (ofReal half)^n
  have expand (p : Word n) : (if wordAdd p w∈G.labels then amplitude x y p*ComplexScalar.star (amplitude u v p) else 0)=
      sumOver ps (fun e => sumOver ps (fun f => F e f*K p e f)) := by
    by_cases mm : wordAdd p w∈G.labels
    · unfold amplitude; simp only [mm,ite_true,ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexPauliMoment.wordHermitian,sumOverMulRight]
      apply sumOverCongr; intro e; rw [sumOverMulLeft]; apply sumOverCongr; intro f; simp only [F,K,mm,ite_true,W]; grind only
    · simp only [mm,ite_false,K,Lean.Grind.Semiring.mul_zero]
      have zero (xs : List (Pair n)) : sumOver xs (fun _ => (0:ComplexScalar R))=0 := by
        induction xs with | nil => rfl | cons a xs ih => change 0+sumOver xs _=0; rw [ih]; grind only
      rw [zero,zero]
  change h*sumOver (words n) _=_
  rw [sumOverCongr _ expand,sumOverSwap (words n) ps,sumOverMulLeft];
  have move (e : Pair n) : h*sumOver (words n) (fun p => sumOver ps (fun f => F e f*K p e f))=
      sumOver ps (fun f => sumOver T.reps (fun a => F e f*(B a e.2 f.2*B (wordAdd a w) f.1 e.1))) := by
    rw [sumOverSwap,sumOverMulLeft]; apply sumOverCongr; intro f; rw [←sumOverMulLeft,←sumOverMulLeft]
    have res := kernelAsBlocks half h2 L T w e.2 e.1 f.1 f.2
    change h*sumOver (words n) (fun p => K p e f)=sumOver T.reps (fun a => B a e.2 f.2*B (wordAdd a w) f.1 e.1) at res
    rw [←res]; grind only
  rw [sumOverCongr ps move]
  have cycle (S : Pair n→ Pair n→ Word n→ ComplexScalar R) :
      sumOver ps (fun e => sumOver ps (fun f => sumOver T.reps (S e f)))=
      sumOver T.reps (fun a => sumOver ps (fun e => sumOver ps (fun f => S e f a))) := by
    have ins (e : Pair n) := sumOverSwap ps T.reps (S e)
    simp only [ins]; rw [sumOverSwap]
  rw [cycle]; apply sumOverCongr; intro a
  let U (s i : Basis n) := (ComplexScalar.star (u s)*x i)*B (wordAdd a w) s i
  let V (t j : Basis n) := (ComplexScalar.star (v t)*y j)*B (wordAdd a z.offset) t j
  have tr (s t : Basis n) : B a s t=B (wordAdd a z.offset) t s :=
    congrFun (congrFun (conjugateBlock half L z a) t) s
  have e (i : Pair n) (j : Pair n) :
      F i j*(B a i.2 j.2*B (wordAdd a w) j.1 i.1)=U j.1 i.1*V j.2 i.2 := by
    rw [tr i.2 j.2]; unfold F U V; grind only
  simp only [e]
  exact factorCross (qubitIndices n) U V
def compressed {n : Nat} {α : Type} (half : R) {G : MaximalFamily n} (L : Lift G) (a : Word n)
    (A : Basis n→α→ ComplexScalar R) (i j : α) := coordinate half L a (fun x => A x i) (fun x => A x j)
def mass {n : Nat} {α : Type} (xs : List α) (half : R) {G : MaximalFamily n} (L : Lift G) (A : Basis n→α→ ComplexScalar R) (a : Word n) :=
  sumOver xs (fun i => pop half L a (fun x => A x i))
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem reSum {α : Type} (xs : List α) (f : α→ ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=_; rw [re_add,ih]; rfl
theorem compressedGram {n : Nat} {α : Type} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (a : Word n)
    (A : Basis n→α→ ComplexScalar R) :
    let amb := qubitIndices n
    let F := matMul amb (block half L a) A
    compressed half L a A=matMul amb (PhysicalPairedReduction.dagger F) F := by
  let amb := qubitIndices n
  let B := block half L a
  let gram := blockIsometry half h2 L a
  dsimp only
  rw [PhysicalPairedReduction.daggerProduct,matMulAssoc,←matMulAssoc amb amb (PhysicalPairedReduction.dagger B) B A,gram]
  funext i j; unfold compressed coordinate pairs; rw [prodSum]; apply sumOverCongr; intro x
  change sumOver amb (fun y => (ComplexScalar.star (A x i)*A y j)*B x y)=ComplexScalar.star (A x i)*sumOver amb (fun y => B x y*A y j)
  rw [sumOverMulLeft]; apply sumOverCongr; intro y; grind only
theorem gramCross {α β γ : Type} (xs : List α) (ys : List β) (zs : List γ)
    (F : β→α→ ComplexScalar R) (U : γ→α→ ComplexScalar R) :
    0≤(trace xs (matMul xs (matMul ys (PhysicalPairedReduction.dagger F) F) (matMul zs (PhysicalPairedReduction.dagger U) U))).re := by
  let B := matMul xs F (PhysicalPairedReduction.dagger U)
  have eq : trace xs (matMul xs (matMul ys (PhysicalPairedReduction.dagger F) F) (matMul zs (PhysicalPairedReduction.dagger U) U))=
      trace ys (matMul zs B (PhysicalPairedReduction.dagger B)) := by
    unfold B; rw [PhysicalPairedReduction.daggerProduct,PhysicalPairedReduction.daggerInvolution]
    rw [matMulAssoc ys xs,traceMatMulSwap xs ys (PhysicalPairedReduction.dagger F)]
    simp only [matMulAssoc]
  rw [eq]; unfold trace matMul
  rw [reSum]; apply Compression.sumOverNonnegative; intro i _
  rw [reSum]; apply Compression.sumOverNonnegative; intro j _
  change 0≤(B i j*ComplexScalar.star (B i j)).re; rw [Lean.Grind.CommSemiring.mul_comm,re_star_mul_self]; exact normSq_nonnegative _
theorem compressedCross {α : Type} {n : Nat} (xs : List α) (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (a b : Word n) (A : Basis n→α→ ComplexScalar R) :
    0≤ sumOver xs (fun i => sumOver xs (fun j => (compressed half L a A j i*compressed half L b A i j).re)) := by
  let amb := qubitIndices n
  have pos := gramCross xs amb amb (matMul amb (block half L b) A) (matMul amb (block half L a) A)
  rw [←compressedGram half h2 L b A,←compressedGram half h2 L a A] at pos
  unfold trace matMul at pos; simp only [reSum] at pos
  have e (i j : α) : compressed half L a A j i*compressed half L b A i j=compressed half L b A i j*compressed half L a A j i := Lean.Grind.CommSemiring.mul_comm _ _
  simp only [e]; exact pos
theorem diagonalReal {α : Type} {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (a : Word n) (A : Basis n→α→ ComplexScalar R) (i : α) :
    compressed half L a A i i=ofReal (pop half L a (fun x => A x i)) := by
  apply ComplexScalar.ext
  · exact coordinatePop half L a _
  · let F := matMul (qubitIndices n) (block half L a) A
    rw [compressedGram half h2 L a A]; change (sumOver (qubitIndices n) (fun j => ComplexScalar.star (F j i)*F j i)).im=0
    have zero {β : Type} (ys : List β) (f : β→ ComplexScalar R) : (sumOver ys (fun i => ComplexScalar.star (f i)*f i)).im=0 := by
      induction ys with
      | nil => rfl
      | cons i ys ih => change (ComplexScalar.star (f i)*f i+sumOver ys (fun j => ComplexScalar.star (f j)*f j)).im=0; rw [im_add,ComplexScalar.star_mul_self,im_ofReal,ih]; grind only
    exact zero _ _
theorem sourceTraceBound {α : Type} {n : Nat} (xs : List α) (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G)
    (a b : Word n) (A : Basis n→α→ ComplexScalar R) :
    sumOver xs (fun i => sumOver xs (fun j => (compressed half L a A i i*compressed half L b A j j-
      compressed half L a A j i*compressed half L b A i j).re))≤ mass xs half L A a*mass xs half L A b := by
  have pos := compressedCross xs half h2 L a b A
  let p (a : Word n) (i : α) := pop half L a (fun x => A x i)
  have diag (i j : α) : (compressed half L a A i i*compressed half L b A j j).re=p a i*p b j := by
    rw [diagonalReal half h2 L a A i,diagonalReal half h2 L b A j]; unfold p; simp only [re_mul,re_ofReal,im_ofReal]; grind only
  have product : sumOver xs (fun i => sumOver xs (fun j => p a i*p b j))=mass xs half L A a*mass xs half L A b := by
    simp only [←sumOverMulLeft,←sumOverMulRight]; rfl
  simp only [re_sub,Compression.sumOverSub,diag,product]; grind only
def residual {n : Nat} {α : Type} (A : Basis n→α→ ComplexScalar R) (p : Word n) (i j : α) : R :=
  let b (i j : α) := amplitude (fun x => A x i) (fun x => A x j) p
  (b i j*ComplexScalar.star (b i j)-b i j*ComplexScalar.star (b j i)).re
def wedgePrice {n : Nat} {α : Type} (xs : List α) (A : Basis n→α→ ComplexScalar R) (p : Word n) :=
  sumOver (SectorDefectAccounting.wedgePairs xs) (fun ij => normSq (amplitude (fun x => A x ij.1) (fun x => A x ij.2) p))
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem amplitudeTranspose {n : Nat} (p : Word n) (x y : Basis n→ ComplexScalar R) :
    amplitude y x p=(wordSign p:ComplexScalar R)*amplitude x y p := by
  unfold amplitude pairs; simp only [prodSum,sumOverMulLeft]; rw [sumOverSwap]
  apply sumOverCongr; intro a; apply sumOverCongr; intro b
  rw [wordEntryTranspose imaginaryUnit p b a]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem sumAppend {α : Type} (xs ys : List α) (f : α→ R) : sumOver (xs++ys) f=sumOver xs f+sumOver ys f := by
  induction xs with
  | nil => simp [sumOver]; grind only
  | cons i xs ih => simp only [List.cons_append,sumOver,List.map_cons,List.sum_cons] at *; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem residualSum {α : Type} {n : Nat} (xs : List α) (A : Basis n→α→ ComplexScalar R) (p : Word n) :
    sumOver xs (fun i => sumOver xs (residual A p i))=if MixedDefect.oddWord p then 4*wedgePrice xs A p else 0 := by
  let b (i j : α) := amplitude (fun x => A x i) (fun x => A x j) p
  let B (i j : α) := normSq (b i j)
  have swap (i j : α) : b j i=phase (MixedDefect.oddWord p)*b i j := by
    rw [←MixedDefect.oddWordTransposeSign]; exact amplitudeTranspose p _ _
  have point (i j : α) : residual A p i j=if MixedDefect.oddWord p then 2*B i j else 0 := by
    change (b i j*ComplexScalar.star (b i j)-b i j*ComplexScalar.star (b j i)).re=_
    rw [swap i j]; cases h : MixedDefect.oddWord p <;> simp only [phase,Bool.false_eq_true,ite_true,ite_false,ComplexScalar.star_mul,B]
    all_goals simp only [normSq,re_sub,re_mul,im_mul,re_star,im_star,re_neg,im_neg,re_one,im_one]; grind only
  have symmetry (i j : α) : residual A p i j=residual A p j i := by
    simp only [point]; cases h : MixedDefect.oddWord p <;> simp only [Bool.false_eq_true,ite_true,ite_false]
    unfold B; rw [swap i j,h]; simp only [phase,ite_true,normSq,re_mul,im_mul,re_neg,im_neg,re_one,im_one]; grind only
  have diagonal (i : α) : residual A p i i=0 := by unfold residual; simp only [re_sub]; grind only
  have doubleSum (ys : List α) : sumOver ys (fun i => sumOver ys (residual A p i))=
      2*sumOver (SectorDefectAccounting.wedgePairs ys) (fun ij => residual A p ij.1 ij.2) := by
    induction ys with
    | nil => change (0:R)=2*0; grind only
    | cons a ys ih =>
      rw [SectorDefectAccounting.wedgePairs,sumAppend]
      have map : sumOver (ys.map (fun y => (a,y))) (fun ij => residual A p ij.1 ij.2)=sumOver ys (residual A p a) := by simp [sumOver,List.map_map,Function.comp_def]
      rw [map]
      change (residual A p a a+sumOver ys (residual A p a))+sumOver ys (fun i => residual A p i a+sumOver ys (residual A p i))=_
      rw [sumOverAdd,ih,diagonal]
      have e (i : α) : residual A p i a=residual A p a i := symmetry i a
      rw [sumOverCongr ys e]; grind only
  rw [doubleSum]; simp only [point]; cases h : MixedDefect.oddWord p
  · simp only [Bool.false_eq_true,ite_false]
    have zero (ys : List (α×α)) : sumOver ys (fun _ => (0:R))=0 := by
      induction ys with | nil => rfl | cons i ys ih => change 0+sumOver ys _=0; rw [ih]; grind only
    rw [zero]; grind only
  · simp only [ite_true,←sumOverMulLeft]; change 2*(2*wedgePrice xs A p)=4*wedgePrice xs A p; grind only
theorem residualCoset {α : Type} {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (z : TransposeOffset G) (w : Word n) (A : Basis n→α→ ComplexScalar R) (i j : α) :
    half^n*sumOver (words n) (fun p => if wordAdd p w∈G.labels then residual A p i j else 0)=
      sumOver T.reps (fun a => (compressed half L (wordAdd a w) A i i*compressed half L (wordAdd a z.offset) A j j-
        compressed half L (wordAdd a w) A j i*compressed half L (wordAdd a z.offset) A i j).re) := by
  let x (i : α) (v : Basis n) := A v i
  let m (p : Word n) := wordAdd p w∈G.labels
  let b (i j : α) p := amplitude (x i) (x j) p
  let F i j k l (p : Word n) := if wordAdd p w∈G.labels then b i j p*ComplexScalar.star (b k l p) else 0
  let V i j k l a := compressed half L (wordAdd a w) A k i*compressed half L (wordAdd a z.offset) A l j
  have coset (i j k l : α) : half^n*sumOver (words n) (fun p => (F i j k l p).re)=
      sumOver T.reps (fun a => (V i j k l a).re) := by
    have e := congrArg ComplexScalar.re (amplitudeCoset half h2 L T z w (x i) (x j) (x k) (x l))
    change ((ofReal half)^n*sumOver (words n) (F i j k l)).re=(sumOver T.reps (V i j k l)).re at e
    rw [←PhysicalPairedReduction.realEmbeddingPow,re_mul,re_ofReal,im_ofReal,Lean.Grind.Semiring.zero_mul,reSum,reSum] at e; grind only
  have eq (p : Word n) : (if wordAdd p w∈G.labels then residual A p i j else 0)=(F i j i j p).re-(F i j j i p).re := by
    by_cases h : wordAdd p w∈G.labels <;> simp only [h,ite_true,ite_false,F,residual,b,x,re_sub,re_zero] <;> grind only
  rw [sumOverCongr _ eq,Compression.sumOverSub]
  change half^n*(_-_) = sumOver T.reps (fun a => (V i j i j a-V i j j i a).re)
  simp only [re_sub,Compression.sumOverSub]; have q := coset i j i j; have t := coset i j j i; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem nestedCycle {α β : Type} (xs : List α) (ys : List β) (f : α→α→β→ R) :
    sumOver xs (fun i => sumOver xs (fun j => sumOver ys (f i j)))=
      sumOver ys (fun a => sumOver xs (fun i => sumOver xs (fun j => f i j a))) := by
  simp only [sumOverSwap xs ys]
theorem cosetWedgePrice {α : Type} {n : Nat} (xs : List α) (half : R) (h2 : 2*half=1)
    {G : MaximalFamily n} (L : Lift G) (T : Transversal G) (z : TransposeOffset G) (w : Word n) (A : Basis n→α→ ComplexScalar R) :
    2*JointProbeGram.oddAverage half (fun p => if wordAdd p w∈G.labels then wedgePrice xs A p else 0)≤
      sumOver T.reps (fun a => mass xs half L A (wordAdd a w)*mass xs half L A (wordAdd a z.offset)) := by
  let os := MixedDefect.oddWords n
  let ws := words n
  let f (p : Word n) := if wordAdd p w∈G.labels then wedgePrice xs A p else 0
  let V (i j : α) (a : Word n) := (compressed half L (wordAdd a w) A i i*compressed half L (wordAdd a z.offset) A j j-
        compressed half L (wordAdd a w) A j i*compressed half L (wordAdd a z.offset) A i j).re
  let d (i j : α) (p : Word n) := if wordAdd p w∈G.labels then residual A p i j else 0
  have formula (i j : α) : half^n*sumOver ws (d i j)=sumOver T.reps (V i j) := residualCoset half h2 L T z w A i j
  have filt (ys : List (Word n)) : sumOver (ys.filter MixedDefect.oddWord) f=sumOver ys (fun p => if MixedDefect.oddWord p then f p else 0) := by
    induction ys with
    | nil => rfl
    | cons p ys ih => rw [List.filter_cons]; cases e : MixedDefect.oddWord p <;> simp [e,sumOver] at ih ⊢ <;> grind only
  have zero (ys : List α) : sumOver ys (fun _ => (0:R))=0 := by
    induction ys with | nil => rfl | cons i ys ih => change 0+sumOver ys _=0; rw [ih]; grind only
  have row (p : Word n) : sumOver xs (fun i => sumOver xs (fun j => d i j p))=4*(if MixedDefect.oddWord p then f p else 0) := by
    by_cases h : wordAdd p w∈G.labels
    · simp only [d,h,ite_true,f]; rw [residualSum]; cases MixedDefect.oddWord p <;> simp <;> grind only
    · simp only [d,h,ite_false,f,zero]; split <;> grind only
  have eq : sumOver xs (fun i => sumOver xs (fun j => half^n*sumOver ws (d i j)))=
      half^n*(4*sumOver os f) := by
    simp only [←sumOverMulLeft,nestedCycle,row,←show sumOver os f=sumOver ws (fun p => if MixedDefect.oddWord p then f p else 0) from filt ws]
  simp only [formula,nestedCycle] at eq
  have e := Compression.sumOverNonnegative T.reps
    (fun a => (mass xs half L A (wordAdd a w)*mass xs half L A (wordAdd a z.offset))-sumOver xs (fun i => sumOver xs (fun j => V i j a)))
    (fun a _ => by have b := sourceTraceBound xs half h2 L (wordAdd a w) (wordAdd a z.offset) A
                   change sumOver xs (fun i => sumOver xs (fun j => V i j a))≤_ at b; grind only)
  rw [Compression.sumOverSub,eq] at e
  change 2*(2*half^n*sumOver os f)≤_; grind only
end RankSeven.StabilizerExteriorTrace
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
private def act (H : Action α) (i : α) (x y : Bool) :=
  if x then (if y then H.x (H.y i) else H.x i) else if y then H.y i else i
private theorem actionLaw (H : Action α) (i : α) (a b c d : Bool) :
    act H (act H i a b) c d=act H i (a^^c) (b^^d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [act,H.commute,H.xx,H.yy]
private theorem inOrbit (H : Action α) (i j : α) : j∈orbit H i ↔ ∃x y,j=act H i x y := by
  constructor
  · intro h; simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h
    · exact ⟨false,false,h⟩
    · exact ⟨true,false,h⟩
    · exact ⟨false,true,h⟩
    · exact ⟨true,true,h⟩
  · rintro ⟨x,y,rfl⟩; cases x <;> cases y <;> simp [act,orbit]
private theorem orbitSymm (H : Action α) {i j : α} (h : i∈orbit H j) : j∈orbit H i := by
  obtain ⟨a,b,eq⟩ := (inOrbit H j i).mp h
  apply (inOrbit H i j).mpr; refine ⟨a,b,?_⟩; rw [eq,actionLaw]; cases a <;> cases b <;> rfl
private theorem orbitTrans (H : Action α) {i j k : α} (h : i∈orbit H j) (t : j∈orbit H k) : i∈orbit H k := by
  obtain ⟨a,b,e⟩ := (inOrbit H j i).mp h; obtain ⟨c,d,f⟩ := (inOrbit H k j).mp t
  exact (inOrbit H k i).mpr ⟨c^^a,d^^b,by rw [e,f,actionLaw]⟩
theorem orbitNodup (H : Action α) (i : α) : (orbit H i).Nodup := by
  have first : i≠H.x (H.y i) := by intro h; have m := congrArg H.x h; rw [H.xx] at m; exact H.different i m
  have both : H.x i≠H.x (H.y i) := by intro h; have m := congrArg H.x h; rw [H.xx,H.xx] at m; exact H.yFree i m
  simp [orbit,H.xFree,H.yFree,H.different,first,both]
structure Partition (H : Action α) where
  centers : List α
  nodup : centers.Nodup
  separated : ∀a∈centers,∀b∈centers,a∈orbit H b → a=b
  cover : ∀p,∃a∈centers,p∈orbit H a
theorem partitionExists (H : Action α) (xs : List α) (all : ∀i,i∈xs) : Nonempty (Partition H) := by
  classical
  have f (ys : List α) : ∃ cs : List α,cs.Nodup ∧ (∀a∈cs,∀b∈cs,a∈orbit H b → a=b) ∧
      ∀p∈ys,∃a∈cs,p∈orbit H a := by
    induction ys with
    | nil => exact ⟨[],by simp,by simp,by simp⟩
    | cons p ys ih =>
      obtain ⟨cs,nd,sep,cov⟩ := ih
      by_cases inside : ∃a∈cs,p∈orbit H a
      · exact ⟨cs,nd,sep,fun q h => (List.mem_cons.mp h).elim (fun e => e ▸ inside) (cov q)⟩
      · have own : p∈orbit H p := List.mem_cons_self
        have out : p∉cs := fun hp => inside ⟨p,hp,own⟩
        refine ⟨p::cs,List.nodup_cons.mpr ⟨out,nd⟩,?_,?_⟩
        · intro a ha b hb h
          rcases List.mem_cons.mp ha with ea|ma <;> rcases List.mem_cons.mp hb with eb|mb
          · exact ea.trans eb.symm
          · subst a; exact False.elim (inside ⟨b,mb,h⟩)
          · subst b; exact False.elim (inside ⟨a,ma,orbitSymm H h⟩)
          · exact sep _ ma _ mb h
        · intro a ha; cases List.mem_cons.mp ha with
          | inl e => subst a; exact ⟨p,List.mem_cons_self,own⟩
          | inr h => obtain ⟨b,mb,h⟩ := cov a h; exact ⟨b,List.mem_cons_of_mem p mb,h⟩
  obtain ⟨cs,nd,sep,cov⟩ := f xs
  exact ⟨⟨cs,nd,sep,fun p => cov p (all p)⟩⟩
private theorem sumPerm {xs ys : List α} (p : xs.Perm ys) (f : α→ R) : sumOver xs f=sumOver ys f := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (fun v => f a+v) ih
  | swap a b xs => change f b+(f a+_)=f a+(f b+_); grind only
  | trans _ _ ih jh => exact ih.trans jh
private theorem restrict (xs ys : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (yd : ys.Nodup) (f : α→ R)
    [DecidableEq α] : sumOver xs (fun i => if i∈ys then f i else 0)=sumOver ys f := by
  let P (i : α) := decide (i∈ys)
  have filtered (us : List α) : sumOver (us.filter P) f=sumOver us (fun i => if i∈ys then f i else 0) := by
    induction us with
    | nil => rfl
    | cons i us ih => rw [List.filter_cons]; by_cases h : i∈ys <;> simp [P,h,sumOver] at ih ⊢ <;> grind only
  rw [←filtered]
  apply sumPerm; have fd : (xs.filter P).Nodup := nd.filter P
  apply List.perm_iff_count.mpr; intro i; rw [fd.count,yd.count]; simp [P,full]
theorem orbitSum (H : Action α) (P : Partition H) (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (f : α→ R) :
    sumOver xs f=sumOver P.centers (fun c => sumOver (orbit H c) f) := by
  classical
  have count (i : α) : f i=sumOver P.centers (fun c => if i∈orbit H c then f i else 0) := by
    obtain ⟨r,hr,hit⟩ := P.cover i
    conv => lhs; rw [←ExteriorPauliBase.sumOnIndex P.centers r (fun _ => f i) P.nodup hr]
    apply AnticommutingDefect.sumCongrMem; intro c hc
    have e : i∈orbit H c ↔ r=c := ⟨fun h => P.separated _ hr _ hc (orbitTrans H (orbitSymm H hit) h),fun h => h ▸ hit⟩
    by_cases eq : r=c <;> simp [e,eq]
  rw [sumOverCongr _ count,sumOverSwap]
  apply sumOverCongr; intro c; exact restrict xs (orbit H c) nd full (orbitNodup H c) f
theorem matchingPrice [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (H : Action α) (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (m : α→ R)
    (bounds : ∀i,0≤ m i ∧ m i≤1) (total : sumOver xs m≤6) :
    sumOver xs (fun i => m i*(m (H.x i)+m (H.y i)))≤10 := by
  obtain ⟨P⟩ := partitionExists H xs full
  let left c := m c+m (H.x (H.y c))
  let right c := m (H.x c)+m (H.y c)
  have grouping (c : α) : sumOver (orbit H c) m=left c+right c := by
    change m c+(m (H.x c)+(m (H.y c)+(m (H.x (H.y c))+0)))=_
    unfold left right; grind only
  rw [orbitSum H P xs nd full m,sumOverCongr _ grouping] at total
  have b (c : α) : 0≤ left c+right c ∧ left c+right c≤4 := by
    have i := bounds c; have j := bounds (H.x c); have k := bounds (H.y c); have l := bounds (H.x (H.y c))
    unfold left right; grind only
  have price := SixPointRounding.sectorFive P.centers left right (fun c => left c*right c) (fun c _ => b c) total (fun _ _ => Std.le_refl _)
  have per (c : α) : sumOver (orbit H c) (fun i => m i*(m (H.x i)+m (H.y i)))=2*(left c*right c) := by
    simp only [orbit,sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,H.commute,H.xx,H.yy,left,right]; grind only
  rw [orbitSum H P xs nd full,sumOverCongr _ per,←sumOverMulLeft]; grind only
open PauliEdgeBlocks HeavyPauliGroup StabilizerCharacterBasis StabilizerCosetTransform StabilizerPairedCharacters
open StabilizerSmallCodes StabilizerOddSector StabilizerExteriorTrace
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
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem massCongr {n : Nat} {β : Type} (xs : List β) (half : R) {G : MaximalFamily n} (L : Lift G)
    (A : Basis n→β→ ComplexScalar R) {p q : Word n} (h : equiv G p q) :
    mass xs half L A p=mass xs half L A q := by
  have e : block half L p=block half L q := by funext i j; unfold block; rw [sameCoset (R:=R) L p q h]
  unfold mass StabilizerPopulationRounding.pop; rw [e]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem rowOnLines {n : Nat} {G : MaximalFamily n} (T : Transversal G) (w z : Word n) (m : Word n→ R)
    (respect : ∀p q,equiv G p q → m p=m q) :
    sumOver T.reps (fun a => m (wordAdd a w)*m (wordAdd a z))=
    sumOver T.reps.attach (fun i => m i.val*m (shift T (wordAdd w z) i).val) := by
  let M (i : Line T) := m i.val
  have e (v : Word n) (i : Line T) : m (wordAdd i.val v)=M (shift T v i) :=
    respect _ _ (represents T _).2
  have d : wordAdd z (wordAdd w z)=w := by rw [wordAddComm z (wordAdd w z),wordAddCancel]
  let F (i : Line T) := M i*M (shift T (wordAdd w z) i)
  have eq (i : Line T) : m (wordAdd i.val w)*m (wordAdd i.val z)=F (shift T z i) := by
    rw [e,e]; unfold F; rw [shiftSum,d,Lean.Grind.CommSemiring.mul_comm]
  rw [←lineSum T (fun a => m (wordAdd a w)*m (wordAdd a z)),sumOverCongr _ eq,translationSum]
theorem sixMassBounds {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    let xs := (List.finRange 7).filter (fun i => i.val<6)
    let m := mass xs half L A
    (∀p,0≤ m p ∧ m p≤1) ∧ sumOver T.reps m=6 := by
  let xs := (List.finRange 7).filter (fun i => i.val<6)
  let v p (i : Fin 7) := StabilizerPopulationRounding.pop half L p (fun t => A t i)
  have six : xs=[0,1,2,3,4,5] := by decide
  have seven : List.finRange 7=[0,1,2,3,4,5,6] := by decide
  change (∀p,0≤ sumOver xs (v p) ∧ sumOver xs (v p)≤1) ∧ sumOver T.reps (fun p => sumOver xs (v p))=6
  constructor
  · intro p; have pos (i : Fin 7) : 0≤ v p i := StabilizerPopulationRounding.popNonnegative half h2 L p _
    have b := StabilizerPopulationRounding.populationBessel half h2 L p A orth
    change sumOver (List.finRange 7) (v p)≤1 at b
    refine ⟨Compression.sumOverNonnegative xs _ (fun i _ => pos i),?_⟩
    rw [seven] at b; rw [six]
    simp only [sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at b ⊢
    have z := pos 6; grind only
  · rw [sumOverSwap]
    have total (i : Fin 7) : sumOver T.reps (fun p => v p i)=1 := by
      unfold v; rw [StabilizerPopulationRounding.popTotal half h2 L T]
      have reSum {δ : Type} (ys : List δ) (w : δ→ ComplexScalar R) : (sumOver ys w).re=sumOver ys (fun t => (w t).re) := by
        induction ys with | nil => rfl | cons j ys ih => change (w j+sumOver ys w).re=_; rw [ComplexScalar.re_add,ih]; rfl
      have o := congrArg ComplexScalar.re (orth i i)
      simpa only [PauliPairContraction.normSum,reSum,ite_true,ComplexScalar.re_one,ComplexScalar.re_star_mul_self] using o
    rw [sumOverCongr _ total,six]; simp only [sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; grind only
theorem selectorTrace {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (z : TransposeOffset G) (c a b : Word n) (hc : c∈T.reps) (ha : a∈T.reps) (hb : b∈T.reps)
    (ca : c≠a) (cb : c≠b) (ab : a≠b) (A : Basis n→ Fin 7→ ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    JointProbeGram.oddAverage half (fun p => if member z c a b p then JointProbeGram.sixVertexMass A p else 0)≤5 := by
  classical
  let xs := (List.finRange 7).filter (fun i => i.val<6)
  let m := mass xs half L A
  let M (i : Line T) := m i.val
  let v := wordAdd c a
  let w := wordAdd c b
  let V := center z c a
  let W := center z c b
  have ev : wordAdd V z.offset=v := by change wordAdd (wordAdd z.offset v) z.offset=v; rw [wordAddComm z.offset v,wordAddCancel]
  have ew : wordAdd W z.offset=w := by change wordAdd (wordAdd z.offset w) z.offset=w; rw [wordAddComm z.offset w,wordAddCancel]
  have h1 : v∉G.labels := fun h => ca (T.separated c hc a ha h)
  have h2' : w∉G.labels := fun h => cb (T.separated c hc b hb h)
  have h3 : wordAdd v w∉G.labels := by unfold v w; rw [cancelLeft]; exact fun h => ab (T.separated a ha b hb h)
  let H := characterAction T v w h1 h2' h3
  have bounds := sixMassBounds half h2 L T A orth
  change (∀p,0≤ m p ∧ m p≤1) ∧ sumOver T.reps m=6 at bounds
  have tot : sumOver T.reps.attach M≤6 := by rw [show sumOver T.reps.attach M=sumOver T.reps m from lineSum T m,bounds.2]; exact Std.le_refl _
  have price := matchingPrice H T.reps.attach (linesNodup T) (List.mem_attach T.reps) M (fun i => bounds.1 i.val) tot
  have respect (p q : Word n) (e : equiv G p q) : m p=m q := massCongr xs half L A e
  have coset (u : Word n) :
      2*JointProbeGram.oddAverage half (fun p => if wordAdd p u∈G.labels then wedgePrice xs A p else 0)≤
      sumOver T.reps.attach (fun i => M i*M (shift T (wordAdd u z.offset) i)) := by
    have s := cosetWedgePrice xs half h2 L T z u A
    change _≤ sumOver T.reps (fun a => m (wordAdd a u)*m (wordAdd a z.offset)) at s
    rw [rowOnLines T u z.offset m respect] at s; exact s
  have one := coset V; have two := coset W; rw [ev] at one; rw [ew] at two
  change sumOver T.reps.attach (fun i => M i*(M (shift T v i)+M (shift T w i)))≤10 at price
  simp only [Lean.Grind.Semiring.left_distrib,sumOverAdd] at price
  have mv (p : Word n) : JointProbeGram.sixVertexMass A p=wedgePrice xs A p := by
    unfold JointProbeGram.sixVertexMass wedgePrice JointProbePayment.pairWeight
    apply sumOverCongr; intro e; rw [frameAmplitude]
  have evv : ¬equiv G V W := by change wordAdd (wordAdd z.offset v) (wordAdd z.offset w)∉G.labels; rw [cancelLeft]; exact h3
  have comb (p : Word n) : (if member z c a b p then JointProbeGram.sixVertexMass A p else 0)=
      (if wordAdd p V∈G.labels then wedgePrice xs A p else 0)+(if wordAdd p W∈G.labels then wedgePrice xs A p else 0) := by
    rw [mv]; change (if decide (wordAdd p V∈G.labels) || decide (wordAdd p W∈G.labels) then wedgePrice xs A p else 0)=_
    by_cases h : wordAdd p V∈G.labels <;> by_cases j : wordAdd p W∈G.labels
    · exact False.elim (evv (StabilizerCosetTransform.trans (StabilizerCosetTransform.symm h) j))
    all_goals simp [h,j] <;> grind only
  unfold JointProbeGram.oddAverage at one two ⊢
  rw [sumOverCongr _ comb,sumOverAdd]; grind only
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
private theorem reSum {δ : Type} (xs : List δ) (f : δ→ ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=_; rw [re_add,ih]; rfl
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem contract [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (P : Mx α R) (p : Projection xs P) (z : α→ ComplexScalar R) :
    normSum xs (image xs P z)≤ normSum xs z := by
  have q := complement xs nd full P p
  have non := energyNonnegative xs (show Gram (compl P) from ⟨α,xs,compl P,by rw [q.herm,q.square]⟩) z
  rw [compl,energySub,energyIdentity xs nd full,energyNorm xs P p] at non; grind only
theorem frobeniusBound (xs : List α) (P : Mx α R) (z : α→ ComplexScalar R) (unit : normSum xs z=1) :
    normSum xs (image xs P z)≤(trace xs (matMul xs (dagger P) P)).re := by
  let A (i : α) (_ : Unit) := ComplexScalar.star (z i)
  have orth (i j : Unit) : sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0 := by
    cases i; cases j; simp only [A,ComplexScalar.star_star,ite_true]
    have eq (a : α) : z a*ComplexScalar.star (z a)=ofReal (normSq (z a)) := by rw [Lean.Grind.CommSemiring.mul_comm,ComplexScalar.star_mul_self]
    rw [sumOverCongr _ eq]; apply ComplexScalar.ext
    · rw [reSum]; simp only [re_ofReal,re_one]; exact unit
    · have zero (ys : List α) : (sumOver ys (fun a => ofReal (normSq (z a)))).im=0 := by
        induction ys with | nil => rfl | cons i ys ih => change (ofReal (normSq (z i))+sumOver ys (fun a => ofReal (normSq (z a)))).im=0; rw [im_add,im_ofReal,ih]; grind only
      exact zero _
  have row (i : α) : normSq (image xs P z i)≤ sumOver xs (fun j => normSq (P i j)) := by
    have b := PhysicalCutCapacities.frameBessel [()] xs (by simp) (by intro x; cases x; simp) A orth (fun j => P i j)
    have eq (j : α) : ComplexScalar.star (A j ())*P i j=P i j*z j := by unfold A; rw [ComplexScalar.star_star,Lean.Grind.CommSemiring.mul_comm]
    simp only [sumOver,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Lean.Grind.Semiring.add_zero] at b
    change normSq (sumOver xs (fun j => ComplexScalar.star (A j ())*P i j))≤_ at b; rw [sumOverCongr _ eq] at b; exact b
  have pos := Compression.sumOverNonnegative xs (fun i => sumOver xs (fun j => normSq (P i j))-normSq (image xs P z i))
    (fun i _ => by have := row i; grind only)
  rw [Compression.sumOverSub,sumOverSwap] at pos
  change sumOver xs (fun i => normSq (image xs P z i))≤(sumOver xs (fun j => sumOver xs (fun i => ComplexScalar.star (P i j)*P i j))).re
  simp only [reSum,re_star_mul_self]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem traceSub (xs : List α) (P Q : Mx α R) : trace xs (subM P Q)=trace xs P-trace xs Q := Compression.sumOverSub xs _ _
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem traceAdd (xs : List α) (P Q : Mx α R) : trace xs (addM P Q)=trace xs P+trace xs Q := sumOverAdd xs _ _
theorem normWeighted (xs : List α) (u v : α→ ComplexScalar R) :
    2*normSum xs (fun i => u i+v i)≤3*normSum xs u+6*normSum xs v := by
  have point (i : α) : 0≤(3*normSq (u i)+6*normSq (v i))-2*normSq (u i+v i) := by
    have k := normSq_nonnegative (u i-(v i+v i))
    simp only [normSq,re_add,im_add,re_sub,im_sub] at k ⊢; grind only
  have s := Compression.sumOverNonnegative xs _ (fun i _ => point i)
  rw [Compression.sumOverSub,sumOverAdd,←sumOverMulLeft,←sumOverMulLeft,←sumOverMulLeft] at s
  unfold normSum; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem productTrace (xs : List α) (P Q : Mx α R) (p : Projection xs P) (q : Projection xs Q) :
    trace xs (matMul xs (dagger (matMul xs P Q)) (matMul xs P Q))=trace xs (matMul xs P Q) := by
  rw [PhysicalPairedReduction.daggerProduct,p.herm,q.herm,matMulAssoc,←matMulAssoc xs xs P P Q,p.square]
  rw [traceMatMulSwap xs xs Q (matMul xs P Q),matMulAssoc,q.square]
theorem oneSided [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (P Q : Mx α R)
    (p : Projection xs P) (q : Projection xs Q) (z : α→ ComplexScalar R) (unit : normSum xs z=1) :
    2*energy xs P z≤3*((trace xs P).re-(trace xs (matMul xs P Q)).re)+6*energy xs Q z := by
  let C := compl Q
  let H := matMul xs P C
  let B := matMul xs P Q
  have comp : Projection xs C := complement xs nd full Q q
  have split : P=addM H B := by
    unfold H B C compl; rw [subRight,idRight xs nd full]; funext i j; unfold addM subM; grind only
  have imageP : image xs P z=fun i => image xs H z i+image xs B z i := by
    conv => lhs; rw [split]
    funext i; unfold image addM; simp only [Lean.Grind.Semiring.right_distrib,sumOverAdd]
  have t := normWeighted xs (image xs H z) (image xs B z)
  have h := frobeniusBound xs H z unit
  have tr : trace xs (matMul xs (dagger H) H)=trace xs P-trace xs (matMul xs P Q) := by
    rw [productTrace xs P C p comp]; unfold C compl; rw [subRight,idRight xs nd full,traceSub]
  rw [tr,re_sub] at h
  have b := contract xs nd full P p (image xs Q z)
  rw [imageComp] at b; change normSum xs (image xs B z)≤ normSum xs (image xs Q z) at b
  rw [energyNorm xs P p,imageP,energyNorm xs Q q]; grind only
theorem projectionAngles [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (P Q : Mx α R)
    (p : Projection xs P) (q : Projection xs Q) (same : trace xs P=trace xs Q) (z : α→ ComplexScalar R) (unit : normSum xs z=1) :
    let e := (trace xs P).re-(trace xs (matMul xs P Q)).re
    2*energy xs P z≤3*e+6*energy xs Q z ∧ 2*(1-energy xs P z)≤3*e+6*(1-energy xs Q z) := by
  refine ⟨oneSided xs nd full P Q p q z unit,?_⟩
  have s := oneSided xs nd full (compl P) (compl Q) (complement xs nd full P p) (complement xs nd full Q q) z unit
  have tr : trace xs (matMul xs (compl P) (compl Q))=trace xs (compl P)-trace xs Q+trace xs (matMul xs P Q) := by
    unfold compl; rw [subLeft,subRight,subRight,idLeft xs nd full,idLeft xs nd full,idRight xs nd full,traceSub,traceSub,traceSub,traceSub]
    grind only
  rw [tr,re_add,re_sub,compl,compl,energySub,energySub,energyIdentity xs nd full,unit] at s
  have equal := congrArg ComplexScalar.re same
  change 2*(1-energy xs P z)≤3*((trace xs P).re-(trace xs (matMul xs P Q)).re)+6*(1-energy xs Q z); grind only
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
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
def middleCols {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (t : Basis n) (b : Bool) := if b then A t 2 else A t 1
def middleProject {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) := matMul [false,true] (middleCols A) (dagger (middleCols A))
def code {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (a b : Word n) := addM (block half L a) (block half L b)
def test {n : Nat} (p : Word n) (x : Basis n→ ComplexScalar R) (t : Basis n) := ComplexScalar.star (StabilizerCharacterBasis.act p x t)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem twoGram {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) :
    matMul (qubitIndices n) (dagger (middleCols A)) (middleCols A)=ident := by
  funext i j; change sumOver _ (fun t => ComplexScalar.star (middleCols A t i)*middleCols A t j)=ident i j
  cases i <;> cases j <;> simp +decide only [middleCols,ite_true,ite_false,ident] <;> rw [orth] <;> rfl
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem middleProjection {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) :
    Projection (qubitIndices n) (middleProject A) := by
  constructor
  · unfold middleProject; rw [PhysicalPairedReduction.daggerProduct,PhysicalPairedReduction.daggerInvolution]
  · unfold middleProject; rw [matMulAssoc,←matMulAssoc (qubitIndices n) [false,true] _ (middleCols A),
      twoGram A orth,idLeft [false,true] (by decide) (fun b => by cases b <;> decide)]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem middleTrace {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) :
    trace (qubitIndices n) (middleProject A)=2 := by
  unfold middleProject; rw [traceMatMulSwap,twoGram A orth]; change (1:ComplexScalar R)+(1+0)=2; grind only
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
theorem codeTrace {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (a b : Word n) :
    trace (qubitIndices n) (code half L a b)=2 := by unfold code; rw [traceAdd,blockTrace half h2,blockTrace half h2]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem middleOverlap {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (Q : Mx (Basis n) R) :
    (trace (qubitIndices n) (matMul (qubitIndices n) (middleProject A) Q)).re=
    energy (qubitIndices n) Q (fun x => A x 1)+energy (qubitIndices n) Q (fun x => A x 2) := by
  let amb := qubitIndices n
  let F := middleCols A
  change (trace amb (matMul amb (matMul [false,true] F (dagger F)) Q)).re=_
  rw [matMulAssoc,traceMatMulSwap,matMulAssoc]
  change (matMul amb (dagger F) (matMul amb Q F) false false+(matMul amb (dagger F) (matMul amb Q F) true true+0)).re=_
  rw [Lean.Grind.Semiring.add_zero,re_add]; rfl
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem physicalHeadEnergy {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (p : Word n) :
    energy (qubitIndices n) (middleProject A) (test p (fun x => A x 0))=SixPointRounding.headWeight A p := by
  let amb := qubitIndices n
  let F := middleCols A
  let x (u : Basis n) := A u 0
  let z := test p x
  have gr : matMul [false,true] (dagger (dagger F)) (dagger F)=middleProject A := by rw [PhysicalPairedReduction.daggerInvolution]; rfl
  change energy amb (middleProject A) z=_
  rw [←gr,energyGram]
  have dot (i : Fin 7) : sumOver amb (fun j => ComplexScalar.star (A j i)*z j)=ComplexScalar.star (JointProbePayment.pairAmplitude A p 0 i) := by
    have e := HeadPauliFourier.physicalAntiAmplitude A p 0 i
    change HeadPauliFourier.element (fun t => ComplexScalar.star (A t i)) x p=JointProbePayment.pairAmplitude A p 0 i at e
    rw [←e]
    unfold HeadPauliFourier.element PhysicalMixedFrame.pairs
    have pair (f : Basis n×Basis n→ ComplexScalar R) : sumOver (productIndices amb amb) f=sumOver amb (fun i => sumOver amb (fun j => f (i,j))) := by
      unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro b; simp [sumOver,List.map_map,Function.comp_def]
    rw [pair,ComplexExterior.starSumOver]; apply sumOverCongr; intro j
    unfold z test StabilizerCharacterBasis.act; rw [ComplexExterior.starSumOver,sumOverMulLeft,ComplexExterior.starSumOver]
    apply sumOverCongr; intro k; simp only [ComplexScalar.star_star,ComplexScalar.star_mul]; grind only
  change normSq (sumOver amb (fun j => ComplexScalar.star (A j 1)*z j))+(normSq (sumOver amb (fun j => ComplexScalar.star (A j 2)*z j))+0)=_
  rw [dot,dot,normSq_star,normSq_star,Lean.Grind.Semiring.add_zero]; rfl
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem testNorm {n : Nat} (p : Word n) (x : Basis n→ ComplexScalar R) :
    normSum (qubitIndices n) (test p x)=normSum (qubitIndices n) x := by
  unfold normSum test; simp only [normSq_star]; exact PauliPairContraction.wordIsometry p x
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
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem unitHead {n : Nat} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) :
    normSum (qubitIndices n) (fun i => A i 0)=1 := by
  have reSum {β : Type} (xs : List β) (f : β→ ComplexScalar R) : (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
    induction xs with | nil => rfl | cons i xs ih => change (f i+sumOver xs f).re=_; rw [re_add,ih]; rfl
  have o := congrArg ComplexScalar.re (orth 0 0)
  simpa only [normSum,reSum,ite_true,re_one,re_star_mul_self] using o
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem popCongr {n : Nat} (half : R) {G : MaximalFamily n} (L : Lift G) (x : Basis n→ ComplexScalar R) {a b : Word n}
    (h : equiv G a b) : pop half L a x=pop half L b x := by
  have m : block half L a=block half L b := by funext i j; unfold block; rw [sameCoset (R:=R) L a b h]
  unfold pop; rw [m]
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
private theorem pairedResponse {α : Type} (xs : List α) (nd : xs.Nodup) (full : ∀i,i∈xs) (f : α→ R) (pos : ∀i,0≤ f i)
    (norm : sumOver xs f=1) (h J : α→α) (inv : ∀i,J (J i)=i) (comm : ∀i,h (J i)=J (h i))
    (a b c d : α) (ab : a≠b) (cd : c≠d) (ha : h a=b) (hb : h b=a) (hc : h c=d) (hd : h d=c) :
    (J c=a ∨ J c=b → f (J a)+f (J b)=f c+f d) ∧
    (¬(J c=a ∨ J c=b) → f (J a)+f (J b)≤1-(f c+f d)) := by
  constructor
  · intro inC; rcases inC with e|e
    · have ja : J a=c := by rw [←e,inv]
      have jb : J b=d := by rw [←ha,←comm,ja,hc]
      rw [ja,jb]
    · have jb : J b=c := by rw [←e,inv]
      have ja : J a=d := by rw [←hb,←comm,jb,hc]
      rw [ja,jb]; grind only
  · intro outside
    have ac : J a≠c := fun e => outside (Or.inl (by rw [←e,inv]))
    have bc : J b≠c := fun e => outside (Or.inr (by rw [←e,inv]))
    have ad : J a≠d := by intro e; have k := congrArg h e; rw [comm,ha,hd] at k; exact bc k
    have bd : J b≠d := by intro e; have k := congrArg h e; rw [comm,hb,hd] at k; exact ac k
    have jj : J a≠J b := by intro e; have k := congrArg J e; rw [inv,inv] at k; exact ab k
    have yn : [J a,J b,c,d].Nodup := by simp [jj,ac,ad,bc,bd,cd]
    have m := subsetMass xs [J a,J b,c,d] nd yn full f pos
    change f (J a)+(f (J b)+(f c+(f d+0)))≤_ at m; rw [norm] at m; grind only
private theorem lineEq {n : Nat} {G : MaximalFamily n} (T : Transversal G) (w : Word n) (a b : Line T) :
    shift T w a=b ↔ equiv G (wordAdd a.val w) b.val := by
  constructor
  · intro eq; have h := (represents T (wordAdd a.val w)).2; have v := congrArg Subtype.val eq
    change representative T (wordAdd a.val w)=b.val at v; rwa [v] at h
  · intro h; exact Subtype.ext (repClass T _ _ b.property h)
theorem codeResponse {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (z : TransposeOffset G) (c a b : Word n) (hc : c∈T.reps) (ha : a∈T.reps) (hb : b∈T.reps) (ab : a≠b)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (p : Word n) :
    let head := fun i => A i 0
    let q := energy (qubitIndices n) (code half L a b) (test p head)
    let f := 1-pairedHead half L T A (wordAdd a b) c
    (member z c a b p=true → q=1-f) ∧ (member z c a b p=false → q≤ f) := by
  let x (i : Basis n) := A i 0
  let M (i : Line T) := pop half L i.val x
  let t := wordAdd a b
  let v := wordAdd z.offset p
  let h := shift T t
  let J := shift T v
  let a' : Line T := ⟨a,ha⟩
  let b' : Line T := ⟨b,hb⟩
  let c' : Line T := ⟨c,hc⟩
  let d' := h c'
  have ht : t∉G.labels := fun mem => ab (T.separated a ha b hb mem)
  have sh := mateSwaps T a b ha hb
  have swapA : h a'=b' := Subtype.ext sh.1
  have swapB : h b'=a' := Subtype.ext sh.2
  have normal : sumOver T.reps.attach M=1 := (lineSum T _).trans ((popTotal half h2 L T x).trans (unitHead A orth))
  have commuting (i : Line T) : h (J i)=J (h i) := by unfold h J; rw [shiftSum,shiftSum,wordAddComm v t]
  have resp := pairedResponse T.reps.attach (linesNodup T) (List.mem_attach _) M (fun i => popNonnegative half h2 L i.val x)
    normal h J (shiftTwice T v) commuting a' b' c' d' (fun eq => ab (congrArg Subtype.val eq)) (shiftFree T t ht c') swapA swapB rfl (shiftTwice T t c')
  have inside : member z c a b p=true ↔ J c'=a' ∨ J c'=b' := by
    rw [selectorAction,lineEq,lineEq,wordAddAssoc]
  have response (u : Line T) : pop half L u.val (test p x)=M (J u) := by
    rw [lineTransport half h2 L z p,wordAddAssoc]
    exact popCongr half L x (represents T _).2
  have w : energy (qubitIndices n) (code half L a b) (test p x)=M (J a')+M (J b') := by
    unfold code; rw [energyAdd]; exact congrArg (fun z => z+_) (response a') |>.trans (congrArg (fun z => _+z) (response b'))
  change (member z c a b p=true → _=1-(1-(M c'+M d'))) ∧ (member z c a b p=false → _≤1-(M c'+M d'))
  rw [w]; constructor
  · intro yes; have e := resp.1 (inside.mp yes); grind only
  · intro no; apply resp.2; intro h; have e := inside.mpr h; rw [no] at e; contradiction
theorem pointwise {n : Nat} (half : R) (h2 : 2*half=1) {G : MaximalFamily n} (L : Lift G) (T : Transversal G)
    (z : TransposeOffset G) (c a b : Word n) (hc : c∈T.reps) (ha : a∈T.reps) (hb : b∈T.reps) (ab : a≠b)
    (A : Basis n→ Fin 7→ ComplexScalar R) (orth : OrthonormalFrame A) (p : Word n) :
    let e := 2-middlePop half L a A-middlePop half L b A
    let f := 1-pairedHead half L T A (wordAdd a b) c
    (member z c a b p=true → 2*(1-SixPointRounding.headWeight A p)≤3*(e+2*f)) ∧
    (member z c a b p=false → 2*SixPointRounding.headWeight A p≤3*(e+2*f)) := by
  let xs := qubitIndices n
  let P := middleProject A
  let Q := code half L a b
  let x (i : Basis n) := A i 0
  let v := test p x
  let e := 2-middlePop half L a A-middlePop half L b A
  let f := 1-pairedHead half L T A (wordAdd a b) c
  let wt := SixPointRounding.headWeight A p
  let q := energy xs Q v
  have pr : Projection xs P := middleProjection A orth
  have qr : Projection xs Q := codeProjection half h2 L a b (fun h => ab (T.separated a ha b hb h))
  have same : trace xs P=trace xs Q := (middleTrace A orth).trans (codeTrace half h2 L a b).symm
  have unit : normSum xs v=1 := (testNorm p x).trans (unitHead A orth)
  have angles := projectionAngles xs (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n) P Q pr qr same v unit
  have leak : (trace xs P).re-(trace xs (matMul xs P Q)).re=e := by
    change (trace xs (middleProject A)).re-_=_
    rw [middleTrace A orth,middleOverlap A Q]
    have two : (2:ComplexScalar R).re=2 := by rfl
    rw [two]; dsimp only [Q,code]; rw [energyAdd,energyAdd]
    unfold e middlePop pop; grind only
  change 2*energy xs P v≤3*((trace xs P).re-(trace xs (matMul xs P Q)).re)+6*q ∧
    2*(1-energy xs P v)≤3*((trace xs P).re-(trace xs (matMul xs P Q)).re)+6*(1-q) at angles
  have real : energy xs P v=wt := physicalHeadEnergy A p
  rw [leak,real] at angles
  have resp := codeResponse half h2 L T z c a b hc ha hb ab A orth p
  change (member z c a b p=true → q=1-f) ∧ (member z c a b p=false → q≤ f) at resp
  change (member z c a b p=true → 2*(1-wt)≤3*(e+2*f)) ∧ (member z c a b p=false → 2*wt≤3*(e+2*f))
  exact ⟨fun h => by have := resp.1 h; grind only,fun h => by have := resp.2 h; grind only⟩
theorem physicalRoundedSector17 (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar R)
    (mu : Fin 7→ R) (orth : OrthonormalFrame A) (small : 17*(WeightedProbeShift.physicalPayment half h2 k A mu).kappa≤1) :
    ∃delta,Nonempty (SixPointRounding.RoundedSector half A delta) ∧ 10*delta≤9 := by
  classical
  obtain ⟨C⟩ := physicalSmallCodes half h2 k A mu orth small
  obtain ⟨z⟩ := offsetExists half h2 C.T
  let e := 2-middlePop half C.L C.a A-middlePop half C.L C.b A
  let f := 1-pairedHead half C.L C.T A (wordAdd C.a C.b) C.c
  let delta := 3*half*(e+2*f)
  let flag := member z C.c C.a C.b
  have err : 5*(e+2*f)<3 := C.error
  have scalar : 2*delta=3*(e+2*f) := by unfold delta; have a := congrArg (fun x : R => 3*x*(e+2*f)) h2; grind only
  have pts (p : Word (k+3)) := pointwise half h2 C.L C.T z C.c C.a C.b C.hc C.ha C.hb C.distinct.1 A orth p
  refine ⟨delta,⟨⟨flag,selectorMass half h2 C.T z C.c C.a C.b C.hc C.ha C.hb C.distinct.2.1 C.distinct.2.2 C.distinct.1,
    selectorTrace half h2 C.L C.T z C.c C.a C.b C.hc C.ha C.hb C.distinct.2.1 C.distinct.2.2 C.distinct.1 A orth,?_,?_⟩⟩,by grind only⟩
  · intro p _ hp; have q := (pts p).1 hp; change 2*(1-SixPointRounding.headWeight A p)≤3*(e+2*f) at q; grind only
  · intro p _ hp; have q := (pts p).2 hp; change 2*SixPointRounding.headWeight A p≤3*(e+2*f) at q; grind only
theorem sixBound (half : R) (h2 : 2*half=1) (k : Nat) (A : Basis (k+3)→ Fin 7→ ComplexScalar R)
    (mu : Fin 7→ R) (orth : OrthonormalFrame A) :
    let M := WeightedProbeShift.physicalPayment half h2 k A mu
    M.sixMass ≤ 5+17*M.kappa := by
  let M := WeightedProbeShift.physicalPayment half h2 k A mu
  by_cases small : 17*M.kappa≤1
  · obtain ⟨d,⟨C⟩,bd⟩ := physicalRoundedSector17 half h2 k A mu orth small
    let l := JointProbeGram.oddAverage half (fun p => if C.member p then 0 else SixPointRounding.headWeight A p)
    have r := SixPointRounding.physicalLeakage half h2 k A mu orth d C
    change _ ∧ 0≤ l ∧ 2*(1-d)*l≤ M.kappa ∧ M.sixMass≤5+(2+d)*l at r
    have paid := Lean.Grind.OrderedRing.mul_nonneg (show 0≤32-35*d by grind only) r.2.1
    change M.sixMass ≤ 5+17*M.kappa
    grind only
  · have cap := WeightedProbeShift.weightedSixMassLeSix half h2 k A mu orth
    change M.sixMass ≤ 6 at cap
    change M.sixMass ≤ 5+17*M.kappa
    grind only
end RankSeven.PhysicalProjectionAngles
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
def mat (U : UMat n) (p : P n) (i j : Fin 7) :=
  ∑ y : Q n, conj (U y (binBasis n i))*phase p y*conj (U (flip p y) (binBasis n j))
def sign (p : P n) := ∏ i, if (p i).val = 2 then (-1:ℝ) else 1
def av (f : P n → ℝ) := 2*(2:ℝ)⁻¹^n * ∑ p, if sign p = -1 then f p else 0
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
open RankSeven Pauli
open RankSeven.ExteriorCuts (Wedge7 wedges)
noncomputable section
lemma sixOK (k : ℕ) (U : UMat (k+3)) (hu : IsUnitary U) :
    upper U ≤ 5 + 17 * joint U := by
  have h := PhysicalProjectionAngles.sixBound (2:ℝ)⁻¹ (by norm_num) k (cols U) (fun _ => 0)
    (colInner (by omega) U hu)
  have m := mom k U (fun _ => 0)
  rw [← m.2.2, ← m.2.1]
  exact h
end
end Seven.Translate
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H2_R1.H3 := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Seven.Translate.sixOK k
